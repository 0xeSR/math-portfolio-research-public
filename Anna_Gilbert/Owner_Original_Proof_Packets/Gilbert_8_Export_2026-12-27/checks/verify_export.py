"""Verify the archive contents offline. Add --lean for a fresh two-pass local rebuild."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path, PurePosixPath
import os
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
MANIFEST = ROOT / "SHA256SUMS.txt"


def require(test, msg):
    if not test:
        raise SystemExit(msg)


def integrity(strict):
    seen = set()
    for row in MANIFEST.read_text(encoding="utf-8").splitlines():
        digest, name = row.split("  ", 1)
        p = PurePosixPath(name)
        require(name == str(p) and "\\" not in name and ":" not in name and
                not p.is_absolute() and ".." not in p.parts and name not in seen,
                "Unsafe or repeated manifest entry " + name)
        seen.add(name)
        path = ROOT / name
        require(path.resolve() == path and path.is_file(), "Missing file or symlink " + name)
        require(sha256(path.read_bytes()).hexdigest() == digest, "Mismatched hash " + name)
    required = {"README.md", "VERIFICATION.md", "lean/Audit.lean", "lean/logs/Audit.txt",
                "lean/logs/one_pass.txt", "checks/verify_export.py"}
    required.update(f"questions/Q{q}.md" for q in range(1, 9))
    require(required <= seen, "Essential files absent from manifest")
    if strict:
        actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*")
                  if p != MANIFEST and (p.is_file() or p.is_symlink())}
        require(actual == seen, "Inventory differs: " + str(sorted(actual ^ seen)))
    print(f"PASS {len(seen)} SHA-256 file checks.", flush=True)
    return seen


def links(inventory):
    n = 0
    for name in sorted(inventory):
        if not name.endswith(".md"):
            continue
        src = ROOT / name
        body = src.read_text(encoding="utf-8")
        for link in re.findall(r"\[[^\n\]]+\]\(([^()\n]+)\)", body):
            parsed = urlsplit(link)
            if parsed.scheme in ("http", "https"):
                continue
            dst = (src.parent / unquote(parsed.path)).resolve() if parsed.path else src
            require(dst.is_relative_to(ROOT) and dst.relative_to(ROOT).as_posix() in inventory,
                    f"Broken link in {name}: {link}")
            n += 1
            if parsed.fragment:
                frag = unquote(parsed.fragment)
                text = dst.read_text(encoding="utf-8")
                if re.fullmatch(r"L[1-9][0-9]*", frag):
                    require(int(frag[1:]) <= len(text.splitlines()), "Line out of range: " + link)
                elif dst.suffix == ".md":
                    slugs = {re.sub(r"[^\w -]", "", s.lower()).replace(" ", "-")
                             for s in re.findall(r"^#{1,6} (.+)$", text, re.M)}
                    require(frag in slugs, f"Missing section in {name}: {link}")
    print(f"PASS {n} local Markdown navigation links.", flush=True)


def py(args, cwd, data=None, env=None):
    run = subprocess.run([sys.executable, "-B", *args], check=True, input=data, cwd=cwd,
                         stdout=subprocess.PIPE, env=env)
    return run.stdout


def reports():
    cross = py(["check_reports.py"], LEAN)
    require(cross == (LEAN / "logs/crosscheck.txt").read_bytes(), "Comparison report differs")
    print(cross.decode().rstrip())
    examples = LEAN / "examples"
    run = py(["examples/check.py"], LEAN, (examples / "repairs.txt").read_bytes())
    require(run == (examples / "results.txt").read_bytes(), "Example report differs")
    print(run.decode().rstrip())
    suite = (ROOT / "checks/regressions.txt").read_text().splitlines()
    require(suite[-1] == "PASS 18 regression programs." and len(suite) == 20,
            "Regression summary incomplete")
    for line in suite[1:-1]:
        question, _, script, *_ = line.split()
        report = ROOT / "checks/regressions" / f"{question}_{Path(script).stem}.txt"
        require(report.read_text(encoding="utf-8").startswith(line + "\n"), "Missing report " + script)
    print("PASS all 18 recorded regression reports are indexed.", flush=True)


def rebuild(jobs):
    env = os.environ.copy()
    local = env.get("LEAN_PACKAGES", ".lake/packages")
    env["LEAN_PACKAGES"] = str((LEAN / local).resolve())
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    if env.get("LEAN_BIN"):
        env["LEAN_BIN"] = str((LEAN / env["LEAN_BIN"]).resolve())
    subprocess.run([sys.executable, "-B", "checks/dependencies.py"], cwd=ROOT, env=env, check=True)
    with TemporaryDirectory(prefix="gilbert-") as t:
        work = Path(t)
        for f in LEAN.iterdir():
            if f.is_file() and (f.suffix in (".lean", ".py", ".json", ".toml") or f.name == "lean-toolchain"):
                shutil.copyfile(f, work / f.name)
        (work / "examples").mkdir()
        for name in ("RunRepairs.lean", "check.py"):
            shutil.copyfile(LEAN / "examples" / name, work / "examples" / name)
        for cmd in (["verify.py", "--jobs", str(jobs)], ["one_pass.py"], ["check_reports.py"]):
            subprocess.run([sys.executable, "-B", *cmd], cwd=work, env=env, check=True)
        for f in ("logs/sources.sha256", "logs/statements.txt", "logs/summary.txt",
                  "examples/repairs.txt", "examples/results.txt"):
            require((work / f).read_bytes() == (LEAN / f).read_bytes(),
                    "Rebuilt file differs from archived " + f)
        print("PASS fresh Lean runs agree with archived statements, source manifest and examples.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--strict", action="store_true", help="reject files outside the release manifest")
    parser.add_argument("--lean", action="store_true", help="rebuild from source using local dependencies")
    parser.add_argument("--jobs", type=int, default=2, help="parallel Lean compilers in the modular build")
    args = parser.parse_args()
    require(sys.version_info >= (3, 10), "Use Python 3.10 or later.")
    require(args.jobs >= 1, "Use a positive job count.")
    require(sys.flags.optimize == 0, "Run without -O or PYTHONOPTIMIZE.")
    links(integrity(args.strict) | {MANIFEST.name})
    reports()
    if args.lean:
        rebuild(args.jobs)
    else:
        print("The offline check reads stored Lean reports. Use --lean for fresh compilation.")


if __name__ == "__main__":
    main()
