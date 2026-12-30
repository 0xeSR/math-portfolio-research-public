"""Check the Lean compiler and Git revisions of the local dependency checkouts."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


def revision(folder):
    git = folder / ".git"
    if git.is_file():
        git = (folder / git.read_text().strip().removeprefix("gitdir: ")).resolve()
    head = (git / "HEAD").read_text().strip()
    if not head.startswith("ref: "):
        return head
    name = head[5:]
    refs = git
    if (git / "commondir").is_file():
        refs = git / (git / "commondir").read_text().strip()
    if (refs / name).is_file():
        return (refs / name).read_text().strip()
    for line in (refs / "packed-refs").read_text().splitlines():
        if line.endswith(" " + name):
            return line.split()[0]
    raise SystemExit("Cannot identify Git revision of " + folder.name)


def main():
    lean = Path(__file__).resolve().parent.parent / "lean"
    os.chdir(lean)
    binary = os.environ.get("LEAN_BIN") or shutil.which("lean")
    if not binary:
        sys.exit("Set LEAN_BIN or put Lean on PATH.")
    version = subprocess.check_output([binary, "--version"], text=True).strip()
    print(version)
    if "version 4.24.0," not in version:
        sys.exit("Expected Lean 4.24.0")
    base = Path(os.environ.get("LEAN_PACKAGES", ".lake/packages")).resolve()
    deps = json.loads(Path("lake-manifest.json").read_text())["packages"]
    for dep in deps:
        name = dep["name"]
        rev = revision(base / name)
        if rev != dep["rev"]:
            sys.exit("Revision mismatch for " + name)
        print("MATCH", name, rev)
    print(f"PASS {len(deps)} pinned revisions match Git HEAD.")
    print("Scope excludes local file modifications and cached object provenance.")


if __name__ == "__main__":
    main()
