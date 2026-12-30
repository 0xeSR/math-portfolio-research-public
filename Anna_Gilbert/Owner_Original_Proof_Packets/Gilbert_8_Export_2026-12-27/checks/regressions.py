"""Run the selected finite checks in subprocesses. The default writes only to stdout."""
from pathlib import Path
from importlib.metadata import version
import argparse
import os
import platform
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
CODE = ROOT / "code"
TESTS = [
    (1, "check_six.py", "PASS "),
    (1, "bivalued_v3_check.py", "IOMR ALL OK"),
    (1, "bivalued_L2.py MR", "MR ALL OK"),
    (2, "check_rails.py", "PASS "),
    (2, "tw3_partition.py", "ALL OK"),
    (2, "check_disjoint_traces.py", "No violations"),
    (2, "check_path_three.py", "IOMR passed vs CP-SAT"),
    (2, "pw3review_review_pw3.py 13 40 80", "mismatches=0"),
    (3, "check_interval_tw2.py", "500556 potential checks"),
    (4, "check_clique.py", "PASS "),
    (4, "clique_to_cut.py 40", "clique exists"),
    (5, "check_ranked_dag.py", "PASS "),
    (5, "dag_reduction_check.py 2 60", "failures=0"),
    (5, "greedy_literal_kappa.py 12 6", "k=12 n=339 m=418 Alg4 output size=12"),
    (5, "deficit_dag.py", "all comparisons passed"),
    (6, "check_er_exposure.py", "PASS 1024"),
    (7, "ladder.py", "N=8 n=18"),
    (8, "check_expansion.py", "PASS 995"),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("questions", type=int, choices=range(1, 9), nargs="*")
    parser.add_argument("--save", type=Path, help="optional output directory for individual reports")
    args = parser.parse_args()
    if args.save:
        args.save.mkdir(exist_ok=True, parents=True)
    selected = [t for t in TESTS if not args.questions or t[0] in args.questions]
    print("Python", platform.python_version(), "NetworkX", version("networkx"),
          "OR-Tools", version("ortools"), "NumPy", version("numpy"), flush=True)
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONHASHSEED="0",
               OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
    env.pop("PYTHONOPTIMIZE", None)
    for question, cmd, marker in selected:
        label = f"Q{question}  python3 {cmd}"
        print(label, flush=True)
        run = subprocess.run([sys.executable, "-B", *cmd.split()], cwd=CODE, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        report = run.stdout
        if run.returncode or marker not in report or re.search(r"\b(FAIL|FAILURE|MISMATCH|Traceback)\b", report):
            print(report)
            raise SystemExit("Failed: " + label)
        if args.save:
            name = f"Q{question}_{Path(cmd.split()[0]).stem}.txt"
            (args.save / name).write_text(label + "\n\n" + report, encoding="utf-8")
        else:
            print(report, end="")
    print(f"PASS {len(selected)} regression programs.")


if __name__ == "__main__":
    main()
