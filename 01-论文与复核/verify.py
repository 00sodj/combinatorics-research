"""Re-run the finite certificates and optional enumerations. No downloads.

Run "python verify.py" from any directory for a selection of certificates
and small illustrative tests. Run "python verify.py --full" to use the larger
enumeration bounds in the papers. Lean is checked separately, see README.md.
"""
from pathlib import Path
import argparse
import os
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parent

# Each triple contains a script, brief arguments and extended arguments.
JOBS = [
    ("shadows/check_chains.py", "quick", ""),
    ("shadows/check_shadow_all.py", None, ""),
    ("shadows/check_shadow_t.py", None, ""),
    ("shadows/check_phase.py", "quick", ""),
    ("shadows/check_shadow_both.py", None, ""),
    ("shadows/check_shadow_small.py", None, ""),
    ("shadows/check_frontier.py", "", ""),
    ("shadows/verify_weighted.py", "", ""),
    ("trees/check_all.py", "quick", ""),
    ("trees/poly_check.py", "", ""),
    ("trees/check_uniqueness.py", "", ""),
    ("trees/check_transitions.py", "", ""),
    ("trees/check_last.py", None, ""),
    ("trees/audit_unique.py", None, ""),
    ("trees/audit_middle.py", None, ""),
    ("trees/audit_spider_geometry.py", "", ""),
    ("cyclic/verify_unique.py", None, ""),
    ("cyclic/verify_profile.py", None, ""),
    ("cyclic/verify_course.py", None, ""),
    ("trees/check_spider.py", "", ""),
    ("trees/check_minimal.py", "122 125", ""),
    ("cyclic/verify_information.py", "", ""),
    ("cyclic/verify_endpoints.py", "", ""),
    ("cyclic/verify_gap.py", "", ""),
    ("cyclic/verify_three.py", "", ""),
    ("cyclic/verify_five.py", "", ""),
    ("cyclic/check_thresholds.py", "", ""),
    ("shadows/check_shadow_quant.py", "", ""),
    ("shadows/check_shadow_two.py", "", ""),
    ("shadows/check_cube.py", "", ""),
    ("trees/check_ordinary.py", "22", "45"),
    ("trees/check_trees.py", "11 128", "18 1024"),
    ("trees/check_cuts.py", "6", "10"),
    ("trees/check_weighted.py", "9 6 13", "18 10 28"),
    ("permutations/check_rajchgot.py", "--sum 4 --nmax 18 --brute 7",
        "--sum 6 --nmax 80 --brute 9 --extra 4"),
]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--full", action="store_true", help="use the enumeration bounds in the manuscripts")
    ap.add_argument("--only", nargs="+", help="optional script stems, for example verify_five")
    ap.add_argument("--record", type=Path, help="optional directory for UTF-8 logs")
    args = ap.parse_args()
    if sys.version_info < (3, 10):
        ap.error("Please run with Python 3.10 or newer.")
    if args.only and set(args.only) - {Path(j[0]).stem for j in JOBS}:
        ap.error("Unknown script. Choose from: " + " ".join(Path(j[0]).stem for j in JOBS))
    if args.record:
        args.record.mkdir(exist_ok=True, parents=True)
    # Do not let interpreter settings disable any assertions in a verifier.
    env = os.environ.copy()
    env.pop("PYTHONOPTIMIZE", None)
    env["PYTHONIOENCODING"] = "utf-8"
    started = monotonic()
    runs = 0
    for script, short, full in JOBS:
        stem = Path(script).stem
        if args.only and stem not in args.only:
            continue
        options = full if args.full else short
        if options is None:
            if args.only:
                options = full
            else:
                print(f"Skipping {stem}, enabled in --full.")
                continue
        print(f"\nRunning {script} {options}".rstrip(), flush=True)
        run = subprocess.run([sys.executable, "-B", "-u", script, *options.split()],
                             cwd=ROOT, env=env, encoding="utf-8",
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(run.stdout.rstrip(), flush=True)
        if run.returncode:
            raise SystemExit(f"FAILED: {script}, exit={run.returncode}")
        if args.record:
            (args.record / (stem + ".txt")).write_text(run.stdout, encoding="utf-8")
        runs += 1
        print(f"PASS {stem}. Elapsed {monotonic()-started:.1f} s.", flush=True)
    print(f"\nAll {runs} selected jobs passed. Analytic reductions and Lean are separate.")


if __name__ == "__main__":
    main()
