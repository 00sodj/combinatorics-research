"""Compile and replay only the specified modules. Requires Lake and the mathlib cache."""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
MODULES=("Cyclic","Distance","Terminal","DeepShadows")
BINDIR=Path(".lake/build/lib/lean")


def run(cmd):
    print("+", " ".join(cmd), flush=True)
    subprocess.run(cmd, cwd=ROOT, check=True)


if __name__=="__main__":
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--only", choices=MODULES, nargs="+", help="default: all modules")
    arg.add_argument("--compile-only", action="store_true", help="skip the extra replay")
    opts=arg.parse_args()
    if shutil.which("lake") is None:
        sys.exit("Lake is missing from PATH. Install Lean with elan, then run lake update and lake exe cache get once.")
    (ROOT / BINDIR).mkdir(parents=True, exist_ok=True)
    run(["lake", "env", "lean", "--version"])
    for name in (opts.only or MODULES):
        run(["lake","env","lean","-j1","-DwarningAsError=true","-o",
             (BINDIR / (name+".olean")).as_posix(),name+".lean"])
        if not opts.compile_only:
            run(["lake","env","leanchecker","-v",name])
    print("All selected Lean checks passed.")
