"""Re-run frozen certificates with clean Python subprocesses and compare logs."""
from pathlib import Path
from subprocess import run
from sys import executable
import time

for name in ("check_transitions", "check_uniqueness", "audit_unique", "check_last",
             "poly_check", "check_all", "audit_middle", "check_minimal"):
    begin = time.monotonic()
    result = run([executable, "-X", "utf8", "-B", name+".py"], text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError((name, result.stderr, result.stdout[-500:]))
    log = Path(name+".log").read_bytes()
    expected = log.decode("utf-16" if log.startswith(b"\xff\xfe") else "utf-8-sig")
    if result.stdout.splitlines() != expected.splitlines():
        raise ArithmeticError((name, "changed output", result.stdout[-500:], expected[-500:]))
    print(name, "verified", len(result.stdout.splitlines()), "lines,",
          round(time.monotonic()-begin,2),"seconds",flush=True)
