"""Verify the unpacked distribution, ignoring extra build products."""
from pathlib import Path, PurePosixPath
from hashlib import sha256
import re
import sys

ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / "SHA256SUMS.txt"

def digest(path):
    h = sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()

def run():
    names = set()
    errors = []
    for ln, row in enumerate(MANIFEST.read_text(encoding="utf-8").splitlines(), 1):
        m = re.fullmatch(r"([0-9a-f]{64})  (.+)", row)
        if m is None:
            raise SystemExit("Malformed entry at line %d" % ln)
        expected, name = m.groups()
        rel = PurePosixPath(name)
        p = ROOT / rel
        if (name in names or rel.is_absolute() or "\\" in name or ":" in name
                or ".." in rel.parts or rel.as_posix() != name
                or ROOT not in p.resolve().parents or p == MANIFEST):
            raise SystemExit("Invalid filename in manifest: " + name)
        names.add(name)
        if not p.is_file():
            errors.append("missing: " + name)
        elif digest(p) != expected:
            errors.append("changed: " + name)
    if not names or not {"index.html", "README.md", "verify.py", "integrity.py"} <= names:
        raise SystemExit("Incomplete manifest.")
    if errors:
        raise SystemExit("\n".join(errors))
    print("PASS:",len(names),"files match SHA256SUMS.txt. Extra files are ignored.")

if __name__ == "__main__":
    run()
