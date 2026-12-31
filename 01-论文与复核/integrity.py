"""Verify the original file contents listed in SHA256SUMS. Standard library only."""
from pathlib import Path
from hashlib import sha256

root=Path(__file__).resolve().parent
checked=0
failures=[]
for row in (root/'SHA256SUMS').read_text(encoding='utf-8').splitlines():
    expected, name=row.split('  ',1)
    path=(root/name).resolve()
    if not path.is_relative_to(root) or not path.is_file():
        failures.append("Missing or invalid: "+name)
    elif sha256(path.read_bytes()).hexdigest()!=expected:
        failures.append("Changed: "+name)
    checked+=1
if failures or not checked:
    raise SystemExit('\n'.join(failures) or "No entries in manifest")
print('Verified',checked,'files, SHA-256.')
