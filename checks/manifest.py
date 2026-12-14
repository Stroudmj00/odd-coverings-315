"""Check the distribution's SHA-256 manifest without modifying files."""
from hashlib import sha256
from pathlib import Path, PurePosixPath
import re

ROOT = Path(__file__).resolve().parent.parent


def main():
    manifest = (ROOT / "SHA256SUMS.txt").read_text(encoding="utf8")
    done = set()
    for line in manifest.splitlines():
        m = re.fullmatch(r"([0-9a-f]{64})  ([a-zA-Z0-9._/-]+)", line)
        if not m:
            raise SystemExit("Invalid manifest line")
        expected, name = m.groups()
        path = (ROOT / PurePosixPath(name)).resolve()
        if name in done or ROOT not in path.parents or not path.is_file():
            raise SystemExit("Unexpected or missing file " + name)
        if sha256(path.read_bytes()).hexdigest() != expected:
            raise SystemExit("Checksum mismatch for " + name)
        done.add(name)
    if not {"paper.pdf", "lean/Full315.lean", "lean/Audit.lean", "lean/verify.py"} <= done:
        raise SystemExit("Missing essential manifest entries")
    print(f"PASS. All {len(done)} listed SHA-256 digests match.")


if __name__ == "__main__":
    main()
