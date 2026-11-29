"""Verify the packaged files. Run with --strict on a fresh extraction."""
import argparse
import hashlib
import os
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parent
MANIFEST = "MANIFEST.sha256"


def digest(path):
    with path.open("rb") as stream:
        h = hashlib.sha256()
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--strict", action="store_true", help="also report additional files")
    args = parser.parse_args()
    seen = set()
    failures = []
    for line in (ROOT / MANIFEST).read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        relative = PurePosixPath(name)
        if (relative.is_absolute() or "\\" in name or ":" in name or ".." in relative.parts
                or name != relative.as_posix() or name in seen or name == MANIFEST):
            raise ValueError(f"Invalid manifest entry: {name}")
        seen.add(name)
        path = ROOT / relative
        if not path.is_file() or path.is_symlink() or digest(path) != expected:
            failures.append(name)
    if args.strict:
        contents = set()
        for directory, folders, files in os.walk(ROOT):
            if Path(directory) == ROOT:
                folders[:] = [folder for folder in folders if folder != ".git"]
                files = [name for name in files if name != ".git"]
            for name in files:
                contents.add((Path(directory) / name).relative_to(ROOT).as_posix())
        extras = contents - seen - {MANIFEST}
        failures.extend(f"additional file: {name}" for name in sorted(extras))
    if failures:
        raise SystemExit("\n".join(failures))
    print(f"SHA-256 verified for {len(seen)} files.")


if __name__ == "__main__":
    main()
