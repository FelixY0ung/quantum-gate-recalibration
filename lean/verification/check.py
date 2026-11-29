"""Compare the proof sources and the declarations in a Lean audit transcript."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import re


ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(
    r"^'(PRA\.[^']+)' (?:depends on axioms: \[([^\]]*)\]"
    r"|does not depend on any axioms)$",
    re.MULTILINE,
)


def check_sources():
    manifest = ROOT / "verification/frozen_sources.sha256"
    expected = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        expected[name] = digest
    sources = sorted((ROOT / "PRA").glob("*.lean"))
    actual = {
        path.relative_to(ROOT).as_posix(): sha256(path.read_bytes()).hexdigest()
        for path in sources
    }
    if actual != expected:
        raise SystemExit("The Lean source set differs from the release inventory.")
    reachable = set()
    pending = ["ProofAudit"]
    while pending:
        name = pending.pop()
        if name not in reachable:
            reachable.add(name)
            module = ROOT / "PRA" / f"{name}.lean"
            imports = re.findall(r"^import PRA\.(\w+)", module.read_text(encoding="utf-8"), re.M)
            pending.extend(imports)
    if reachable != {p.stem for p in sources}:
        raise SystemExit("The package contains sources outside the proposition import tree.")
    return len(actual)


def check_transcript(path):
    entry = (ROOT / "PRA/ProofAudit.lean").read_text(encoding="utf-8")
    checks = re.findall(r"^#check (\S+)$", entry, re.MULTILINE)
    requests = re.findall(r"^#print axioms (\S+)$", entry, re.MULTILINE)
    index = json.loads((ROOT / "claim_index.json").read_text(encoding="utf-8"))
    expected = [name for row in index for name in row["declarations"]]
    if [row["proposition"] for row in index] != [1, 2, 3] or checks != expected:
        raise SystemExit("The checked declarations differ from the three-proposition index.")
    if checks != requests or len(set(checks)) != len(checks):
        raise SystemExit("The declaration inventory is inconsistent.")

    # Windows PowerShell 5 redirects native output as UTF-16.
    raw = path.read_bytes()
    encoding = "utf-16" if raw.startswith((b"\xff\xfe", b"\xfe\xff")) else "utf-8-sig"
    seen = []
    transcript = "\n".join(raw.decode(encoding).splitlines())
    for match in REPORT.finditer(transcript):
        name, axioms = match.groups()
        used = {a.strip() for a in (axioms or "").split(",") if a.strip()}
        if used - AXIOMS:
            raise SystemExit(f"Unexpected axiom reported for {name}: {used - AXIOMS}")
        seen.append(name)
    if seen != requests:
        raise SystemExit("The transcript does not contain exactly the expected reports in order.")
    return len(seen)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path, nargs="?", default=ROOT / "verification/reference-audit.txt")
    args = parser.parse_args()
    print(f"{check_sources()} source digests matched, {check_transcript(args.log)} axiom reports checked.")
