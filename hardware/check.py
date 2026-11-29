"""Recalculate Fig. 6 CZ selection and validation from an authorized aggregate CSV."""
import argparse
from collections import defaultdict
from csv import DictReader
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path, help="Path to an authorized aggregate CSV; see README.md")
    args = parser.parse_args()
    with args.table.open(encoding="utf-8", newline="") as stream:
        rows = list(DictReader(stream))
    scans = [row for row in rows if row["stage"] == "scan_candidate"]
    chosen = max(scans, key=lambda row: float(row["platform_mean"]))
    raw = {float(row["scale"]): int(row["raw_successes"]) / int(row["total_shots"]) for row in scans}
    tied = sorted(scale for scale, freq in raw.items() if freq == max(raw.values()))
    assert float(chosen["scale"]) == 1.0 and tied == [0.96, 1.0]
    assert len(rows) == 9 and sum(int(row["submissions"]) for row in rows) == 22
    assert sum(int(row["total_shots"]) for row in rows) == 2800
    print(f"Selected scale {chosen['scale']} by platform mean {float(chosen['platform_mean']):.6f}.")
    print(f"Maximum pooled raw frequency {max(raw.values()):.3f} at scales {tied}.")
    by_branch = defaultdict(dict)
    for row in rows:
        n = int(row["total_shots"])
        k = int(row["raw_successes"])
        assert n == int(row["submissions"]) * int(row["requested_per_submission"]) and 0 <= k <= n
        if row["stage"] == "validation":
            by_branch[int(row["branch"])][float(row["scale"])] = row
    for branch in [0, 1]:
        before, after = (by_branch[branch][scale] for scale in (0.84, 1.00))
        print(f"Independent validation b={branch}: raw {before['raw_successes']}/{before['total_shots']}"
              f" -> {after['raw_successes']}/{after['total_shots']}; platform means"
              f" {float(before['platform_mean']):.4f} -> {float(after['platform_mean']):.4f}.")
        assert float(after["platform_mean"]) > float(before["platform_mean"])
        assert int(after["raw_successes"]) > int(before["raw_successes"])
    assert int(by_branch[1][1.0]["platform_below_0_95"]) == 1


if __name__ == "__main__":
    main()
