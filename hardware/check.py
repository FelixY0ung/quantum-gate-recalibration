"""Recalculate native CZ selection and validation from an authorized CSV."""
import argparse
from csv import DictReader
from pathlib import Path

if __package__:
    from .submissions import report, wilson
else:
    from submissions import report, wilson


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path, help="Authorized aggregate or submission-level CSV; see hardware/README.md")
    parser.add_argument("--submissions", choices=("g24", "g24-high-count", "g24-adjacent", "g25", "g55"),
                        help="Use submission-level input for the specified manuscript analysis.")
    parser.add_argument("--dataset", help="Run identifier to select in a multi-run submissions CSV.")
    args = parser.parse_args()
    if args.submissions:
        try:
            report(args.table, args.submissions, args.dataset)
        except (ValueError, OSError) as error:
            parser.exit(1, f"{error}\n")
        return
    if args.dataset:
        parser.error("--dataset requires --submissions.")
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
    validation = {}
    for row in rows:
        n = int(row["total_shots"])
        k = int(row["raw_successes"])
        assert n == int(row["submissions"]) * int(row["requested_per_submission"]) and 0 <= k <= n
        if row["stage"] in {"scan_candidate", "scan_reference"}:
            low, high = wilson(k, n)
            print(f"Scan scale {float(row['scale']):.2f}: raw {k}/{n}, 95% Wilson interval [{low:.3f}, {high:.3f}].")
        if row["stage"] == "validation":
            key = (int(row["branch"]), float(row["scale"]))
            assert key not in validation
            assert int(row["submissions"]) == 3 and int(row["requested_per_submission"]) == 150
            validation[key] = row
    assert set(validation) == {(branch, scale) for branch in (0, 1) for scale in (0.84, 1.00)}
    for branch in [0, 1]:
        before, after = (validation[branch, scale] for scale in (0.84, 1.00))
        corrected_mean = float(after["platform_mean"])
        print(f"Independent validation b={branch}: raw {before['raw_successes']}/{before['total_shots']}"
              f" -> {after['raw_successes']}/{after['total_shots']}; platform means"
              f" {float(before['platform_mean']):.4f} -> {float(after['platform_mean']):.4f}.")
        assert corrected_mean > float(before["platform_mean"])
        assert corrected_mean >= 0.95, f"Corrected branch {branch} misses the minimum platform mean."
        assert int(after["raw_successes"]) > int(before["raw_successes"])
    print("Both corrected branches meet the 0.95 minimum mean platform probability.")
    assert int(validation[1, 1.0]["platform_below_0_95"]) == 1


if __name__ == "__main__":
    main()
