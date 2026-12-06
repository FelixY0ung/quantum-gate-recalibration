"""Reproduce the random-drift Choi linearization errors in Sec. VI C."""
import argparse
import csv
from pathlib import Path
from statistics import mean


SOURCE = Path(__file__).with_name("scan_tasks.csv")
RADII = (0.01, 0.03, 0.06, 0.10)
SEEDS = tuple(range(9812401, 9812413))
NOMINAL_RATE = 0.002


def scan_cells():
    errors = {radius: {} for radius in RADII}
    with SOURCE.open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream):
            radius = float(row["radius"])
            seed = int(row["seed"])
            rates = float(row["true_gamma1_T"]), float(row["true_gammaphi_T"])
            if (
                radius not in errors
                or row["direction"] != "random"
                or rates != (NOMINAL_RATE, NOMINAL_RATE)
            ):
                raise ValueError(f"Unexpected Choi study condition at radius {radius}, seed {seed}")
            if seed in errors[radius]:
                raise ValueError(f"Duplicate seed {seed} at radius {radius}")
            errors[radius][seed] = float(row["choi_residual"]) / float(row["choi_signal"])

    cells = []
    for radius, sample in errors.items():
        if tuple(sorted(sample)) != SEEDS:
            raise ValueError(f"Incomplete seed cohort at radius {radius}")
        cells.append({
            "radius": radius,
            "tasks": len(sample),
            "mean_relative_error": mean(sample.values()),
        })
    return cells


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="Write the per-radius means to scan_cells.csv")
    args = parser.parse_args()
    cells = scan_cells()
    for cell in cells:
        print(
            f"r={cell['radius']:.2f}  n={cell['tasks']}  "
            f"mean relative error={cell['mean_relative_error']:.3%}"
        )
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        with (args.out / "scan_cells.csv").open("w", encoding="utf-8", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=list(cells[0]))
            writer.writeheader()
            writer.writerows(cells)


if __name__ == "__main__":
    main()
