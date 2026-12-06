"""Statistics for the submission-level native CZ checks in the manuscript."""
from collections import defaultdict
from csv import DictReader
from dataclasses import dataclass
from decimal import Decimal, ROUND_HALF_UP
from math import hypot, isfinite, sqrt
from statistics import NormalDist, mean, stdev

FIELDS = {"stage", "repeat", "branch", "amplitude", "phase", "k", "shots", "platform_p"}
STAGES = {"candidate", "diagnose_drift", "validate_drift", "validate_repair"}


def wilson(correct, shots):
    """Pointwise 95% Wilson score interval for a raw correct-output frequency."""
    if not (shots > 0 and 0 <= correct <= shots):
        raise ValueError("Expected a positive shot total and a valid success count.")
    z = NormalDist().inv_cdf(0.975)
    p = correct / shots
    scale = 1 + z*z/shots
    center = (p + z*z/(2*shots)) / scale
    half = z * sqrt(p*(1-p)/shots + z*z/(4*shots*shots)) / scale
    return center - half, center + half


@dataclass(frozen=True)
class Submission:
    repeat: int
    correct: int
    shots: int
    probability: float


def read_groups(path, dataset):
    groups = defaultdict(dict)
    names = set()
    with path.open(encoding="utf-8-sig", newline="") as stream:
        reader = DictReader(stream)
        missing = FIELDS - set(reader.fieldnames or ())
        if dataset is not None and "dataset" not in (reader.fieldnames or ()):
            missing.add("dataset")
        if missing:
            raise ValueError(f"Missing CSV fields: {', '.join(sorted(missing))}")
        for line, row in enumerate(reader, 2):
            name = row.get("dataset", "")
            if dataset is not None and name != dataset:
                continue
            names.add(name)
            stage, branch = row["stage"], int(row["branch"])
            pair = (float(row["amplitude"]), float(row["phase"]))
            shot = Submission(int(row["repeat"]), int(row["k"]), int(row["shots"]),
                              float(row["platform_p"]))
            if (stage not in STAGES or branch not in (0, 1) or not all(map(isfinite, pair))
                    or shot.repeat < 0 or shot.shots <= 0 or not 0 <= shot.correct <= shot.shots
                    or not 0 <= shot.probability <= 1):
                raise ValueError(f"Invalid submission in CSV line {line}.")
            group = groups[stage, branch, pair]
            if shot.repeat in group:
                raise ValueError(f"Repeated submission key in CSV line {line}; select one run with --dataset.")
            group[shot.repeat] = shot
    if len(names) != 1:
        raise ValueError("Select exactly one nonempty run with --dataset or use a single-run CSV.")
    return {key: sorted(batch.values(), key=lambda row: row.repeat) for key, batch in groups.items()}


def check_batch(batch, repeats, shots):
    if [row.repeat for row in batch] != list(range(repeats)) or any(row.shots != shots for row in batch):
        raise ValueError(f"Expected repeats 0 through {repeats-1}, each with {shots} shots.")


def raw_counts(batch):
    return sum(row.correct for row in batch), sum(row.shots for row in batch)


def select(candidates):
    scores = {pair: mean(row.probability for row in batch) for pair, batch in candidates.items()}
    best = max(scores.values())
    winners = [pair for pair, score in scores.items() if score == best]
    if len(winners) != 1:
        raise ValueError("The platform-mean ranking has no unique winner.")
    return winners[0]


def split_candidates(groups, analysis):
    pairs = {(0.92, 0.0), (0.96, 0.0), (1.0, 0.0), (1.04, 0.0)}
    repeats, shots = 2, 100
    if analysis == "g55":
        pairs = {(0.92, 0.0), (0.96, -0.3), (1.0, -0.3), (1.0, 0.0)}
        repeats, shots = 3, 300
    candidates = {pair: batch for (stage, branch, pair), batch in groups.items()
                  if stage == "candidate" and branch == 1}
    if set(candidates) != pairs:
        raise ValueError(f"Expected the four branch-1 candidate settings for {analysis.upper()}.")
    for batch in candidates.values():
        check_batch(batch, repeats, shots)
    full = select(candidates)
    training = {pair: batch[:-1] for pair, batch in candidates.items()}
    split = select(training)
    print(f"Full scan selected {full}; first {repeats-1} submission(s) per candidate selected {split}.")
    for pair, batch in sorted(candidates.items()):
        held = batch[-1]
        print(f"Held-out branch 1 at {pair}: {held.correct}/{held.shots}.")
    return full


def difference_pp(after, before):
    k1, n1 = after
    k0, n0 = before
    gain = 100 * (Decimal(k1) / n1 - Decimal(k0) / n0)
    return gain.quantize(Decimal("0.01"), rounding=ROUND_HALF_UP)


def compare_scales(groups, selected, neighbor):
    counts = []
    for scale in (selected, neighbor):
        batch = groups.get(("candidate", 1, (scale, 0.0)), [])
        check_batch(batch, 4, 400)
        counts.append(raw_counts(batch))
    (k1, n1), (k0, n0) = counts
    p1, p0 = k1 / n1, k0 / n0
    l1, u1 = wilson(k1, n1)
    l0, u0 = wilson(k0, n0)
    difference = p1 - p0
    low = difference - hypot(p1 - l1, u0 - p0)
    high = difference + hypot(u1 - p1, p0 - l0)
    print(f"Branch 1, scale {selected:.2f} vs {neighbor:.2f}: {k1}/{n1} vs {k0}/{n0}.")
    print(f"Raw difference {difference_pp(*counts)} pp; 95% Newcombe interval [{100*low:.2f}, {100*high:.2f}] pp.")


def high_count_scan(groups):
    scales = (0.92, 0.96, 1.00, 1.04)
    expected = [("diagnose_drift", 1, (0.84, 0.0))]
    expected.extend(("candidate", 1, (scale, 0.0)) for scale in scales)
    scan = {key: rows for key, rows in groups.items() if key[0] in {"diagnose_drift", "candidate"}}
    if set(scan) != set(expected):
        raise ValueError("Expected the G24 baseline and four branch-1 candidate scales at zero phase.")
    candidates = {}
    for key in expected:
        stage, _, pair = key
        batch = scan[key]
        check_batch(batch, 4, 400)
        k, n = raw_counts(batch)
        low, high = wilson(k, n)
        platform_mean = mean(row.probability for row in batch)
        print(f"Scan scale {pair[0]:.2f}: raw {k}/{n} ({100*k/n:.2f}%), "
              f"95% Wilson interval [{100*low:.2f}, {100*high:.2f}]%; platform mean {platform_mean:.4f}.")
        if stage == "candidate":
            candidates[pair] = batch
    chosen = select(candidates)
    print(f"Selected scale {chosen[0]:.2f} by mean platform probability on branch 1.")
    index = scales.index(chosen[0])
    for neighbor_index in (index - 1, index + 1):
        if 0 <= neighbor_index < len(scales):
            compare_scales(groups, chosen[0], scales[neighbor_index])
    return chosen


def validate(groups, analysis, chosen):
    repeats, shots, baseline = {
        "g24": (3, 150, 0.84), "g24-high-count": (10, 600, 0.84),
        "g25": (10, 600, 0.88), "g55": (8, 500, 0.84),
    }[analysis]
    arms = {key: batch for key, batch in groups.items() if key[0].startswith("validate_")}
    expected = {(stage, branch, pair) for branch in (0, 1) for stage, pair in
                (("validate_drift", (baseline, 0.0)), ("validate_repair", chosen))}
    if set(arms) != expected:
        raise ValueError("Validation must contain the baseline and the fixed corrected setting on both branches.")
    for (stage, branch, pair), batch in sorted(arms.items()):
        check_batch(batch, repeats, shots)
        if analysis == "g24":
            probabilities = [row.probability for row in batch]
            print(f"{stage}, branch {branch}, scale {pair[0]:.2f}: individual platform probabilities"
                  f" {probabilities}; mean {mean(probabilities):.4f}, SE {stdev(probabilities)/sqrt(repeats):.4f}.")
    print(f"Independent validation submissions: {sum(map(len, arms.values()))}.")
    for branch in (0, 1):
        before = raw_counts(arms["validate_drift", branch, (baseline, 0.0)])
        after = raw_counts(arms["validate_repair", branch, chosen])
        pp = difference_pp(after, before)
        print(f"Branch {branch}: {before[0]}/{before[1]} -> {after[0]}/{after[1]}; raw gain {pp} pp.")
        if analysis == "g24-high-count":
            corrected_mean = mean(row.probability for row in arms["validate_repair", branch, chosen])
            print(f"Branch {branch}: raw frequency {100*before[0]/before[1]:.2f}% -> "
                  f"{100*after[0]/after[1]:.2f}%; corrected platform mean {corrected_mean:.4f}.")


def report(path, analysis, dataset):
    groups = read_groups(path, dataset)
    if analysis == "g24-adjacent":
        compare_scales(groups, 1.00, 0.96)
        return
    if analysis == "g24-high-count":
        chosen = high_count_scan(groups)
    elif analysis == "g25":
        # The G25 comparison starts with the fixed amplitude used for validation.
        chosen = (1.0, 0.0)
    else:
        chosen = split_candidates(groups, analysis)
    validate(groups, analysis, chosen)
