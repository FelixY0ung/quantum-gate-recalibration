"""Stream the shared benchmark observations, provisional decisions, and external protocols."""
import gzip
import json
from pathlib import Path

DATA = Path(__file__).resolve().parent / 'data'
METHODS = ['Proposed', 'ORBIT_style', 'GSC_style', 'SVD_style']


def canonical_groups():
    jobs = [('main', seed, scene, 1.0, 0.0) for seed in range(64101, 64301) for scene in (0, 1)]
    with gzip.open(DATA / 'main_ccz.jsonl.gz', 'rt', encoding='utf8') as stream:
        for job, line in zip(jobs, stream, strict=True):
            group = json.loads(line)
            if tuple(group['job']) != job or set(group['rows']) != set(METHODS):
                raise ValueError(f'Unexpected primary task or method set at {job}')
            if (group['seed'], group['scene']) != (job[1], ('natural', 'mixed_boundary')[job[2]]):
                raise ValueError(f'Inconsistent seed or scene for {job}')
            yield group



def benchmark_decisions():
    with gzip.open(DATA / 'benchmark_decisions.jsonl.gz', 'rt', encoding='utf8') as stream:
        return {(row['seed'], row['boundary']): row for row in map(json.loads, stream)}
