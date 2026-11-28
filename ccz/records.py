"""Read the original groups and apply the final budget-feasible search records."""
import gzip
import hashlib
import json
from pathlib import Path

DATA = Path(__file__).resolve().parent / 'data'
METHODS = ['Proposed', 'ORBIT_style', 'GSC_style', 'SVD_style']
FAMILY = ['ORBIT_style', 'GSC_style', 'Bayesian', 'SVD_style']


def read_groups(stem):
    groups = {}
    with gzip.open(DATA / (stem + '.jsonl.gz'), 'rt', encoding='utf8') as stream:
        for line in stream:
            group = json.loads(line)
            expected = group.pop('sha256')
            encoding = json.dumps(group, sort_keys=True, separators=(',', ':'), allow_nan=False)
            if hashlib.sha256(encoding.encode()).hexdigest() != expected:
                raise ValueError(f"Group checksum failed for {group['job']}")
            key = tuple(group['job'])
            if key in groups:
                raise ValueError(f'Duplicate job {key}')
            group['sha256'] = expected
            groups[key] = group
    return groups


def canonical_groups():
    original = read_groups('main_ccz')
    repaired = read_groups('external_search_v2')
    jobs = {('main', s, c, 1., 0.) for s in range(64101, 64301) for c in (0, 1)}
    if original.keys() != jobs or repaired.keys() != jobs:
        raise ValueError('Incomplete or unexpected set of jobs')
    for key in sorted(jobs):
        old = original.pop(key)
        new = repaired.pop(key)
        if new['parent_original_group_sha256'] != old['sha256']:
            raise ValueError(f'Parent-group checksum failed for {key}')
        rows = {r['method']: r for r in old['rows']}
        overrides = {r['method']: r for r in new['rows']}
        if set(rows) != {'Proposed', *FAMILY} or set(overrides) != {'ORBIT_style', 'SVD_style'}:
            raise ValueError(f'Unexpected comparison family for {key}')
        rows.update(overrides)
        old['rows'] = rows
        yield old
