"""Resolve assets relative to this release and use one numerical thread per worker."""
import json
import os
from pathlib import Path

for key in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS', 'NUMBA_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[key] = '1'
MODEL = Path(__file__).resolve().parents[1] / 'model'
LIMITED = MODEL

def read(path):
    return json.loads(Path(path).read_text(encoding='utf8'))
