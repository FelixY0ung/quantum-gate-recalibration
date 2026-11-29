# Quantum-gate recalibration through measurements targeted at diagnostic blind spots

Code, simulation data and Lean proofs for the manuscript. The CCZ comparison includes the proposed controller and the ORBIT, GSC and SVD adaptations. [中文使用说明](README_zh.md)

## Reproduce the figures and tables

Use Python 3.14 and the pinned packages. Run these commands from the repository root or an extracted source archive. Output paths are outside the source tree.

```sh
python -B verify.py --strict
python -m pip install -r requirements.txt
python -B studies/reproduce.py --out ../results/studies
python -B ccz/replay.py --out ../results/ccz
python -B extension/analyse.py --out ../results/extension
```

| Paper result | Data, code and scope |
| --- | --- |
| Figs. 1(b–d), 2 and 3, Table I | [Open-model studies](studies/README.md) reproduce the numerical witnesses, measurement-design curves and internal comparisons. Fig. 1(a) illustrates the workflow. |
| Fig. 4(a–c), Tables II–III | [CCZ replay](ccz/README.md) reconstructs all four methods on 400 tasks from 200 physical seeds. Mean net gains for the two-candidate method and resource-matched GSC are 12.253 and 10.300 in units of `10^-6`. The three paired tests form one Holm family. |
| Fig. 4(d,e) and the drift, dissipation and tolerance checks | [Drift-scan analysis](extension/README.md) regenerates the two panels and evaluates four tolerances on the same 400 candidates. |
| Fig. 5 | [Single-qubit study](studies/README.md) reproduces the finite-count corrections from 10,240 draws and checks the analytical witness. |
| Fig. 6 | [Native CZ analysis](hardware/README.md) gives the analysis program and the input schema. Reanalysis of device measurements requires access to the aggregate input. |
| Propositions 1–3 | [Lean project](lean/README.md) identifies the statements, hypotheses and build commands. |

To regenerate a main CCZ task from the pulse model and seed, run `python -B ccz/fresh.py --seed 64101 --scene natural`. The CCZ guide explains how to run all 400. See the study guide to regenerate the single-qubit counts and the Lean guide to compile the proofs.

The authors license the code and Lean sources under MIT and the simulation data under CC BY 4.0. Cite the manuscript and identify the Git commit used for your analysis. [License texts and attribution](RIGHTS.md) · [Verification record](VERIFICATION.md)
