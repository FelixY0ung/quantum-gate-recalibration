# Quantum-gate recalibration through measurements targeted at diagnostic blind spots

Code, simulation data and Lean proofs for the manuscript. The method selects measurements that resolve gate changes hidden from the original diagnostics, then uses the combined measurements to choose a feasible pulse correction. [中文使用说明](README_zh.md)

## Reproduce the figures and tables

Use Python 3.14 and the pinned packages. Run these commands from the repository root or an extracted source archive. Output paths are outside the source tree.

```sh
python -B verify.py --strict
python -m pip install -r requirements.txt
python -B studies/reproduce.py --out ../results/studies
python -B tolerance/plot_figure3.py --output-dir ../results/figure3
python -B ccz/results.py --out ../results/ccz
python -B extension/analyse.py --out ../results/extension
```

| Paper result | Data, code and scope |
| --- | --- |
| Figs. 1(b–d), 2 and 3(a,b), Table I | [Open-model studies](studies/README.md) reproduce the numerical witnesses, measurement-design curves and internal comparisons. Fig. 1(a) illustrates the workflow. |
| Fig. 3(a–c) | The [figure script](tolerance/plot_figure3.py) reproduces all three panels. For panel (c) it checks deployment counts and recomputes mean net gains and paired-seed bootstrap intervals at four channel tolerances from 400 fixed benchmark tasks. |
| Fig. 4, Tables II–III | [CCZ replay](ccz/README.md) compares four implementations on 400 benchmark tasks and 32 validation conditions. Mean benchmark gains for our method, ORBIT, SVD and GSC are 17.662, −0.668, −0.902 and 10.300 in units of 10⁻⁶. The paired provisional-update ablation gives 12.253 with the same counts. Across validation, our method leads all 32 conditions in mean net gain and exceeds all three adaptations on 2,473 of 2,560 paired tasks. Fig. 4(g) reports the mean target loss before and after recalibration under matched random drift. |
| Fixed-projection and Choi checks | [Mechanism analysis](extension/README.md) reconstructs the relative Choi errors and the channel-tolerance sensitivity of the projected candidate. |
| Fig. 5 | [Single-qubit study](studies/README.md) reproduces the amplitude selected from finite counts in 10,240 trials and checks the analytical witness and the positive-axis sufficient shot budget. |
| Fig. 6 and native CZ checks | The [hardware guide](hardware/README.md) describes both input formats. Authorized G24 aggregates reproduce scan intervals and validation means. Submission-level input also reproduces individual markers, the G24 and G55 selection splits, the separate five-scale G24 scan with both adjacent-scale intervals, and independent validation gains on G24, G25 and G55. |
| Propositions 1–3 | [Lean project](lean/README.md) identifies the statements, hypotheses and build commands. |

For the full decision and resource audit, including Table III, use `python -B ccz/replay.py --out ../results/ccz` in the [reference solver environment](ccz/README.md#reference-solver-environment). The results command above computes the benchmark and scenario statistics directly from the signed task records.

To regenerate a benchmark task from the pulse model and acquisition seeds, run `python -B ccz/fresh.py --seed 64101 --scene natural`. To regenerate a validation task, use `python -B ccz/scan.py --cell 10 --seed 7624101 --scene mixed_boundary`. Both drivers support `--all`. The study and proof guides describe how to regenerate the single-qubit counts and compile the proposition modules.

The authors license the code and Lean sources under MIT and the simulation data under CC BY 4.0. Cite the manuscript and identify the Git commit used for your analysis. [License texts and attribution](RIGHTS.md) · [Verification record](VERIFICATION.md)
