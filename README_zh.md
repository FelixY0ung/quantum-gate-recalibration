# 量子门再校准论文复现包

本仓库提供论文的仿真数据、代码、Lean 证明及图 6 的真机分析脚本。克隆仓库或解压源码包后，在根目录执行以下命令。数值环境为 Python 3.14。

```sh
python -B verify.py --strict
python -m pip install -r requirements.txt
python -B studies/reproduce.py --out ../results/studies
python -B tolerance/plot_figure3.py --output-dir ../results/figure3
python -B ccz/results.py --out ../results/ccz
python -B extension/analyse.py --out ../results/extension
```

- [图 1、图 2、图 3(a,b)、图 5 和表 I](studies/README.md) 涵盖诊断盲方向、测量选择、内部对照及单比特有限计数结果。
- [图 3(a–c) 绘图程序](tolerance/plot_figure3.py) 可重建三联图。图 3(c) 读取相同 400 项任务在四档通道容差下的配对记录，核对完整部署规则的更新数、平均净收益及按物理种子重采样的区间。
- [图 4 和表 II–III](ccz/README.md) 比较本文方法、ORBIT、SVD 和 GSC。400 项基准任务的平均目标损失降幅依次为 17.662、−0.668、−0.902 和 10.300，单位均为 10⁻⁶。表 II(A) 单列相同测量记录下的预备更新消融结果 12.253。另有 40 个物理种子，每个种子配两种边界，覆盖 32 个验证场景。本文方法在 32 个场景中的平均净收益均居首，在 2,560 项配对任务中的 2,473 项同时超过三种适配方案。图 4(g) 给出匹配模型下随机漂移的校正前后平均目标损失。
- [第 VI.C 节的随机漂移检验](extension/README.md) 用相同的 12 个种子复算四档漂移范数下的一阶 Choi 预测相对误差。可运行 `python -B ccz/fresh.py` 从波形和种子重建基准任务，或运行 `python -B ccz/scan.py --cell 10 --scene mixed_boundary` 重建失配场景。
- 逐任务重建候选校正、核对资源账目及表 III，请在[参考求解环境](ccz/README.md#reference-solver-environment)运行 `python -B ccz/replay.py --out ../results/ccz`。上面的 `results.py` 命令直接从逐任务记录复算统计结果。
- [图 6 和原生 CZ 验证](hardware/README.md) 提供两种授权输入的使用说明。G24 汇总输入可重算逐档区间与验收均值。逐提交输入可复算 图 6(b) 中的单次观测与组均值、G24 高采样批次的完整五档扫描及两个相邻档差值区间、G24 与 G55 的留出复核，以及 G24、G25 和 G55 的独立分支验收增益。
- [命题 1–3](lean/README.md) 给出 Lean 声明、适用条件及编译步骤。

项目代码和 Lean 证明使用 MIT 许可证，仿真数据使用 CC BY 4.0。引用时请注明论文，并记录复算所用的 Git 提交。[许可与署名](RIGHTS.md)
