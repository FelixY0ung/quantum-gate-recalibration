# 量子门再校准论文复现包

本仓库提供论文的仿真数据、代码、Lean 证明及图 6 的真机分析脚本。克隆仓库或解压源码包后，在根目录执行以下命令。数值环境为 Python 3.14。

```sh
python -B verify.py --strict
python -m pip install -r requirements.txt
python -B studies/reproduce.py --out ../results/studies
python -B ccz/replay.py --out ../results/ccz
python -B extension/analyse.py --out ../results/extension
```

- [图 1–3、图 5 和表 I](studies/README.md) 涵盖诊断盲方向、测量选择、内部对照及单比特有限计数结果。
- [图 4(a–c) 和表 II–III](ccz/README.md) 比较本文方法与 ORBIT、GSC、SVD 三种适配。400 项任务来自 200 个物理种子，每个种子对应两个场景。两候选方法与资源匹配 GSC 的平均净收益分别为 12.253 和 10.300（单位为 `10^-6`）。三项配对检验一起进行 Holm 校正。
- [图 4(d,e) 和稳健性检查](extension/README.md) 给出漂移幅值图、耗散变化和固定候选的四档容差复算。
- [图 6](hardware/README.md) 提供器件幅值选择与独立验证的分析程序和输入格式。复算真机数据需要另行取得汇总输入。
- [命题 1–3](lean/README.md) 给出 Lean 声明、适用条件及编译步骤。

项目代码和 Lean 证明使用 MIT 许可证，仿真数据使用 CC BY 4.0。引用时请注明论文，并记录复算所用的 Git 提交。[许可与署名](RIGHTS.md)
