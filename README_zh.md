# R17 论文公开支持包

对应英文稿 *Quantum-gate recalibration through measurements targeted at diagnostic blind spots*。如想最快核对论文结论，先复算图 4 和表 II，再看单任务从脉冲和随机种子出发能否得到相同的计数。目录中的脚本在本地运行。

| 要核查的问题 | 从哪里开始 |
| --- | --- |
| 主方法和三种对照在同一组任务上表现怎样？ | [CCZ 主实验](ccz/README.md)。400 项任务来自 200 个种子，各含两个场景。可以查看原始仿真直方图，复算净增益、损失增加数、区间和资源用量。表 II 把设置数、shots 和 CCZ 调用数分别列出。 |
| 什么是诊断盲方向，补测为何有效？ | [开放模型及有限计数研究](studies/README.md)。图 1(b–d)、图 2、图 3 和表 I 在这里。图 1(a) 是方法示意图。图 5 附有全部 10,240 次抽样记录、重新采样的程序及一份可用有理数检验的实例。 |
| 数学命题对应哪些机器证明？ | [Lean 工程](lean/README.md)。使用 Lean 4.19.0 和锁定提交的 mathlib。正文三条命题可沿索引查到证明及其假设；具体构建与审计见分区说明。 |
| 图 6 的幅值怎样选出？ | [真机分析说明](hardware/README.md)。公开包提供程序及输入表格式。选择依据是分支 1 的平台概率，0.96 和 1.00 两档的原始频率均为 0.950。真机测量数据不随本包分发。 |
| 后续增补实验能否复核？ | [增补实验](extension/README.md)。228 项新增仿真与原 400 项分开记录。四档容差重放共用原来的候选，不增加独立样本数。 |

**使用方法。** 解压后在 `PRA_R17_support` 目录运行以下命令。第一条只需 Python 标准库。数值程序测试所用环境为 Python 3.14，输出写到包外，便于保持初始文件校验值。

```sh
python -B verify.py --strict
python -B -m pip install -r requirements.txt
python -B ccz/replay.py --out ../results/ccz
python -B ccz/fresh.py --seed 64101 --scene natural
python -B studies/reproduce.py --out ../results/studies
python -B extension/analyse.py
```

**许可与署名。** 本项目代码和 Lean 证明使用 MIT。仿真输入、抽样记录和结果数据使用 CC BY 4.0。引用请注明论文题名、作者、版本 R17、资源包日期 2026-11-28 和相应许可证。具体适用目录、第三方依赖及署名示例见[许可说明](RIGHTS.md)。
