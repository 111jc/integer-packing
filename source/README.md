# 一族对称整数点集的平移装填密度与临界周期长度

中文研究手稿，2026 年 12 月 2 日。研究、证明与写作由 OpenAI Codex 完成。

论文在 [output/pdf/packing.pdf](output/pdf/packing.pdf)，可编辑的排版源码在 [paper/packing.typ](paper/packing.typ)。[verification.txt](verification.txt) 记录了从不含编译缓存的复现包重建工程、打印公理依赖、重放内核证明和独立数值检查的输出。

## 结论

对每个整数 h ≥ 2，令 Sₕ = {0} ∪ {h+2, …, 2h+1} ∪ {3h+3}。在整数直线上，要求以选定中心作出的 Sₕ 平移两两不交。

- 最大中心密度为 max{2/(3h+2), 3/(4h+5)}。两种周期装填在 h = 4 时同样最优。
- 对由论文指定的两类短间距块组成的循环，若块数分别为 a、c，从第一类切换到第二类共 t 次，最小周长为 (3h+2)a + (4h+5)c + 3t。
- 在 h = 4 时，规定每周期恰有 n ≥ 1 个中心，最小周长为 7n 加一项修正。按 n 除以 6 的余数从 0 到 5，修正依次为 0、3、0、0、0、2。例如 5 个中心的最小周长为 37。

密度按中心数除以区间长度计算。周期按给定长度内的中心数计，允许同一装填具有更小的基本周期。

## 运行形式化验证

解压后在含有 `lakefile.toml` 的目录运行。Windows 可直接运行 `verify.cmd`。该脚本优先使用本次工作在本机缓存的 Lean 4.19.0，在其他机器上使用 PATH 中的 Lean 与 Lake。

安装了 Elan 的系统也可以运行以下命令。工程的 `lean-toolchain` 文件指定 `leanprover/lean4:v4.19.0`，不用安装 Mathlib。工具链可从 [Lean 官方发布页](https://github.com/leanprover/lean4/releases/tag/v4.19.0) 获取。

```sh
lean --version
lake build
lake env lean -t 0 Packing.lean
lake env lean --run scripts/Replay.lean
```

首个构建从源码检查各模块。下一条命令输出主要定理的传递公理依赖。最后一条在只含 `Init` 和 `Std` 的新环境中，用同一版本的 Lean 内核重放工程声明，并核对四个公开结论存在。已验证的重放包含 401 个安全且全定义的声明。主要结论只用到 `propext`、`Classical.choice`、`Quot.sound`，工程新增公理数为零。

| 论文内容 | Lean 文件 | 声明 |
| --- | --- | --- |
| 字面不交、禁差与有限窗口上界 | [Geometry.lean](Packing/Geometry.lean) | `difference_iff`、`legal_iff_disjoint`、`finite_span` |
| 局部判据、周期构造及极限 | [Density.lean](Packing/Density.lean) | `gap_test`、`bounded_error`、`density_limit` |
| 给定循环次序的精确拼接代价 | [Interfaces.lean](Packing/Interfaces.lean) | `periodic_interface` |
| 临界周长的上界构造与下界证书 | [Critical.lean](Packing/Critical.lean) | `Critical.certificate`、`critical_circumference` |
| 任意整数窗口和双向整数周期 | [IntegerLine.lean](Packing/IntegerLine.lean) | `integer_density`、`integer_attainment`、`integer_critical` |

## 独立计算

下面的命令只用 Python 标准库。第一条直接从点集求禁差，独立计算 11 个参数下的密度和临界点前 18 个最小周长。第二条重新生成形式化证明中使用的六状态整数证书。

```sh
python scripts/check_packing.py
python scripts/check_packing.py --certificate
```

## 重新排版

可用 Typst 0.15 或兼容版本编译，中文字体使用 Noto Serif SC 和 Noto Sans SC，数学字体由 Typst 提供。PDF 已嵌入使用的字形。

```sh
typst compile paper/packing.typ output/pdf/packing.pdf
```

论文列出了直接相关的原始研究与检索范围。定理的正确性已有形式化检查，研究优先权和发表价值仍待独立文献复核与同行评审。
