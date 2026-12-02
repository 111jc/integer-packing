# 一族对称整数点集的平移装填密度与临界周期长度

复现包 v1.0.0 已在 Zenodo 归档，版本 DOI 为 `10.5281/zenodo.24741900`。[Zenodo 归档](https://doi.org/10.5281/zenodo.24741900) · [GitHub Release](https://github.com/111jc/integer-packing/releases/tag/v1.0.0)

[中文阅读稿](paper/zh.pdf) · [本次运行日志](review/run.log)

对 h ≥ 2，最大中心密度为 max{2/(3h+2), 3/(4h+5)}。临界参数 h=4 时恰放 5 个中心的最小周长为 37。

## 复核结果与发表范围

401 个安全声明内核重放。独立状态图复算 h=2 至 24 的密度，直接模圈检查了五中心的两个印刷构造。

阅读稿 r2 署名**梁家聪（Jiacong Liang）**，文末披露 OpenAI Codex 在原稿研究、证明与写作中的作用。引理 1 的判据针对三个连续间距，文中也写明了 Liu–Zhu 先行结果对禁差集合的条件。[论文引用条目](CITATION.cff) · [Liu 与 Zhu 的原文](https://www.math.nsysu.edu.tw/~zhu/papers/distance/Sep29-2007L.pdf)

## 代码、原稿与证据

[整数直线证明](source/Packing/IntegerLine.lean) · [附加核验](evidence/PaperClaims.lean) · [校订稿源](paper/zh.typ)

`paper/` 提供本次署名修订稿 r2 及其可编辑 Typst 源码。`source/` 保存核验时的原版工程，原件中可追溯当时的署名。[文件摘要](FILES.sha256)

## 复现

需要Lean 4.19.0、Lake、Python 3.10+。在整理总库根目录运行以下命令。脚本在临时目录中从源码构建，逐项核对 SHA-256 与原包清单，输出写到 `verification-run/`。

```sh
python research/verify.py integer-packing
```

单项导出包根目录的对应命令为 `python verify.py`。可用 `--lean-bin` 指定 Lean 与 Lake 的 bin 目录。[本项复核命令](checks.json)

## 引用与许可

作者为梁家聪（Jiacong Liang）。代码及 Lean 证明采用 MIT，论文和自制图表采用 CC BY 4.0，第三方材料沿用原许可。[引用信息](CITATION.cff) · [许可适用范围与全文](LICENSE)
