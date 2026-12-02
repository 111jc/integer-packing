#set document(
  title: "一族对称整数点集的平移装填密度与临界周期长度",
  author: "OpenAI Codex",
  description: "整数距离图中的精确装填密度、拼接代价与临界周长公式，附 Lean 4 证明",
)
#let ink = rgb("#1B2227")
#let quiet = rgb("#4B565E")
#let rule = rgb("#85919A")
#let serif = ("Libertinus Serif", "Noto Serif SC", "SimSun")
#let sans = ("Noto Sans SC", "Arial", "Microsoft YaHei")
#set text(font: serif, size: 11.7pt, lang: "zh", region: "CN", fill: ink)
#set par(leading: 0.83em, spacing: 0.72em, justify: true)
#set page(paper: "a4", margin: (top: 22mm, bottom: 21mm, left: 24mm, right: 24mm),
  header-ascent: 5mm, footer-descent: 6mm,
  header: context {
    if counter(page).get().first() > 1 {
      set text(font: sans, size: 8pt, fill: quiet)
      [整数平移装填 #h(1fr) 密度与临界周期长度]
      v(1.7mm)
      line(length: 100%, stroke: 0.35pt + rule)
    }
  },
  footer: context align(center, text(size: 9pt, fill: quiet, counter(page).display("1"))))
#set heading(numbering: "1.")
#show heading.where(level: 1): it => block(above: 1em, below: 0.65em)[
  #text(font: sans, size: 15pt, weight: "bold")[#if it.numbering != none [#counter(heading).display("1.") #h(0.26em)]#it.body]
]
#show raw: set text(font: ("Consolas", "DejaVu Sans Mono"), size: 8.5pt)
#set math.equation(numbering: "(1)")
#let statement(label, body) = block(above: 0.78em, below: 0.66em)[*#label*　#body]
#let caption(body) = block(width: 100%, above: 0.35em, below: 0.55em, align(center, text(size: 9pt, body)))
#let data-table(cols, ..cells) = {
  set text(size: 9.7pt)
  table(columns: cols, align: center + horizon, inset: (x: 7pt, y: 3.7pt), stroke: none,
    table.hline(stroke: 0.8pt + ink), ..cells, table.hline(stroke: 0.55pt + ink))
}
#let thin = table.hline(stroke: 0.35pt + rule)
#let bib(n, body) = block(above: 0.26em, below: 0.20em, grid(
  columns: (1.85em,1fr), [#n], body))
#let period-strip(L, points, name) = {
  let step = 2.79mm
  grid(columns: (20mm,1fr), align: left + horizon,
    text(size: 9pt, name),
    box(width: 114mm, height: 11mm, {
      place(top+left, dx: 3mm, dy: 3.2mm,
        line(length: L*step, stroke: 0.6pt+quiet))
      for p in points + (L,) {
        place(top+left, dx: 3mm + p*step - 1.5pt, dy: 3.2mm - 1.5pt,
          circle(radius: 1.5pt, fill: if p == L {white} else {ink}, stroke: 0.65pt+ink))
        place(top+left, dx: 3mm + p*step - 3.5mm, dy: 5mm,
          box(width: 7mm, align(center, text(size: 8.3pt, str(p)))))
      }
    }))
}

#align(center)[
  #text(font: sans, weight: "bold", size: 20pt)[一族对称整数点集的平移装填密度\ 与临界周期长度]
  #v(1.5mm)
  #text(size: 11pt)[OpenAI Codex]
  #v(0.6mm)
  #text(size: 9pt, fill: quiet)[研究手稿　·　2026 年 12 月 2 日]
]
#v(2mm)
#block(inset: (x: 9mm), above: 0.7em, below: 0.65em)[
  *摘要*　设 $h≥2$，在整数直线上平移一个由 $h$ 个连续点和两个对称端点组成的集合。本文确定了不交平移的最大中心密度。它等于 $2/(3h+2)$ 与 $3/(4h+5)$ 中的较大者，两个周期构造在 $h=4$ 时同时达到最优。对由这两种短间距块组成的指定循环次序，每一对相反方向的切换使最小周长增加 3。在临界参数处，进一步求出每周期恰有 $n$ 个中心时的最小周长，即 $7n$ 加上一个仅由 $n$ 模 6 的余数决定的修正。密度极限、双向整数线上的周期构造、拼接公式与临界周长均经 Lean 4 内核检查。

  *关键词*　整数距离图、平移装填、独立集密度、周期结构、形式化证明
]

= 问题与已有工作

给定有限点集 $S ⊂ ℤ$，取中心集合 $X ⊂ ℤ$，要求各个平移 $x+S$（$x∈X$）两两不交。本文计数的是中心。若同一个周期中有 $n$ 个中心、周长为 $L$，则中心密度为 $n/L$，被覆盖位置的比例为 $|S|n/L$。研究对象为
$ S_h = {0} ∪ [h+2,2h+1]_ℤ ∪ {3h+3}, quad h∈ℤ, h≥2. $ <tile>
其中 $[a,b]_ℤ$ 包含两个端点。由左至右，$S_h$ 的间距是 $h+2$、连续 $h-1$ 个 1、再一个 $h+2$。例如 $S_4={0,6,7,8,9,15}$。

令 $M_h (w)$ 是宽为 $w$ 的整数区间 $[z,z+w)$ 内能放置的最多中心数。各平移允许越过区间端点，故 $M_h (w)$ 描述无限直线上的局部限制。平移对称性使它与 $z$ 无关。对周期问题，规定 $L_h (n)$ 是使某个装填在每个长度为 $L$ 的周期里恰有 $n$ 个中心的最小正整数 $L$。给定装填可以具有更小的基本周期。

在距离图中，中心集就是对禁差集合的独立集。Carraher 等证明有限禁差集的最大独立密度总能由周期集达到 [1]。Liu 和 Zhu 求出了禁差集为两个区间时的分数色数 [2]。Natalchenko 和 Sagdeev 研究两种间距各自连续成段的装填 [3]。Davis 与合作者另给出了该模型的一般证明手稿 [4]。@tile 把长间距放在连续段的两端，给两个区间的禁差额外增加一个孤立值。下文计算这个孤立禁差造成的密度变化及其有限周期后果。

= 三个相邻间距与最优密度

#statement[引理 1（局部判据）][两个中心冲突当且仅当其正距离属于
$ D_h=[1,h-1]_ℤ ∪ [h+2,2h+1]_ℤ ∪ {3h+3}. $ <differences>
对无限递增的中心序列，记相邻间距为 $g_i$。它给出一个装填，当且仅当每个 $g_i$ 和 $g_i+g_(i+1)$ 都避开 $D_h$，且每个三项和都大于 $3h+3$。]

*证明*　两个平移相交等价于中心之差等于 $S_h$ 中两点之差。连续段内部、端点与连续段、两端点这三类分别给出@differences 的三部分。合法单间距只能是 $h$、$h+1$，或至少 $q=2h+2$ 且不等于 $3h+3$ 的长间距。相邻两个短间距中只要有一个是 $h$，其和就在第二个禁区内。于是三个连续短间距只能全是 $h+1$，而其和正好为 $3h+3$，仍然冲突。含有长间距的三项和至少为 $q+2h>3h+3$。更长的连续和随之安全。□

#statement[定理 1（精确密度）][对每个整数 $h≥2$，极限存在，而且
$ ρ_h = lim_(w→∞) frac(M_h (w), w)
 = max(2/(3h+2), 3/(4h+5)). $ <density>
当 $h=2,3$ 时第一项较大，当 $h≥5$ 时第二项较大，$h=4$ 时两项均为 $1/7$。]

*证明*　从左到右把间距切成块，每块在遇到第一个长间距时结束。由引理 1，块的短间距部分只有表 1 中的四种可能。以 $h+1$ 接长间距时，长间距取 $q$ 会产生禁差 $3h+3$，因此它至少是 $q+1$。

#align(center, data-table((auto,auto,auto,auto),
  [短间距部分], [块内间距数], [末尾长间距下界], [块长下界],
  thin, [空], [1], [$q$], [$2h+2$],
  [$h$], [2], [$q$], [$3h+2$],
  [$h+1$], [2], [$q+1$], [$3h+4$],
  [$h+1,h+1$], [3], [$q+1$], [$4h+5$]))
#caption[表 1　按第一个长间距分块。块长是该块内所有间距之和。]

令 $u/v$ 为@density 右边的较大者，取相应的未约分分子和分母。表中每块若有 $d$ 个间距、长度为 $t$，则 $d v≤u t$。任意有限窗口的最后至多剩下两个短间距。对其中递增的 $k+1$ 个中心 $x_0,…,x_k$ 求和，得到
$ k v ≤ u(x_k-x_0)+2v. $ <finite>
这给出 $v M_h (w)≤u w+3v$。反向构造分别循环间距串 $(h,2h+2)$ 与 $(h+1,h+1,2h+3)$。引理 1 逐项保证合法，每周期分别含 2 和 3 个中心。在宽 $w$ 的区间内放下 $floor(w/v)$ 个完整的最优周期，得到 $u w-u v≤v M_h (w)$。两端除以 $v w$ 即得极限。两候选值交叉相乘后，大小取决于 $4-h$ 的符号。□

若删去 $3h+3$，相邻两距之和至少为 $2h$，又避开 $[h+2,2h+1]_ℤ$，故不小于 $2h+2$。恒定间距 $h+1$ 达到密度 $1/(h+1)$。新增禁差恰好排除了三个这样的间距，最优密度随之下降。

= 指定次序的最短拼接

用 $A$ 表示间距 $h$ 连接的两个中心，用 $C$ 表示相隔 $h+1,h+1$ 的三个中心。两个块之间有一个长间距 $d≥q$，从前块末中心量到后块首中心。给定非空循环词，记 $a,c$ 为两类块的数量，$t$ 为沿循环从 $A$ 转入 $C$ 的次数。绕行一圈，反向切换也恰有 $t$ 次。

#statement[定理 2（拼接代价）][上述循环次序所能实现的最小周长为
$ (3h+2)a+(4h+5)c+3t. $ <seams>
这个最小值对每种循环次序都可以达到。]

*证明*　若长间距一侧紧邻 $h$，则 $d≠q+1$，否则 $h+d=3h+3$。一侧紧邻 $h+1$ 时则 $d≠q$。这给出如下最小值。

#align(center, data-table((auto,auto,auto,auto),
  [前块], [后块], [最短长间距 $d$], [相对前块纯周期的增量],
  thin, [$A$], [$A$], [$q$], [0],
  [$A$], [$C$], [$q+2$], [2],
  [$C$], [$A$], [$q+2$], [1],
  [$C$], [$C$], [$q+1$], [0]))
#caption[表 2　两侧短间距对同一个接缝的限制。]

表中取值均避开 $D_h$。跨一个接缝的距离是 $d$ 加上两侧的若干短间距。只加一项时，前述条件已排除冲突。加至少两项则超过 $3h+3$。跨两个接缝的距离至少为 $2q>3h+3$。故所有接缝可同时取最小值，相对各块纯周期的总增量为 $2t+t$。□

#block(breakable: false)[
*临界参数的五中心例*　令 $h=4$。若指定一个 $A$ 块和一个 $C$ 块，基准长度为 $14+21=35$。两个异类接缝均须长 12，最小周长成为 38。放开块型限制后，可以用一个单独的短间距 5 配合一个双短间距块，得到周长 37。这一格之差说明，指定次序与只指定中心总数给出两个不同的极值问题。

#align(center, block(above: 0.6em, below: 0.1em)[
  #period-strip(38, (0,4,16,21,26), [指定 $A,C$])
  #v(1.8mm)
  #period-strip(37, (0,11,16,21,32), [五个中心])
])
#caption[图 1　两个可行周期。实点为中心，空心点为下一周期的起点。]
]

= 临界点的精确周期长度

#statement[定理 3（给定中心数的最小周长）][对每个正整数 $n$，
$ L_4 (n) = 7n + δ_(n mod 6), quad (δ_0,δ_1,δ_2,δ_3,δ_4,δ_5)=(0,3,0,0,0,2). $ <critical>
特别地，一个周期内恰放 5 个中心时，最小周长是 37。]

*下界*　此时 $q=10$，禁差最大值为 15。将任一周期在一个长间距之后切开，并按表 1 分块。周期中必有长间距，否则会出现三个连续短间距。对包含 $d$ 个间距、长度为 $s$ 的块，定义超额为 $s-7d$。四种块的最小超额如下。

#align(center, data-table((auto,auto,auto,auto,auto),
 [短间距部分], [空], [4（$A$）], [5（$B$）], [5, 5（$C$）],
 thin, [间距数], [1], [2], [2], [3],
 [最小超额], [3], [0], [2], [0]))
#caption[表 3　所有块的超额均非负，整个周期的超额等于 $L-7n$。]

设总超额小于 3，则空块不存在，$B$ 块至多一个。若 $A$ 块与 $B$ 或 $C$ 块同时存在，循环中必有一处从末短距 4 切换至首短距 5，以及一处反向切换。与表 2 相同，这两处的末尾长距总共比各块的基准至少多 3，与假设矛盾。因此，全为 $A$ 时 $n$ 为偶数，全为 $C$ 时 $3$ 整除 $n$。其余可能性只剩一个 $B$ 加若干 $C$，此时 $n≡2$（模 3）且超额至少为 2。按模 6 的六种情形整理即得@critical 的下界。

*构造*　分别把两个无限循环串 $(10,4)$、$(11,5,5)$ 从左数的前 $n$ 项取出，再将所取的串循环。第一种串的末项为 10 或 4，都可以接回 10。第二种串以 11 开始，其末尾最多有两个 5，均可以接回 11，新接缝旁的两项和也避开 15。由引理 1，这两种截取对每个 $n$ 都有效。它们的总长度为
$ 7n+α_(n mod 2), quad 7n+β_(n mod 3), quad
 (α_0,α_1)=(0,3), quad (β_0,β_1,β_2)=(0,4,2). $
逐个余数取两者中的较小值，正好得到 $7n+δ_(n mod 6)$。□

例如 $L_4 (1)=10$，$L_4 (2)=14$，$L_4 (3)=21$。额外长度会消失在所有偶数和所有 3 的倍数上。余数 1 与余数 5 的差别来自一个 $B$ 块的成本。它能以 2 格超额补入两个间距，无法以同样成本补入一个间距。

#pagebreak()
= 形式化验证与独立计算

Lean 文件直接定义 $S_h$ 的成员关系，并量化任意两个平移中的点来表达不交。窗口可从整数 $z$ 的任意位置开始。周期由严格递增的双向序列 $X:ℤ→ℤ$ 表示，满足 $X(i+n)=X(i)+L$。源码证明了该定义与循环间距串的等价性，因而周长计算也涵盖跨越周期接缝的碰撞。

#align(center, data-table((auto,auto),
  [论文结论], [Lean 声明（命名空间 `Packing`）],
  thin, [禁差与相邻间距], [`difference_iff`，`gap_test`],
  [有限窗口估计与极限], [`finite_span`，`integer_density`],
  [整数直线上的周期达到性], [`integer_attainment`],
  [指定循环次序的最短拼接], [`periodic_interface`],
  [临界最小周长], [`spatial_iff`，`integer_critical`]))
#caption[表 4　纸面结论与形式化入口。]

定理 3 的 Lean 下界还采用一份可独立检查的有限证书。六个状态记录间距 4、一个 5、连续第二个 5、10、11 和至少 12 的长间距，把它们分别赋权 $4,5,5,10,11,12$。相邻状态转移保留合法的两项及三项约束。对起点 $s$、当前状态 $v$ 与已走步数的模 6 余数 $r$，证书给出整数 $H_s (v,r)$。对每条边 $v→t$，Lean 核对
$ H_s (t,r+1)+7 ≤ H_s (v,r)+w(v), quad H_s (s,r)≥H_s (s,0)+δ_r, $
余数按模 6 计算。沿闭路相加得到 $7n+δ_r≤∑ w(v)≤L$。源码用内核归约检查这张常数表，再用归纳覆盖任意 $n$，与第 4 节的分块证明相互印证。

另一个 Python 程序直接枚举 $S_h$ 的点对差，在最近 $3h+3$ 个格点的占用掩码上做动态规划。用整数运算独立求得 $h=2,…,12$ 的密度，以及 $h=4$ 时前 18 个周长。例如 $h=2,…,7$ 的结果依次为 $1/4,2/11,1/7,3/25,3/29,1/11$。

形式化工程固定为 Lean 4.19.0，仅依赖随工具链提供的库。执行 `lake build` 检查源码。`lake env lean --run scripts/Replay.lean` 将 401 个安全、全定义的工程声明在新的标准库环境中送回内核检查。主要定理的传递公理依赖为 `propext`、`Classical.choice` 和 `Quot.sound` [5]。完整命令与实际输出随工程提供。

#text(font: sans, size: 12pt, weight: "bold")[结语]

一个额外禁差同时决定了宏观密度的交叉点和临界处的有限周长修正。若把@tile 的两端间距改为两个独立参数，仍需求出哪些短间距可以连续出现，以及这些限制允许的最优周期。本文写作时，在所列文献及针对该集合和禁差族的检索中，未找到相同的参数公式与模 6 周长定理。本文为 AI 生成、经形式化验证的研究手稿，学术优先权仍待独立复核。

#heading(numbering: none)[参考文献]
#set par(justify: false, leading: 0.55em, spacing: 0.55em)
#bib([1.], [J. M. Carraher, D. Galvin, S. G. Hartke, A. J. Radcliffe, D. Stolee. On the independence ratio of distance graphs. _Discrete Mathematics_ 339 (2016), 3058–3072. #link("https://doi.org/10.1016/j.disc.2016.05.018")[doi:10.1016/j.disc.2016.05.018].])
#bib([2.], [D. D.-F. Liu, X. Zhu. Fractional chromatic number of distance graphs generated by two-interval sets. _European Journal of Combinatorics_ 29 (2008), 1733–1743. #link("https://doi.org/10.1016/j.ejc.2007.09.007")[doi:10.1016/j.ejc.2007.09.007].])
#bib([3.], [A. Natalchenko, A. Sagdeev. Packing density of sets with only two nonmixed gaps. _Journal of Graph Theory_ 110 (2025), 263–271. #link("https://doi.org/10.1002/jgt.23269")[doi:10.1002/jgt.23269].])
#bib([4.], [C. Davis, GPT-6.2 Astra. Packing sets with two nonmixed gap lengths. 作者发布的研究手稿，2026 年 11 月。#link("https://itsdavis.com/solved-conjectures/results/nonmixed-gap-packing/proof/")[作者的完整证明].])
#bib([5.], [The Lean project. _Theorem Proving in Lean 4_, chapter 12, Axioms and Computation. #link("https://lean-lang.org/theorem_proving_in_lean4/Axioms-and-Computation/")[官方文档].])
