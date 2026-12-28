# 复合三元多数函数的精确德摩根公式规模与超谱间隙的乘法放大

> **说明**：本文档是本目录英文论文手稿 [paper.tex](paper.tex)（已编译为 [paper.pdf](paper.pdf)）的完整中文严谨证明版本，章节、定理、引理编号与英文 LaTeX 稿一一对应。全文所有公式规模与二元门深度上下界证明均为纯组合论证，不依赖计算机枚举；其中全部主公式规模定理、$\mathrm{MAJ}_3 \diamond \mathrm{IP}_4$ 的精确二元门深度定理及所需组合结构引理的 Lean 版本均已在独立 Lean 4 环境中完成内核核验，广义量子对抗谱界与 Karchmer–Wigderson 通信复杂度等价作为外部文献定理引用，未在 Lean 中形式化。

**摘要.** 记 $L(f)$ 为计算非常数布尔函数 $f$ 的德摩根公式（基底为 $\{\wedge_2, \vee_2, \neg\}$）的最小叶子数，记 $\mathrm{Adv}^{\pm}(f)$ 为 $f$ 的广义（含负权）量子对抗界。已知一般不等式 $L(f) \ge \mathrm{Adv}^{\pm}(f)^2$ 成立，而三元多数函数满足 $L(\mathrm{MAJ}_3) = 5 > 4 = \mathrm{Adv}^{\pm}(\mathrm{MAJ}_3)^2$，呈现出 $5/4$ 的超谱比值。由于 $\mathrm{Adv}^{\pm}$ 在不相交块复合 $f \diamond g$ 下严格可乘，一个自然的问题是：经典最优德摩根公式能否通过跨块复用消除该超谱开销，抑或该 $5/4$ 间隙在复合下得以保持乃至乘法放大？

本文确定了复合函数 $\mathrm{MAJ}_3 \diamond \mathrm{XOR}_2$、$\mathrm{MAJ}_3 \diamond \mathrm{IP}_4$ 与 $\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3$ 及其右复合任意只读一次函数 $h_m$ 所得无穷族的精确德摩根公式规模：
$$
L\bigl((\mathrm{MAJ}_3 \diamond \mathrm{XOR}_2) \diamond h_m\bigr) = 20m, \qquad
L\bigl((\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3) \diamond h_m\bigr) = 25m,
$$
并由此得到 $L(\mathrm{MAJ}_3 \diamond \mathrm{IP}_4) = 40$ 及其精确二元门深度与确定性 Karchmer–Wigderson 通信深度 $d(\mathrm{MAJ}_3 \diamond \mathrm{IP}_4) = D^{\mathrm{KW}}(\mathrm{MAJ}_3 \diamond \mathrm{IP}_4) = 6$。由于 $\mathrm{Adv}^{\pm}(\mathrm{MAJ}_3 \diamond \mathrm{XOR}_2)^2 = \mathrm{Adv}^{\pm}(\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3)^2 = 16$，这表明 $5/4$ 超谱比值在 $\mathrm{MAJ}_3 \diamond \mathrm{XOR}_2 \diamond h_m$ 上精确保持，而在 $(\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3) \diamond h_m$ 上乘法放大为 $(5/4)^2 = 25/16$。全部组合证明已在独立 Lean 4 环境中完成机器核验（零外部依赖、零 `sorry`，仅依赖标准内核公理）。

## 1. 引言与主要结果

研究德摩根公式规模 $L(f)$ 在函数复合下的精确行为是布尔函数复杂度理论中的基本问题。对任意非常数布尔函数 $f : \{0,1\}^n \to \{0,1\}$，Høyer、Lee 与 Špalek [1] 提出的广义（含负权）量子对抗界 $\mathrm{Adv}^{\pm}(f)$（推广了 Laplante–Lee–Szegedy [4] 的非负对抗框架与 Khrapchenko [3] 的经典下界方法）给出谱下界
$$
L(f) \ge \mathrm{Adv}^{\pm}(f)^2. \tag{1.1}
$$
进一步，由 Reichardt [5, 6] 关于张成程序（span program）的刻画，$\mathrm{Adv}^{\pm}$ 在不相交块复合下严格满足乘法性：
$$
\mathrm{Adv}^{\pm}(f \diamond g) = \mathrm{Adv}^{\pm}(f)\,\mathrm{Adv}^{\pm}(g), \tag{1.2}
$$
其中 $(f \diamond g)(X^{(1)},\dots,X^{(n)}) := f\bigl(g(X^{(1)}),\dots,g(X^{(n)})\bigr)$ 作用在 $n$ 个两两不相交的输入变量块上。

对于二元与、二元或、二元异或以及所有实质依赖全部 $m$ 个变量的只读一次（read-once）德摩根函数 $h_m$，谱界 (1.1) 均是紧的：$L(h_m) = \mathrm{Adv}^{\pm}(h_m)^2 = m$ 且 $L(\mathrm{XOR}_2) = \mathrm{Adv}^{\pm}(\mathrm{XOR}_2)^2 = 4$。已知最小的严格分离出现在三元多数函数 $\mathrm{MAJ}_3(x_1, x_2, x_3)$ 处：Reichardt 与 Špalek [7, 表 1] 计算得 $\mathrm{Adv}^{\pm}(\mathrm{MAJ}_3) = 2$（同表亦给出 $\mathrm{Adv}^{\pm}(\mathrm{XOR}_2) = 2$），而 $L(\mathrm{MAJ}_3) = 5$，其超谱比值为
$$
\frac{L(\mathrm{MAJ}_3)}{\mathrm{Adv}^{\pm}(\mathrm{MAJ}_3)^2} = \frac{5}{4}.
$$
直接将最优公式逐层代入仅给出次可乘上界 $L(f \diamond g) \le L(f)L(g)$，而平方对抗界严格按 $\mathrm{Adv}^{\pm}(f \diamond g)^2 = \mathrm{Adv}^{\pm}(f)^2 \mathrm{Adv}^{\pm}(g)^2$ 乘法增长。事实上，一般布尔函数的精确公式规模并不总是严格可乘：例如对奇偶校验函数已有 $L(\mathrm{PARITY}_3) = 10$，而 Yablonskii [10] 的递归构造给出 $L(\mathrm{PARITY}_3 \diamond \mathrm{PARITY}_3) = L(\mathrm{PARITY}_9) \le 88 < 100 = L(\mathrm{PARITY}_3)^2$。针对平衡迭代三元多数函数 $\mathrm{MAJ}_3^{\diamond k}$（在 [9] 中记为 $\mathrm{BRecMAJ}_3^k$），Laplante–Lee–Szegedy [4] 给出对抗界下界 $L(\mathrm{MAJ}_3^{\diamond k}) \ge 4^k$（对照朴素上界 $5^k$）；受 Reichardt 与 Špalek 的 $O(2^k)$ 次查询量子算法 [7] 启发，Ueno [9] 用团约束与秩约束强化 Karchmer–Kushilevitz–Nisan 线性规划界，证明了单分支不平衡递归多数函数的精确规模 $4h + 1$，并对平衡迭代情形证出**单调**公式下界 $L_m(\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3) \ge 20$ 与 $L_m(\mathrm{MAJ}_3^{\diamond k}) \ge 4^k + \frac{13}{36}(8/3)^k$，但明确将非单调德摩根情形留作公开问题。本文完全确定了 $\mathrm{MAJ}_3 \diamond \mathrm{XOR}_2$、$\mathrm{MAJ}_3 \diamond \mathrm{IP}_4$（其中 $\mathrm{IP}_4(x_1,x_2,x_3,x_4) := (x_1 \wedge x_2) \oplus (x_3 \wedge x_4) = \mathrm{XOR}_2 \diamond \mathrm{AND}_2$）以及二层迭代多数函数 $\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3$ 及其只读一次无穷族的精确非单调德摩根公式规模（同时将单调区间 $20 \le L_m(\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3) \le 25$ 精确闭合为 $25$）。

### 1.1 主要定理

#### 定理 1.1（$\mathrm{MAJ}_3 \diamond \mathrm{XOR}_2$ 的精确规模与 $5/4$ 超谱保持）
令 $M_\oplus := \mathrm{MAJ}_3 \diamond \mathrm{XOR}_2$（6 个变量）。则
$$
L(M_\oplus) = 20 = L(\mathrm{MAJ}_3)\,L(\mathrm{XOR}_2) > 16 = \mathrm{Adv}^{\pm}(M_\oplus)^2.
$$
一般地，对任意整数 $m \ge 1$ 及任意实质依赖全部 $m$ 个变量的只读一次德摩根函数 $h_m : \{0,1\}^m \to \{0,1\}$，令 $G_m := \mathrm{XOR}_2 \diamond h_m$、$H_{6m} := \mathrm{MAJ}_3 \diamond G_m = M_\oplus \diamond h_m$，则有 $L(G_m) = 4m$ 以及
$$
L(H_{6m}) = 20m = L(\mathrm{MAJ}_3)\,L(G_m), \qquad
\mathrm{Adv}^{\pm}(H_{6m})^2 = 16m, \qquad
\frac{L(H_{6m})}{\mathrm{Adv}^{\pm}(H_{6m})^2} = \frac{5}{4}.
$$

在定理 1.1 中取 $m = 2$ 与 $h_2 = \mathrm{AND}_2$，即 $G_2 = \mathrm{IP}_4$，立得 $\mathrm{MAJ}_3 \diamond \mathrm{IP}_4$ 的精确规模与深度。

#### 推论 1.2（$\mathrm{MAJ}_3 \diamond \mathrm{IP}_4$ 的精确规模与深度）
对于 12 变量函数 $H_{12} := \mathrm{MAJ}_3 \diamond \mathrm{IP}_4$，其精确德摩根公式规模为 $L(H_{12}) = 40 > 32 = \mathrm{Adv}^{\pm}(H_{12})^2$，且其精确二元门深度与确定性 Karchmer–Wigderson 通信深度满足
$$
d(H_{12}) = D^{\mathrm{KW}}(H_{12}) = 6.
$$

#### 定理 1.3（$\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3$ 的精确规模与 $25/16$ 超谱放大）
令 $R := \mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3$（9 个变量）。则
$$
L(R) = 25 = L(\mathrm{MAJ}_3)^2 > 16 = \mathrm{Adv}^{\pm}(R)^2.
$$
一般地，对任意整数 $m \ge 1$ 及任意实质依赖全部 $m$ 个变量的只读一次德摩根函数 $h_m : \{0,1\}^m \to \{0,1\}$，令 $\widetilde{H}_{9m} := R \diamond h_m$，则
$$
L(\widetilde{H}_{9m}) = 25m = L(\mathrm{MAJ}_3)^2 L(h_m), \qquad
\mathrm{Adv}^{\pm}(\widetilde{H}_{9m})^2 = 16m, \qquad
\frac{L(\widetilde{H}_{9m})}{\mathrm{Adv}^{\pm}(\widetilde{H}_{9m})^2} = \left(\frac{5}{4}\right)^2 = \frac{25}{16}.
$$

下表汇总本文确立的全部精确公式规模及相应的 $(\mathrm{Adv}^{\pm})^2$ 外部复杂度基准：

| 布尔函数 $f$ | 变量数 | $L(f)$ | $\mathrm{Adv}^{\pm}(f)^2$ | $L(f)/\mathrm{Adv}^{\pm}(f)^2$ |
| :--- | :---: | :---: | :---: | :---: |
| $\mathrm{MAJ}_3$ | $3$ | $5$ | $4$ | $5/4$ |
| $M_5 = \mathrm{MAJ}_3(a, u \oplus v, y \oplus z)$ | $5$ | $14$ | — | — |
| $M_\oplus = \mathrm{MAJ}_3 \diamond \mathrm{XOR}_2$ | $6$ | $20$ | $16$ | $5/4$ |
| $H_{6m} = \mathrm{MAJ}_3 \diamond \mathrm{XOR}_2 \diamond h_m$ | $6m$ | $20m$ | $16m$ | $5/4$ |
| $H_{12} = \mathrm{MAJ}_3 \diamond \mathrm{IP}_4$（深度 $6$） | $12$ | $40$ | $32$ | $5/4$ |
| $K_7 = \mathrm{MAJ}_3(a, \mathrm{MAJ}_3(Y), \mathrm{MAJ}_3(Z))$ | $7$ | $17$ | — | — |
| $F_8 = \mathrm{MAJ}_3(x_2 \wedge x_3, \mathrm{MAJ}_3(Y), \mathrm{MAJ}_3(Z))$ | $8$ | $19$ | — | — |
| $R = \mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3$ | $9$ | $25$ | $16$ | $25/16$ |
| $\widetilde{H}_{9m} = \mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3 \diamond h_m$ | $9m$ | $25m$ | $16m$ | $25/16$ |

需要强调的是，表中 $(\mathrm{Adv}^{\pm})^2$ 数值仅作为引自文献 [1, 5, 6, 7] 的外部复杂度基准，从未参与本文任何公式规模上下界的证明。

## 2. 预备知识与纯语法限制的起源映射演算

### 2.1 标准德摩根公式、规模、深度与对称不变性

设 $V$ 为有限非空布尔变量集（通常取 $V = \{x_1,\dots,x_n\}$，$n \ge 1$）。

#### 定义 2.1（标准德摩根公式）
$V$ 上的**标准（无常数）德摩根公式**类 $\mathcal{F}(V)$ 归纳定义如下：
1. 对任意变量 $v \in V$ 与极性 $\sigma \in \{0,1\}$，文字 $\ell = (v,\sigma)$ 属于 $\mathcal{F}(V)$，其中 $\sigma = 1$ 代表正文字 $v$，$\sigma = 0$ 代表负文字 $\neg v$；
2. 若 $L, R \in \mathcal{F}(V)$ 且 $\star \in \{\wedge, \vee\}$，则 $(L \star R) \in \mathcal{F}(V)$。

对赋值 $\alpha : V \to \{0,1\}$，公式 $T \in \mathcal{F}(V)$ 的求值 $[T](\alpha) \in \{0,1\}$ 归纳定义为 $[(v,1)](\alpha) = \alpha(v)$、$[(v,0)](\alpha) = 1 - \alpha(v)$ 与 $[L \star R](\alpha) = [L](\alpha) \star [R](\alpha)$。公式 $T$ 的**规模** $|T|$ 定义为叶子总数：$| (v,\sigma) | = 1$，$|L \star R| = |L| + |R|$。公式 $T$ 的**二元门深度** $d(T)$ 定义为根到叶路径上的最大内部门数：$d(v,\sigma) = 0$，$d(L \star R) = 1 + \max\{d(L), d(R)\}$。对公式结构作归纳易知，任意 $T \in \mathcal{F}(V)$ 满足 $|T| \ge 1$ 与 $|T| \le 2^{d(T)}$。

在基底 $\{\wedge_2, \vee_2, \neg\}$ 上，若规定一元非门不计入深度，则借助德摩根定律逐层将 $\neg$ 下推至输入文字并消去双重否定，严格保持每个变量的叶子出现次数与每条根到叶路径上的二元门数不变。因此在规模与深度两项度量上，限制在无常数标准公式类 $\mathcal{F}(V)$ 中讨论不失一般性。

对 $v \in V$，记 $c_T(v)$ 为 $T$ 中标有 $v$ 或 $\neg v$ 的叶子总数，显然 $\sum_{v \in V} c_T(v) = |T|$。称布尔函数 $f : \{0,1\}^V \to \{0,1\}$ **实质依赖**变量 $v$，如果存在仅在 $v$ 处取值不同的两个赋值使 $f$ 取不同值；若 $[T] = f$ 且 $f$ 实质依赖 $v$，必有 $c_T(v) \ge 1$。进一步，若存在赋值 $\alpha, \beta$ 满足 $\alpha(v) = \beta(v) = 0$ 且
$$
f(\alpha) = 0 < 1 = f(\alpha[v \mapsto 1]) \quad \text{且} \quad f(\beta) = 1 > 0 = f(\beta[v \mapsto 1]),
$$
则因内部门全为单调门，$T$ 中必同时至少包含一片正文字 $v$ 与一片负文字 $\neg v$，从而 $c_T(v) \ge 2$。

#### 定义 2.2（公式复杂度度量）
对任意布尔函数 $f : \{0,1\}^V \to \{0,1\}$（$|V| \ge 1$）：
1. **最小德摩根公式规模**定义为 $L(f) := \min \{ |T| : T \in \mathcal{F}(V),\ [T] = f \}$。由于 $|V| \ge 1$，单文字非常数，而 $x_1 \wedge \neg x_1 \equiv 0$、$x_1 \vee \neg x_1 \equiv 1$ 存在，故常函数满足 $L(0) = L(1) = 2$。
2. **辅助规模** $L^*(f)$ 定义为：当 $f$ 非常数时 $L^*(f) := L(f)$，当 $f$ 为常函数时 $L^*(f) := 0$。对任意 $u, v : \{0,1\}^V \to \{0,1\}$ 及 $\star \in \{\wedge, \vee\}$，易验证次可加性：
$$
L^*(u \star v) \le L^*(u) + L^*(v).
$$
事实上，若 $u, v$ 均非常数则直接用门 $\star$ 拼接二者的最优公式；若任一项为常数，则 $u \star v$ 要么为常数（此时 $L^* = 0$），要么等于另一项。
3. 对非常数函数 $f$，**最小二元门深度**定义为 $d(f) := \min \{ d(T) : T \in \mathcal{F}(V),\ [T] = f \}$。由 $|T| \le 2^{d(T)}$ 得 $d(f) \ge \lceil \log_2 L(f) \rceil$。由 Karchmer–Wigderson 定理 [2]，$d(f) = D^{\mathrm{KW}}(f)$，即 $f$ 的 Karchmer–Wigderson 搜索博弈的确定性通信深度。

以下两类语法对称变换严格保持规模、深度与变量出现次数不变：
1. **NPN 对称**：重排变量、对指定变量全局翻转文字极性（$v \leftrightarrow \neg v$），或对整棵公式树取逻辑非（所有内部门 $\wedge \leftrightarrow \vee$ 互换且全部叶子文字取反，得 $\neg T$ 计算 $\neg [T]$），均严格保持 $|T|$、$d(T)$ 及相应变量的出现次数不变。
2. **布尔对偶**：定义 $f^d(\alpha) := 1 - f(\bar{\alpha})$，其中 $\bar{\alpha}(v) = 1 - \alpha(v)$。将 $T$ 中每个内部门 $\wedge \leftrightarrow \vee$ 互换而保持所有叶子文字不变，所得公式 $T^d$ 恰计算 $[T]^d$，且 $|T^d| = |T|$、$d(T^d) = d(T)$、$c_{T^d}(v) = c_T(v)$。注意 $\mathrm{MAJ}_3^d = \mathrm{MAJ}_3$、$\mathrm{AND}_2^d = \mathrm{OR}_2$。

对于**不相交块复合**，给定 $f : \{0,1\}^n \to \{0,1\}$ 与 $g : \{0,1\}^m \to \{0,1\}$，定义 $(f \diamond g)(X^{(1)},\dots,X^{(n)}) := f(g(X^{(1)}),\dots,g(X^{(n)}))$（$nm$ 个互异变量）。将 $f$ 最优公式中的正文字替换为 $g$ 的最优公式、负文字替换为 $\neg g$ 的最优公式，得规模次可乘上界 $L(f \diamond g) \le L(f)L(g)$ 及深度次可加上界 $d(f \diamond g) \le d(f) + d(g)$。

对部分赋值 $\rho : V \rightharpoonup \{0,1\}$，记 $\mathrm{dom}(\rho) \subseteq V$ 为其定义域，$f|_\rho$ 为将已赋值变量固定后在剩余变量 $V \setminus \mathrm{dom}(\rho)$ 上的受限布尔函数。

#### 引理 2.3（不相交投影可加下界）
设 $T \in \mathcal{F}(V)$ 计算函数 $F$。
1. 对任意变量子集 $U \subseteq V$ 及定义域恰为补集 $\mathrm{dom}(\rho) = V \setminus U$ 的部分赋值 $\rho$，若 $F|_\rho$ 非常数，则
$$
\sum_{x \in U} c_T(x) \ge L(F|_\rho).
$$
2. 特别地，若 $U_1, \dots, U_k \subseteq V$ 两两不相交，且各部分赋值 $\rho_i$ 满足 $\mathrm{dom}(\rho_i) = V \setminus U_i$ 且 $F|_{\rho_i}$ 非常数，则
$$
|T| \ge \sum_{i=1}^k \sum_{x \in U_i} c_T(x) \ge \sum_{i=1}^k L(F|_{\rho_i}).
$$

**证明.** 对 (1)，因 $\mathrm{dom}(\rho) = V \setminus U$，对 $T$ 施加下文第 2.2 节定义的纯语法常数传播 $\mathrm{restr}(T, \rho)$ 会对 $U$ 之外的全部变量赋值，消去所有不在 $U$ 中的叶子，且不增加 $U$ 中任意变量的出现次数（引理 2.6(2)）。因 $F|_\rho$ 非常数，所得残余公式仅含 $U$ 中变量并计算 $F|_\rho$，从而 $L(F|_\rho) \le |\mathrm{restr}(T, \rho)| \le \sum_{x \in U} c_T(x)$。(2) 对两两不相交的 $U_1, \dots, U_k$ 将 (1) 求和立得。 $\square$

### 2.2 树位置几何与起源映射演算

为使关于存活叶子、兄弟子树与门坍缩的全部推演达到完全形式化的精度，我们用根到节点的二元路径 $p \in \{0,1\}^*$（$0$ 表示左支、$1$ 表示右支）索引公式树 $T \in \mathcal{F}(V)$ 的每一个节点。

#### 定义 2.4（位置、子树、兄弟与吸收赋值）
设 $T \in \mathcal{F}(V)$。
1. **位置集** $\mathrm{Pos}(T) \subset \{0,1\}^*$ 与以 $p \in \mathrm{Pos}(T)$ 为根的**子树** $T|_p$ 归纳定义为：空串 $\varepsilon \in \mathrm{Pos}(T)$ 且 $T|_\varepsilon = T$；若 $T|_p = (L \star R)$，则 $p0, p1 \in \mathrm{Pos}(T)$ 且 $T|_{p0} = L$、$T|_{p1} = R$。
2. 若 $p$ 是 $q$ 的前缀（即 $p$ 是 $q$ 的祖先），记 $p \preceq q$；若 $p \preceq q$ 且 $p \neq q$，记 $p \prec q$；若 $p \not\preceq q$ 且 $q \not\preceq p$，称 $p, q$ **不可比**，记 $p \perp q$。两棵子树 $T|_p$ 与 $T|_q$ 顶点不相交（等价于叶集不相交）当且仅当 $p \perp q$。若 $p$ 与 $q$ 存在公共后代 $r$（$p \preceq r$ 且 $q \preceq r$），则 $p$ 与 $q$ 必可比（$p \preceq q$ 或 $q \preceq p$）。
3. $T$ 的**叶集**为 $\mathcal{L}(T) := \{ p \in \mathrm{Pos}(T) : T|_p \text{ 为文字} \}$，故 $|\mathcal{L}(T)| = |T|$。对 $u \in \mathrm{Pos}(T)$，记 $\mathcal{L}(T|_u) := \{ p \in \mathcal{L}(T) : u \preceq p \}$（视作 $\mathcal{L}(T)$ 的子集），则 $|\mathcal{L}(T|_u)| = |T|_u|$。对变量 $v \in V$ 与变量子集 $W \subseteq V$，定义
$$
\mathcal{L}_T(v) := \{ p \in \mathcal{L}(T) : T|_p = (v, \sigma) \text{ 对某个 } \sigma \in \{0,1\} \}, \qquad
\mathcal{L}_T(W) := \bigcup_{v \in W} \mathcal{L}_T(v).
$$
4. 任意非根节点 $p \in \mathrm{Pos}(T) \setminus \{\varepsilon\}$ 唯一分解为 $p = \pi d$（$\pi \in \mathrm{Pos}(T)$，$d \in \{0,1\}$）。称 $\mathrm{op}_T(p) \in \{\wedge, \vee\}$（即 $T|_\pi$ 的根门算子）为 $p$ 的**父门算子**，$\mathrm{sib}(p) := \pi\bar{d}$（$\bar{d} = 1 - d$）为 $p$ 的**兄弟位置**，$S_T(p) := T|_{\mathrm{sib}(p)}$ 为 $p$ 的**兄弟子树**。显然 $\mathrm{sib}$ 是 $\mathrm{Pos}(T) \setminus \{\varepsilon\}$ 上的对合映射且 $p \perp \mathrm{sib}(p)$。若两片不同叶子 $p, q \in \mathcal{L}(T)$ 满足 $q = \mathrm{sib}(p)$，称无序对 $\{p, q\}$ 为一个**双叶樱桃门**（简称**樱桃门**，即两片叶子共父门）。
5. 对二元门 $\star \in \{\wedge, \vee\}$，定义其**吸收常数** $g(\wedge) := 0$、$g(\vee) := 1$ 与**中性常数** $\bar{g}(\star) := 1 - g(\star)$。对任意非根叶子 $p \in \mathcal{L}(T)$，设 $T|_p = (v, \sigma)$ 且父门为 $\star = \mathrm{op}_T(p)$，则存在唯一比特
$$
\varepsilon_T(p) := \begin{cases} g(\star), & \sigma = 1, \\ 1 - g(\star), & \sigma = 0, \end{cases}
$$
使得令 $v := \varepsilon_T(p)$ 时 $T|_p$ 求值为 $g(\star)$ 并将父门 $T|_\pi$ 短路为常数 $g(\star)$。称 $\varepsilon_T(p)$ 为 $p$ 的**吸收赋值**，$\overline{\varepsilon_T(p)} := 1 - \varepsilon_T(p)$ 为 $p$ 的**中性赋值**。在布尔对偶 $T \mapsto T^d$ 下，每片叶子的位置与文字极性均不变，而父门算子翻转，因此 $\varepsilon_{T^d}(p) = 1 - \varepsilon_T(p)$。

下面严格定义**纯语法常数传播**（不做任何诸如 $x \vee \neg x \to 1$ 的语义化简）及其伴随的**起源映射**。

#### 定义 2.5（纯语法限制与起源映射）
设 $\rho : V \rightharpoonup \{0,1\}$ 为部分赋值。对 $T \in \mathcal{F}(V)$，递归定义 $\mathrm{restr}(T, \rho) \in \{0,1\} \cup \mathcal{F}(V)$ 如下：
1. 若 $T = (v, \sigma)$：当 $\rho(v) = b \in \{0,1\}$ 有定义时，令 $\mathrm{restr}(T, \rho) := [(v,\sigma)](v \mapsto b) \in \{0,1\}$；否则令 $\mathrm{restr}(T, \rho) := (v, \sigma) \in \mathcal{F}(V)$。
2. 若 $T = (L \star R)$（$\star \in \{\wedge, \vee\}$）：记 $\tilde{L} = \mathrm{restr}(L, \rho)$、$\tilde{R} = \mathrm{restr}(R, \rho)$。
   - 若 $\tilde{L} = g(\star)$ 或 $\tilde{R} = g(\star)$，则 $\mathrm{restr}(T, \rho) := g(\star)$；
   - 否则若 $\tilde{L} = \bar{g}(\star)$，则 $\mathrm{restr}(T, \rho) := \tilde{R}$；
   - 否则若 $\tilde{R} = \bar{g}(\star)$，则 $\mathrm{restr}(T, \rho) := \tilde{L}$；
   - 否则 $\tilde{L}, \tilde{R} \in \mathcal{F}(V)$ 均为公式，令 $\mathrm{restr}(T, \rho) := (\tilde{L} \star \tilde{R})$。

显然 $[\mathrm{restr}(T, \rho)] = [T]|_\rho$。当 $\mathrm{restr}(T, \rho) = T' \in \mathcal{F}(V)$ 为非常数公式时，同步递归定义**起源映射** $\phi_\rho : \mathrm{Pos}(T') \to \mathrm{Pos}(T)$：
1. 若 $T = (v,\sigma)$ 且 $\rho(v)$ 无定义，则 $T' = T$，令 $\phi_\rho(\varepsilon) := \varepsilon$；
2. 若 $T = (L \star R)$ 且 $\mathrm{restr}(L, \rho) = \bar{g}(\star)$、$\mathrm{restr}(R, \rho) = T'$，令 $\phi_\rho(q) := 1\,\phi_{\rho, R}(q)$（$\forall q \in \mathrm{Pos}(T')$）；
3. 对称地，若 $\mathrm{restr}(R, \rho) = \bar{g}(\star)$、$\mathrm{restr}(L, \rho) = T'$，令 $\phi_\rho(q) := 0\,\phi_{\rho, L}(q)$；
4. 若 $\mathrm{restr}(L, \rho) = L'$、$\mathrm{restr}(R, \rho) = R'$ 均为公式，从而 $T' = (L' \star R')$，则令 $\phi_\rho(\varepsilon) := \varepsilon$、$\phi_\rho(0q) := 0\,\phi_{\rho, L}(q)$、$\phi_\rho(1q) := 1\,\phi_{\rho, R}(q)$。

称 $\mathrm{Surv}_\rho(T) := \phi_\rho(\mathcal{L}(T')) \subseteq \mathcal{L}(T)$ 为 $\rho$ 下的**存活叶集**。当 $|T| \ge 2$ 时，称一片存活叶子 $p = \pi d \in \mathrm{Surv}_\rho(T)$ 在 $\rho$ 下**被暴露（exposed）**，如果其原兄弟子树 $S_T(p) = T|_{\pi\bar{d}}$ 坍缩为常数（即 $\mathrm{restr}(S_T(p), \rho) \in \{0,1\}$）；否则称 $p$ 在 $\rho$ 下**未暴露**。记 $\mathrm{Exp}_\rho(T)$ 为全部被暴露存活叶子的集合。单变量赋值简记为 $\rho = [v \mapsto \varepsilon]$。

#### 引理 2.6（起源映射演算）
设 $T \in \mathcal{F}(V)$ 且 $\mathrm{restr}(T, \rho) = T' \in \mathcal{F}(V)$。则起源映射 $\phi_\rho : \mathrm{Pos}(T') \to \mathrm{Pos}(T)$ 满足以下五条性质：
1. **保序嵌入与子树对应**：$\phi_\rho$ 是单射，且保持并反射前缀序（$q_1 \preceq q_2 \iff \phi_\rho(q_1) \preceq \phi_\rho(q_2)$），从而保持并反射不可比性（$q_1 \perp q_2 \iff \phi_\rho(q_1) \perp \phi_\rho(q_2)$）。对任意 $q \in \mathrm{Pos}(T')$，有 $\mathrm{restr}(T|_{\phi_\rho(q)}, \rho) = T'|_q$。
2. **存活叶子的文字不变性**：对任意 $q \in \mathcal{L}(T')$，位置 $p := \phi_\rho(q)$ 属于 $\mathcal{L}(T)$，与 $T'|_q$ 具有完全相同的变量和文字极性，且该变量未被 $\rho$ 赋值。特别地，$|\mathrm{Surv}_\rho(T)| = |T'|$，且对任意 $x \in V$ 有 $c_{T'}(x) \le c_T(x)$。
3. **坍缩子树排除与紧限制刻画**：若位置 $w \in \mathrm{Pos}(T)$ 满足 $\mathrm{restr}(T|_w, \rho) \in \{0,1\}$，则 $\mathcal{L}(T|_w) \cap \mathrm{Surv}_\rho(T) = \varnothing$。因此对任意子集 $D \subseteq \mathcal{L}(T) \setminus \mathrm{Surv}_\rho(T)$，恒有
$$
|T'| + |D| \le |T|,
$$
且等号成立当且仅当 $\mathrm{Surv}_\rho(T) = \mathcal{L}(T) \setminus D$（此时称该限制关于 $D$ **紧**）。
4. **未暴露叶子的结构保持**：设 $|T| \ge 2$，且 $p = \phi_\rho(q) = \pi d \in \mathrm{Surv}_\rho(T)$ 未暴露，即 $\mathrm{restr}(S_T(p), \rho) = S' \in \mathcal{F}(V)$。则 $q$ 非根，满足 $q = \pi' d$（其中 $\phi_\rho(\pi') = \pi$）、$S_{T'}(q) = S'$，并且
$$
\phi_\rho\bigl(\mathcal{L}(S_{T'}(q))\bigr) \subseteq \mathcal{L}(S_T(p)), \qquad
\mathrm{op}_{T'}(q) = \mathrm{op}_T(p), \qquad
\varepsilon_{T'}(q) = \varepsilon_T(p).
$$
5. **樱桃门的保持与新生**：若原树中的樱桃门 $\{p_1, p_2\}$（$p_1 = \pi d, p_2 = \pi\bar{d}$）两片叶子同时存活（$p_i = \phi_\rho(q_i)$），则 $\{q_1, q_2\}$ 仍是 $T'$ 中的樱桃门，父门算子与两片叶子的吸收赋值均保持不变（$\varepsilon_{T'}(q_i) = \varepsilon_T(p_i)$，$i = 1, 2$）。反之，若 $|T| \ge 2$ 且 $T'$ 中的樱桃门 $\{q_1, q_2\}$ 之起源 $p_i = \phi_\rho(q_i)$ 在 $T$ 中并非亲兄弟（$\mathrm{sib}(p_1) \neq p_2$），则 $p_1, p_2$ 中至少有一片在 $\rho$ 下被暴露。

**证明.** 性质 (1) 与 (2) 由 $\mathrm{restr}$ 与 $\phi_\rho$ 的递归定义对 $T$ 作结构归纳立得：在两子支均存活的内部节点，左支像以 $0$ 开头、右支像以 $1$ 开头，保持单射性与前缀等价性；在一支坍缩为中性常数的节点，给另一支的像统一左拼常比特亦保持单射性、前缀等价性与子树限制对应。对 (2)，叶子 $T'|_q = (v,\sigma)$ 的起源 $T|_{\phi_\rho(q)}$ 不可能是内部节点，因为存活内部节点的限制仍为内部节点，而被绕过的内部节点不在 $\phi_\rho$ 的像中。

对 (3)，由结构归纳易见，像 $\phi_\rho(q)$ 的每一个祖先 $u \preceq \phi_\rho(q)$ 均满足 $\mathrm{restr}(T|_u, \rho) \in \mathcal{F}(V)$（一旦子树坍缩为常数，限制过程绝不会递归进入该子树产生存活位置）。故若 $\mathrm{restr}(T|_w, \rho) \in \{0,1\}$，则 $\mathcal{L}(T|_w)$ 中不可能有任何叶子落入 $\mathrm{Surv}_\rho(T)$。因为 $\mathrm{Surv}_\rho(T)$ 与 $D$ 是 $\mathcal{L}(T)$ 中不相交的子集，故 $|\mathrm{Surv}_\rho(T)| + |D| \le |\mathcal{L}(T)| = |T|$，等号当且仅当 $\mathrm{Surv}_\rho(T) \cup D = \mathcal{L}(T)$。

对 (4)，因 $p = \pi d \in \mathrm{Surv}_\rho(T)$，文字 $T|_p$ 未被赋值故 $\mathrm{restr}(T|_p, \rho) = T|_p$；又由假设 $\mathrm{restr}(S_T(p), \rho) = S' \in \mathcal{F}(V)$，故父节点 $\pi$ 的两棵子树均未坍缩，$\pi$ 为存活内部节点。于是存在 $\pi' \in \mathrm{Pos}(T')$ 使 $\phi_\rho(\pi') = \pi$，且 $T'|_{\pi'}$ 的根门仍为 $\mathrm{op}_T(p)$、$d$ 侧孩子为 $T|_p$、$\bar{d}$ 侧孩子为 $S'$。按 $\phi_\rho$ 在存活内部节点处的递归定义，有 $\phi_\rho(\pi' d) = \pi d = p = \phi_\rho(q)$ 与 $\phi_\rho(\pi'\bar{d}) = \pi\bar{d}\,\phi_{\rho, S_T(p)}(\varepsilon)$，由单射性得 $q = \pi' d$，从而 $S_{T'}(q) = T'|_{\pi'\bar{d}} = S'$、$\mathrm{op}_{T'}(q) = \mathrm{op}_T(p)$，结合文字极性不变即得 $\varepsilon_{T'}(q) = \varepsilon_T(p)$。此外，因 $S_T(p)$ 顶部可能存在在 $\rho$ 下化为中性常数而被跳过的门，$\phi_{\rho, S_T(p)}(\varepsilon)$ 未必为空串，故一般只有前缀关系 $\pi\bar{d} \preceq \phi_\rho(\pi'\bar{d})$（未必相等）。对任意 $q' \in \mathcal{L}(S_{T'}(q))$，由 $\pi'\bar{d} \preceq q'$、性质 (1) 的保序性以及前缀传递性得
$$
\pi\bar{d} \preceq \phi_\rho(\pi'\bar{d}) \preceq \phi_\rho(q'),
$$
故 $\phi_\rho(q') \in \mathcal{L}(S_T(p))$。

对 (5) 的前半段，因 $p_2 = \pi\bar{d} \in \mathrm{Surv}_\rho(T)$，单叶兄弟 $S_T(p_1) = T|_{p_2}$ 未坍缩，故 $p_1$ 未暴露；对称地 $p_2$ 亦未暴露。对二者分别应用 (4) 得 $q_1 = \pi'_1 d$、$q_2 = \pi'_2 \bar{d}$ 且 $\phi_\rho(\pi'_1) = \pi = \phi_\rho(\pi'_2)$，单射性推出 $\pi'_1 = \pi'_2$，故 $q_1, q_2$ 在 $T'$ 中互为亲兄弟且父门与吸收赋值均保持不变。对后半段，反设 $p_1 = \pi_1 d_1$ 与 $p_2 = \pi_2 d_2$ 均未暴露；由 (4) 得 $q_1 = \pi'_1 d_1$、$q_2 = \pi'_2 d_2$，其中 $\phi_\rho(\pi'_i) = \pi_i$。由于 $q_1, q_2$ 在 $T'$ 中是樱桃门，必有 $\pi'_1 = \pi'_2$ 且 $d_2 = \bar{d}_1$，从而 $\pi_1 = \phi_\rho(\pi'_1) = \phi_\rho(\pi'_2) = \pi_2$，即 $p_2 = \pi_1 \bar{d}_1 = \mathrm{sib}(p_1)$，与假设矛盾。 $\square$

#### 引理 2.7（暴露存活叶子计数上界）
设 $T \in \mathcal{F}(V)$ 满足 $|T| \ge 2$，单变量限制 $\rho = [v \mapsto \varepsilon]$ 产生非常数公式 $T' = \mathrm{restr}(T, \rho) \in \mathcal{F}(V)$。则全部被暴露存活叶子的原兄弟子树族 $\{ S_T(p) : p \in \mathrm{Exp}_\rho(T) \}$ 两两不相交，且每棵至少包含一片 $v$-叶子。特别地，
$$
|\mathrm{Exp}_\rho(T)| \le c_T(v).
$$

**证明.** 对每片 $p \in \mathrm{Exp}_\rho(T)$，其原兄弟子树 $S_T(p) = T|_{\mathrm{sib}(p)}$ 是无常数公式且在单变量限制 $[v \mapsto \varepsilon]$ 下坍缩为常数；对公式作简单归纳可知任何在此限制下坍缩为常数的无常数公式至少含一片 $v$-叶子，故 $\mathcal{L}(S_T(p)) \cap \mathcal{L}_T(v) \neq \varnothing$。

下证对任意两片不同叶子 $p_1, p_2 \in \mathrm{Exp}_\rho(T)$，其兄弟位置 $s_1 = \mathrm{sib}(p_1)$ 与 $s_2 = \mathrm{sib}(p_2)$ 不可比（$s_1 \perp s_2$）。首先，因 $\mathrm{sib}$ 是对合且 $p_1 \neq p_2$，必有 $s_1 \neq s_2$。其次，反设 $s_1 \prec s_2$。写出 $p_2 = \pi_2 d_2$，则 $s_2 = \pi_2 \bar{d}_2$；由于 $s_1$ 是 $\pi_2 \bar{d}_2$ 的真前缀，必有 $s_1 \preceq \pi_2 \prec \pi_2 d_2 = p_2$，从而 $p_2 \in \mathcal{L}(T|_{s_1}) = \mathcal{L}(S_T(p_1))$。但 $\mathrm{restr}(S_T(p_1), \rho) \in \{0,1\}$，由引理 2.6(3) 知 $p_2 \notin \mathrm{Surv}_\rho(T)$，与 $p_2 \in \mathrm{Exp}_\rho(T) \subseteq \mathrm{Surv}_\rho(T)$ 矛盾。对称地 $s_2 \not\prec s_1$，故 $s_1 \perp s_2$。由此 $\{ \mathcal{L}(S_T(p)) : p \in \mathrm{Exp}_\rho(T) \}$ 是 $\mathcal{L}(T)$ 中两两不相交且各与 $\mathcal{L}_T(v)$ 相交的子集族，因此 $|\mathrm{Exp}_\rho(T)| \le |\mathcal{L}_T(v)| = c_T(v)$。 $\square$

## 3. 通用结构下界引理与基础精确值

#### 引理 3.1（Subbotovskaya 兄弟消去引理 [8]）
设 $T \in \mathcal{F}(V)$ 是计算非常数函数 $f$ 的最小标准公式（$|T| = L(f) \ge 2$），变量 $x \in V$ 满足 $c_T(x) \ge 1$。则：
1. 对每片 $p \in \mathcal{L}_T(x)$，其兄弟子树 $S_T(p)$ 不含任何 $x$-叶子；
2. 兄弟子树族 $\{ S_T(p) : p \in \mathcal{L}_T(x) \}$ 两两不相交；
3. 对任意 $\varepsilon \in \{0,1\}$，令 $A_\varepsilon := \{ p \in \mathcal{L}_T(x) : \varepsilon_T(p) = \varepsilon \}$，有
$$
L^*(f|_{x=\varepsilon}) + c_T(x) + \sum_{p \in A_\varepsilon} |S_T(p)| \le |T|.
$$
特别地，选取满足 $|A_{\varepsilon^*}| \ge \lceil c_T(x)/2 \rceil$ 的多数吸收赋值 $\varepsilon^* \in \{0,1\}$，即得
$$
L^*(f|_{x=\varepsilon^*}) \le |T| - c_T(x) - \lceil c_T(x)/2 \rceil.
$$

**证明.** (1) 反设某片 $p = \pi d \in \mathcal{L}_T(x)$ 的兄弟子树 $S_T(p) = T|_{\pi\bar{d}}$ 含至少一片 $x$-叶子。记 $\bar{\varepsilon} := 1 - \varepsilon_T(p)$ 为 $p$ 的中性赋值。将 $T$ 中的子公式 $S_T(p)$ 替换为 $\mathrm{restr}(S_T(p), [x \mapsto \bar{\varepsilon}])$，再将可能出现的布尔常数沿树自底向上按语法规则传播。对任意输入赋值 $\alpha$：若 $\alpha(x) = \varepsilon_T(p)$，则 $T|_p$ 取吸收常数 $g(\mathrm{op}_T(p))$，父门 $T|_\pi$ 输出恒为 $g(\mathrm{op}_T(p))$，与另一支取值无关；若 $\alpha(x) = \bar{\varepsilon}$，则 $\mathrm{restr}(S_T(p), [x \mapsto \bar{\varepsilon}])$ 与 $S_T(p)$ 在 $\alpha$ 上求值一致。故修改后仍精确计算 $f$。因 $f$ 非常数，常数传播不会使整棵树坍缩为常数，所得标准公式 $T^*$ 计算 $f$；又因替换至少消去了 $S_T(p)$ 中那片 $x$-叶子，故 $|T^*| < |T|$，与 $T$ 的最小性矛盾。

(2) 对每片 $p = \pi d \in \mathcal{L}_T(x)$，由 (1) 知其父门子树 $T|_\pi$ 恰含 $p$ 为唯一一片 $x$-叶子。因此对任意两片不同 $p_1 = \pi_1 d_1, p_2 = \pi_2 d_2 \in \mathcal{L}_T(x)$，既不可能 $\pi_1 \preceq \pi_2$ 也不可能 $\pi_2 \preceq \pi_1$（否则较大的父子树会同时包含 $p_1, p_2$）。故 $\pi_1 \perp \pi_2$，进而 $\mathrm{sib}(p_1) \perp \mathrm{sib}(p_2)$。

(3) 若 $f|_{x=\varepsilon}$ 为常函数，则 $L^*(f|_{x=\varepsilon}) = 0$，不等式直接由 $\mathcal{L}_T(x)$ 与 $\bigsqcup_{p \in A_\varepsilon} \mathcal{L}(S_T(p))$ 在 $\mathcal{L}(T)$ 中两两不相交得到。否则 $T' := \mathrm{restr}(T, [x \mapsto \varepsilon])$ 是计算 $f|_{x=\varepsilon}$ 的非常数公式，故 $|T'| \ge L^*(f|_{x=\varepsilon})$。对每片 $p = \pi d \in A_\varepsilon$，有 $\mathrm{restr}(T|_\pi, [x \mapsto \varepsilon]) = g(\mathrm{op}_T(p))$，由引理 2.6(3) 知 $S_T(p)$ 的全部叶子以及全部 $x$-叶子均不存活。由 (1)(2)，集合 $D := \mathcal{L}_T(x) \sqcup \bigsqcup_{p \in A_\varepsilon} \mathcal{L}(S_T(p))$ 为不相交并，应用引理 2.6(3) 即得 $|T'| + c_T(x) + \sum_{p \in A_\varepsilon} |S_T(p)| \le |T|$。由 $|S_T(p)| \ge 1$ 及 $|A_0| + |A_1| = c_T(x)$，取多数吸收值 $\varepsilon^*$ 即得末式。 $\square$

#### 引理 3.2（投影限制与只读一次精确复合）
设 $n, m \ge 1$，$f : \{0,1\}^n \to \{0,1\}$ 非常数，$g : \{0,1\}^m \to \{0,1\}$ 实质依赖全部 $m$ 个变量。则
$$
L(f \diamond g) \ge m \cdot L(f).
$$
特别地，若 $h_m : \{0,1\}^m \to \{0,1\}$ 实质依赖全部 $m$ 个变量且 $L(h_m) = m$，则 $L(f \diamond h_m) = m \cdot L(f)$。

**证明.** 任取计算 $f \diamond g$ 的标准公式 $T$（变量块为 $X^{(i)} = (x_{i,1},\dots,x_{i,m})$，$1 \le i \le n$）。在每个块 $i$ 中取使 $c_T(x_{i, j_i})$ 最小的指标 $j_i$，则由平均原理有
$$
c_T(x_{i, j_i}) \le \frac{1}{m} \sum_{j=1}^m c_T(x_{i,j}).
$$
因 $g$ 实质依赖第 $j_i$ 个输入，存在支集为 $X^{(i)} \setminus \{x_{i, j_i}\}$ 的部分赋值 $\rho_i$，使 $g|_{\rho_i}(x_{i, j_i}) = x_{i, j_i} \oplus \sigma_i$（$\sigma_i \in \{0,1\}$）。令 $\rho = \bigcup_{i=1}^n \rho_i$，则 $(f \diamond g)|_\rho$ 与 $f$ 仅相差若干输入文字的全局翻转，由 NPN 不变性知其非常数且最小公式规模等于 $L(f)$。施加纯语法限制得 $T' := \mathrm{restr}(T, \rho)$，其叶子仅取自 $\{x_{1,j_1},\dots,x_{n,j_n}\}$。由引理 2.6(2)，
$$
L(f) \le |T'| \le \sum_{i=1}^n c_T(x_{i, j_i}) \le \frac{1}{m} \sum_{i=1}^n \sum_{j=1}^m c_T(x_{i,j}) = \frac{|T|}{m}.
$$
对 $T$ 取最小即证 $L(f \diamond g) \ge m \cdot L(f)$。当 $L(h_m) = m$ 时，结合直接复合上界 $L(f \diamond h_m) \le L(f)L(h_m) = m \cdot L(f)$ 即得等号。 $\square$

#### 引理 3.3（单叶子祖先链分解引理）
设布尔函数 $f(w, \mathbf{y})$ 定义在 $\{w\} \sqcup Y$ 上，且存在 $\mathbf{y}^* \in \{0,1\}^Y$ 满足 $f(0, \mathbf{y}^*) = 0 < 1 = f(1, \mathbf{y}^*)$。记 $f_0(\mathbf{y}) := f(0, \mathbf{y})$、$f_1(\mathbf{y}) := f(1, \mathbf{y})$，并定义
$$
D := \{ \mathbf{y} \in \{0,1\}^Y : f_0(\mathbf{y}) = 0 \text{ 且 } f_1(\mathbf{y}) = 1 \}, \qquad
Z_1 := \{ \mathbf{y} \in \{0,1\}^Y : f_1(\mathbf{y}) = 0 \}, \qquad
O_0 := \{ \mathbf{y} \in \{0,1\}^Y : f_0(\mathbf{y}) = 1 \}.
$$
若标准公式 $T$ 计算 $f$ 且满足 $c_T(w) = 1$，则沿唯一一片 $w$-叶子到根的路径，所有旁支子树按所连父门类型分为两族 $\{G_k\}_{k \in I_\wedge}$（连于 $\wedge$-门）与 $\{G_k\}_{k \in I_\vee}$（连于 $\vee$-门），它们均不含 $w$-叶子，且函数 $\alpha(\mathbf{y}) := \bigwedge_{k \in I_\wedge} [G_k](\mathbf{y})$（空合取取 $1$）与 $\beta(\mathbf{y}) := \bigvee_{k \in I_\vee} [G_k](\mathbf{y})$（空析取取 $0$）满足：
1. 对任意 $\mathbf{y} \in D$，有 $\alpha(\mathbf{y}) = 1$ 且 $\beta(\mathbf{y}) = 0$；
2. 对任意 $\mathbf{y} \in Z_1$ 有 $\alpha(\mathbf{y}) = 0$，对任意 $\mathbf{y} \in O_0$ 有 $\beta(\mathbf{y}) = 1$；
3. 叶集 $\bigsqcup_{k \in I_\wedge} \mathcal{L}(G_k)$ 与 $\bigsqcup_{k \in I_\vee} \mathcal{L}(G_k)$ 两两不相交，且
$$
|T| = 1 + \sum_{k \in I_\wedge} |G_k| + \sum_{k \in I_\vee} |G_k| \ge 1 + L^*(\alpha) + L^*(\beta).
$$

**证明.** 因内部门均单调且 $c_T(w) = 1$，若唯一 $w$-叶子为负文字 $\neg w$，则对任意 $\mathbf{y}$ 有 $f_0(\mathbf{y}) \ge f_1(\mathbf{y})$，与 $f_0(\mathbf{y}^*) = 0 < 1 = f_1(\mathbf{y}^*)$ 矛盾，故该叶子必为正文字 $w$。从该叶子沿祖先链向上直达根节点，整棵树拆为该叶子与两两不相交且不含 $w$ 的旁支子树 $G_1, \dots, G_r$，叶子数满足 $|T| = 1 + \sum_{k=1}^r |G_k|$。按父门类型划分为 $I_\wedge$ 与 $I_\vee$ 并使用 $L^*$ 的次可加性，即得 (3)。

对 (1)，任取 $\mathbf{y} \in D$。若存在 $k \in I_\wedge$ 使 $[G_k](\mathbf{y}) = 0$，则该 $\wedge$-门恒输出 $0$，与 $w$ 无关，导致 $f_0(\mathbf{y}) = f_1(\mathbf{y})$，矛盾；故所有 $k \in I_\wedge$ 满足 $[G_k](\mathbf{y}) = 1$，即 $\alpha(\mathbf{y}) = 1$。对偶地，若存在 $k \in I_\vee$ 使 $[G_k](\mathbf{y}) = 1$，该 $\vee$-门恒输出 $1$ 亦导致 $f_0(\mathbf{y}) = f_1(\mathbf{y})$，故 $\beta(\mathbf{y}) = 0$。

对 (2)，任取 $\mathbf{y} \in Z_1$ 并置 $w = 1$。若所有 $k \in I_\wedge$ 满足 $[G_k](\mathbf{y}) = 1$，则沿路径自底向上归纳可知每个祖先门均输出 $1$（$\wedge$-门输入 $1 \wedge 1 = 1$，$\vee$-门输入 $1 \vee \text{任意值} = 1$），从而 $f_1(\mathbf{y}) = 1$，与 $\mathbf{y} \in Z_1$ 矛盾；故 $\alpha(\mathbf{y}) = 0$。对偶地，在 $\mathbf{y} \in O_0$ 上置 $w = 0$ 迫使存在 $k \in I_\vee$ 使 $[G_k](\mathbf{y}) = 1$，即 $\beta(\mathbf{y}) = 1$。 $\square$

#### 推论 3.4（$\mathrm{MAJ}_3$ 独立槽位单次出现下界）
设 $U : \{0,1\}^{V_1} \to \{0,1\}$ 与 $V : \{0,1\}^{V_2} \to \{0,1\}$ 是两两不相交变量集 $\{t\}, V_1, V_2$ 上的非常数布尔函数。若任意标准公式 $T$ 计算 $\mathrm{MAJ}_3(t, U, V)$ 或 $\mathrm{MAJ}_3(\neg t, U, V)$ 且满足 $c_T(t) = 1$，则
$$
|T| \ge 1 + 2\bigl(L(U) + L(V)\bigr).
$$

**证明.** 负文字情形先全局翻转 $t \leftrightarrow \neg t$。因 $U, V$ 非常数，存在 $\mathbf{u}_0, \mathbf{u}_1 \in \{0,1\}^{V_1}$ 与 $\mathbf{v}_0, \mathbf{v}_1 \in \{0,1\}^{V_2}$ 满足 $U(\mathbf{u}_b) = b$、$V(\mathbf{v}_b) = b$（$b \in \{0,1\}$）。特别地，$(\mathbf{u}_1, \mathbf{v}_0)$ 见证 $f(0,\cdot) = 0 < 1 = f(1,\cdot)$，故引理 3.3 给出 $\alpha, \beta$ 满足 $|T| \ge 1 + L^*(\alpha) + L^*(\beta)$。

对 $\alpha$，固定 $\mathbf{u} := \mathbf{u}_0$ 使 $U = 0$：当 $V(\mathbf{v}) = 1$ 时 $(\mathbf{u}_0, \mathbf{v}) \in D$ 故 $\alpha(\mathbf{u}_0, \mathbf{v}) = 1$，当 $V(\mathbf{v}) = 0$ 时 $(\mathbf{u}_0, \mathbf{v}) \in Z_1$ 故 $\alpha(\mathbf{u}_0, \mathbf{v}) = 0$；因此 $\alpha(\mathbf{u}_0, \cdot) = V$。对称地 $\alpha(\cdot, \mathbf{v}_0) = U$。因两截面均非常数，$\alpha$ 非常数，由引理 2.3 得 $L^*(\alpha) = L(\alpha) \ge L(U) + L(V)$。对偶地，固定 $\mathbf{u} := \mathbf{u}_1$ 得 $\beta(\mathbf{u}_1, \cdot) = V$（分别用 $D$ 与 $O_0$）且 $\beta(\cdot, \mathbf{v}_1) = U$，故 $L^*(\beta) \ge L(U) + L(V)$。综合得 $|T| \ge 1 + 2(L(U) + L(V))$。 $\square$

#### 引理 3.5（块级兄弟子树不相交引理）
设 $T \in \mathcal{F}(V)$ 满足 $|T| \ge 2$，$W \subseteq V$ 为变量子集。若对每片 $p \in \mathcal{L}_T(W)$ 均有 $\mathcal{L}(S_T(p)) \cap \mathcal{L}_T(W) = \varnothing$，则兄弟子树族 $\{ S_T(p) : p \in \mathcal{L}_T(W) \}$ 两两不相交。

**证明.** 对每片 $p = \pi d \in \mathcal{L}_T(W)$，条件 $\mathcal{L}(S_T(p)) \cap \mathcal{L}_T(W) = \varnothing$ 表明 $p$ 是父子树 $T|_\pi$ 中唯一属于 $\mathcal{L}_T(W)$ 的叶子。故任意两片不同 $p_1 = \pi_1 d_1, p_2 = \pi_2 d_2 \in \mathcal{L}_T(W)$ 的父位置必不可比（$\pi_1 \perp \pi_2$），从而 $\mathrm{sib}(p_1) \perp \mathrm{sib}(p_2)$。 $\square$

#### 命题 3.6（基础精确公式规模）
下列精确德摩根公式规模成立：
1. $L(\mathrm{AND}_2) = L(\mathrm{OR}_2) = 2$，$L(\mathrm{XOR}_2) = 4$；
2. $L(\mathrm{MAJ}_3) = 5$；
3. 对两两不相交变量块 $Y = (y_1, y_2, y_3)$、$Z = (z_1, z_2, z_3)$ 及单变量 $q \notin Z$，有
$$
L\bigl(\mathrm{MAJ}_3(Y) \wedge \mathrm{MAJ}_3(Z)\bigr) = L\bigl(\mathrm{MAJ}_3(Y) \vee \mathrm{MAJ}_3(Z)\bigr) = 10, \qquad
L\bigl(q \wedge \mathrm{MAJ}_3(Z)\bigr) = L\bigl(q \vee \mathrm{MAJ}_3(Z)\bigr) = 6.
$$

**证明.** (1) $\mathrm{AND}_2$ 与 $\mathrm{OR}_2$ 均实质依赖 $2$ 个变量，故规模 $\ge 2$，单门公式即达等号。对 $\mathrm{XOR}_2(y,z) = y \oplus z$，两个变量各有严格上升与严格下降的一维截面，故 $c_T(y) \ge 2$ 且 $c_T(z) \ge 2$，得 $L(\mathrm{XOR}_2) \ge 4$；显式公式 $(y \vee z) \wedge (\neg y \vee \neg z)$ 达规模 $4$。

(2) 显式公式 $(x_1 \wedge x_2) \vee (x_3 \wedge (x_1 \vee x_2))$ 给出 $L(\mathrm{MAJ}_3) \le 5$。反设最小公式 $T$ 满足 $|T| \le 4$；因实质依赖全部 $3$ 变量故 $|T| \in \{3, 4\}$。将任一变量赋 $0$ 或 $1$ 得规模为 $2$ 的 $\mathrm{AND}_2$ 或 $\mathrm{OR}_2$。若 $|T| = 3$ 则 $c_T(x_1) = 1$，引理 3.1(3) 给出 $2 \le 3 - 1 - 1 = 1$，矛盾；若 $|T| = 4$ 则必有变量 $c_T(x_i) \ge 2$，引理 3.1(3) 给出 $2 \le 4 - 2 - 1 = 1$，矛盾。故 $L(\mathrm{MAJ}_3) = 5$。

(3) 上界直接由 $L(\mathrm{MAJ}_3) = 5$ 与 $L(q) = 1$ 给出，下界对两不相交变量块分别取全 $1$（对 $\wedge$）或全 $0$（对 $\vee$）并应用引理 2.3 立得。 $\square$

## 4. $\mathrm{MAJ}_3 \diamond \mathrm{XOR}_2$ 与 $\mathrm{MAJ}_3 \diamond \mathrm{IP}_4$ 的精确规模

本节证明定理 1.1 与推论 1.2。核心在于用纯组合方法建立 $L(M_5) = 14$（命题 4.2），其基石是四变量函数 $Q_\tau$ 的 8 叶结构刚性。

### 4.1 $Q_\tau$ 的 8 叶结构刚性

对极性 $\tau \in \{0,1\}$，定义四变量函数
$$
Q_\tau(a, b, y, z) := \mathrm{MAJ}_3\bigl(a,\ (b, \tau),\ y \oplus z\bigr),
$$
即 $Q_1(a,b,y,z) = \mathrm{MAJ}_3(a, b, y \oplus z)$，$Q_0(a,b,y,z) = \mathrm{MAJ}_3(a, \neg b, y \oplus z)$。

#### 引理 4.1（$Q_\tau$ 的 8 叶刚性）
对每个 $\tau \in \{0,1\}$，有 $L(Q_\tau) = 8$。此外，任意计算 $Q_\tau$ 的 8 叶标准公式 $T$ 必满足：
1. $c_T(a) = c_T(b) = c_T(y) = c_T(z) = 2$；
2. 属于 $\{a, b\}$ 的 4 片叶子构成两个樱桃门，每个樱桃门各含一片 $a$-叶子与一片 $b$-叶子；
3. 两片 $a$-叶子均为正文字（$a$），两片 $b$-叶子均具极性 $\tau$（当 $\tau = 1$ 时均为 $b$，当 $\tau = 0$ 时均为 $\neg b$）。

**证明.** 由全局翻转 $b \leftrightarrow \neg b$ 的 NPN 对称性，仅需证明 $\tau = 1$ 情形，记 $Q := Q_1$。

显式公式 $(a \wedge b) \vee \bigl((a \vee b) \wedge (y \vee z) \wedge (\neg y \vee \neg z)\bigr)$ 恰用 $2 + 2 + 4 = 8$ 片叶子计算 $Q$，故 $L(Q) \le 8$。任取计算 $Q$ 的标准公式 $T$。变量 $y, z$ 各有严格上升与严格下降截面（取 $a = 1, b = 0$），故 $c_T(y) \ge 2$ 且 $c_T(z) \ge 2$。因 $Q$ 实质依赖 $a, b$，有 $c_T(a) \ge 1$ 与 $c_T(b) \ge 1$。若 $c_T(a) = 1$ 或 $c_T(b) = 1$，推论 3.4 给出 $|T| \ge 1 + 2(L(b) + L(\mathrm{XOR}_2)) = 1 + 2(1 + 4) = 11$。因此只要 $|T| \le 8$ 就必有 $c_T(a) \ge 2$ 且 $c_T(b) \ge 2$，总计 $|T| \ge 2 + 2 + 2 + 2 = 8$。于是 $L(Q) = 8$，且每个 8 叶公式 $T$ 都是最小公式并满足 (1)。

现设 $|T| = 8$。令 $a := 0$ 得 $b \wedge (y \oplus z)$，令 $a := 1$ 得 $b \vee (y \oplus z)$；由引理 2.3 知二者最小规模均至少为 $1 + 4 = 5$，且任何计算它们的公式必须至少含 $1$ 片 $b$-叶子与 $4$ 片 $\{y, z\}$-叶子。由引理 3.1，两片 $a$-叶子 $p_1, p_2$ 的兄弟子树 $S_T(p_1), S_T(p_2)$ 两两不相交且不含 $a$。若 $\varepsilon_T(p_1) = \varepsilon_T(p_2)$，引理 3.1(3) 给出 $5 \le 8 - 2 - 2 = 4$，矛盾。故 $\varepsilon_T(p_1) \neq \varepsilon_T(p_2)$，不妨设 $\varepsilon_T(p_1) = 0$、$\varepsilon_T(p_2) = 1$。

对 $\varepsilon = 0$ 应用引理 3.1(3) 得 $5 + 2 + |S_T(p_1)| \le 8$，故 $|S_T(p_1)| = 1$，且 $T'_0 := \mathrm{restr}(T, [a \mapsto 0])$ 关于删除集 $\{p_1, p_2, \mathrm{sib}(p_1)\}$ 紧，规模恰为 $5$。因 $T'_0$ 必须保留全部 $4$ 片 $\{y, z\}$-叶子，单叶 $\mathrm{sib}(p_1)$ 不属于 $\{y, z\}$ 也不属于 $\{a\}$（引理 3.1(1)），故 $\mathrm{sib}(p_1) \in \mathcal{L}_T(b)$。对称地令 $a := 1$ 得 $|S_T(p_2)| = 1$ 且 $\mathrm{sib}(p_2) \in \mathcal{L}_T(b)$。由 $S_T(p_1)$ 与 $S_T(p_2)$ 不相交知 $\mathrm{sib}(p_1)$ 与 $\mathrm{sib}(p_2)$ 是两片互异的 $b$-叶子，证得 (2)。

最后，在 $T'_0 = \mathrm{restr}(T, [a \mapsto 0])$ 中，唯一存活的 $b$-叶子是 $\mathrm{sib}(p_2)$（由引理 2.6(2)，文字极性不变）。由于 $b \wedge (y \oplus z)$ 在 $(y,z) = (1,0)$ 处关于 $b$ 严格上升且内部门全为单调门，该唯一 $b$-叶子 $\mathrm{sib}(p_2)$ 必为正文字。对称地令 $a := 1$ 知 $\mathrm{sib}(p_1)$ 亦为正文字。由 $a$ 与 $b$ 的完全对称性，两片 $a$-叶子 $p_1, p_2$ 亦全为正文字，证得 (3)。 $\square$

### 4.2 $L(M_5) = 14$ 的纯组合证明

定义五变量函数
$$
M_5(a, u, v, y, z) := \mathrm{MAJ}_3(a,\ u \oplus v,\ y \oplus z).
$$

#### 命题 4.2
$L(M_5) = 14$。

**证明.** 显式公式
$$
\bigl((u \oplus v) \wedge (a \vee (y \oplus z))\bigr) \vee \bigl(a \wedge (y \oplus z)\bigr)
$$
将每个异或以 4 片叶子实现，共用 $4 + (1 + 4) + (1 + 4) = 14$ 片叶子计算 $M_5$，故 $L(M_5) \le 14$。

反设 $L(M_5) \le 13$，取计算 $M_5$ 的最小标准公式 $T \in \mathcal{F}(\{a, u, v, y, z\})$，记 $s := |T| \le 13$。分四步导出矛盾。

**第一步：锁定规模与唯一次数分布。** 四个异或变量 $x \in \{u, v, y, z\}$ 在 $M_5$ 中各有严格上升与严格下降截面，故 $c_T(x) \ge 2$。因 $M_5$ 实质依赖 $a$，有 $c_T(a) \ge 1$；若 $c_T(a) = 1$，推论 3.4 给出 $s \ge 1 + 2(4 + 4) = 17 > 13$，矛盾，故 $c_T(a) \ge 2$。

将 $a$ 赋为 $\varepsilon \in \{0,1\}$ 得 $(u \oplus v) \wedge (y \oplus z)$ 或 $(u \oplus v) \vee (y \oplus z)$，由引理 2.3 与命题 3.6(1) 知二者最小规模均至少为 $4 + 4 = 8$。将任一异或变量 $x \in \{u, v, y, z\}$ 赋为 $\varepsilon \in \{0,1\}$ 将其所在异或块变为同块伙伴 $x'$ 或 $\neg x'$，得 $Q_\tau$（差变量重命名），由引理 4.1 知其精确规模为 $8$。从而由引理 3.1(3)，每个 $x \in \{u, v, y, z\}$ 必满足 $c_T(x) \le 3$（否则 $8 \le s - 4 - 2 \le 7$，矛盾）。

其次，四个异或变量中必至少存在一个满足 $c_T(x) = 3$。若不然，则 $c_T(u) = c_T(v) = c_T(y) = c_T(z) = 2$，对 $a$ 取多数吸收赋值并应用引理 3.1(3) 得 $8 + c_T(a) + \lceil c_T(a)/2 \rceil \le |T| = c_T(a) + 8$，与 $c_T(a) \ge 2$ 矛盾。

现任取满足 $c_T(x) = 3$ 的异或变量 $x \in \{u, v, y, z\}$，记其同块伙伴为 $x'$。取 $x$ 的多数吸收赋值 $\varepsilon_x$，由引理 3.1(3) 得
$$
8 \le L^*(M_5|_{x=\varepsilon_x}) \le s - c_T(x) - |A_{\varepsilon_x}| \le 13 - 3 - 2 = 8.
$$
故每处不等号皆取等：$s = 13$，$|A_{\varepsilon_x}| = 2$，$x$ 的两片多数吸收叶子 $p_{x,1}, p_{x,2}$ 各有单叶亲兄弟 $s_{x,1} = \mathrm{sib}(p_{x,1})$ 与 $s_{x,2} = \mathrm{sib}(p_{x,2})$，且受限公式 $T'_x := \mathrm{restr}(T, [x \mapsto \varepsilon_x])$ 是计算 $Q_\tau$（伙伴 $x'$ 具极性 $\tau = 1 - \varepsilon_x$）的 8 叶最优公式，关于 5 叶删除集
$$
E_x := \mathcal{L}_T(x) \cup \{s_{x,1}, s_{x,2}\}
$$
紧，即 $\mathrm{Surv}_{[x\mapsto\varepsilon_x]}(T) = \mathcal{L}(T) \setminus E_x$。由引理 4.1(3)，$T'_x$ 中存活的两片 $x'$-叶子必须具有**相同**极性 $\tau$。然而 $x'$ 在原树 $T$ 中同时具正负文字；若 $c_T(x') = 2$，原树仅有的一正一负两片 $x'$-叶子将全部以原极性存活于 $T'_x$ 中，矛盾！故必有 $c_T(x') = 3$。

若两个异或块均为 $(3,3)$，则 $s = c_T(a) + 12 \ge 14 > 13$，矛盾。由两异或块的对称性，唯一可能的次数分布为
$$
\bigl(c_T(a),\, c_T(u),\, c_T(v),\, c_T(y),\, c_T(z)\bigr) = (3, 3, 3, 2, 2), \qquad s = 13.
$$

记 $\varepsilon_u, \varepsilon_v \in \{0,1\}$ 为 $u, v$ 的多数吸收赋值，对应紧的 8 叶公式为 $T'_u := \mathrm{restr}(T, [u \mapsto \varepsilon_u])$ 与 $T'_v := \mathrm{restr}(T, [v \mapsto \varepsilon_v])$。由引理 4.1(1)，$T'_u$ 在 $(a, v, y, z)$ 上的次数分布为 $(2,2,2,2)$。与原树 $(3,3,2,2)$ 对照，删除集 $E_u = \mathcal{L}_T(u) \cup \{s_{u,1}, s_{u,2}\}$ 除 $3$ 片 $u$-叶子外，恰含 $1$ 片 $a$-叶子与 $1$ 片 $v$-叶子，**不含任何 $\{y,z\}$-叶子**。记 $u_{\min} \in \mathcal{L}_T(u)$ 为 $u$ 唯一的少数吸收叶子（$\varepsilon_T(u_{\min}) = 1 - \varepsilon_u$），记 $u_a, u_v$ 为 $u$ 的两片多数吸收叶子，使 $s_{u,a} := \mathrm{sib}(u_a) \in \mathcal{L}_T(a)$ 且 $s_{u,v} := \mathrm{sib}(u_v) \in \mathcal{L}_T(v)$。对称地记 $v_{\min} \in \mathcal{L}_T(v)$ 为 $v$ 唯一的少数吸收叶子，$v_a, v_u$ 为 $v$ 的两片多数吸收叶子，使 $s_{v,a} := \mathrm{sib}(v_a) \in \mathcal{L}_T(a)$ 且 $s_{v,u} := \mathrm{sib}(v_u) \in \mathcal{L}_T(u)$。特别地，叶集 $L_{yz} := \mathcal{L}_T(\{y, z\})$ 的全部 4 片叶子在 $T'_u$ 与 $T'_v$ 中均存活。

**第二步：$L_{yz}$ 的 4 棵兄弟子树两两不相交且规模恒为 2。** 任取 $p \in L_{yz}$；由 $y, z$ 对称性设 $p \in \mathcal{L}_T(y)$，简记 $S := S_T(p)$、$\varepsilon := \varepsilon_T(p)$。
1. **$\mathcal{L}(S) \cap L_{yz} = \varnothing$**：由引理 3.1(1)，$S$ 不含 $y$-叶子。若 $S$ 含 $z$-叶子，令 $y := \varepsilon$ 消去全部 2 片 $y$-叶子及整棵 $S$（至少 1 片 $z$-叶子），得计算 $Q_{1-\varepsilon}(a, z, u, v)$ 的公式，规模至多为 $13 - 2 - 1 = 10$ 且 $z$ 的出现次数至多为 $2 - 1 = 1$（由实质依赖恰为 $1$），与推论 3.4 给出的 $1 + 2(1 + 4) = 11$ 下界矛盾。由引理 3.5，四棵兄弟子树 $\{S_T(p) : p \in L_{yz}\}$ 两两不相交。
2. **$|S| \le 2$**：若 $|S| \ge 3$，令 $y := \varepsilon$ 消去 2 片 $y$-叶子及整棵 $S$，得计算 $Q_{1-\varepsilon}(a, z, u, v)$ 的公式 $T'_y$，规模至多为 $13 - 2 - 3 = 8$，由引理 4.1 必有 $|T'_y| = 8$。因 $\mathcal{L}(S) \cap \mathcal{L}_T(z) = \varnothing$ 且 $c_{T'_y}(z) = 2$，原树全部 2 片极性相反的 $z$-叶子以原极性存活于 $T'_y$ 中，与引理 4.1(3) 矛盾。
3. **$|S| \neq 1$**：若 $S$ 为单叶 $r = \mathrm{sib}(p)$，则 $\{p, r\}$ 是 $T$ 中的樱桃门且 $r \notin L_{yz}$。断言 $r \in \mathcal{L}_T(u)$：若 $r \notin \mathcal{L}_T(u)$，则 $r \neq s_{u,a}$ 且 $r \neq s_{u,v}$（若 $r = s_{u,a}$ 则 $\mathrm{sib}(r) = u_a \in \mathcal{L}_T(u)$，与 $\mathrm{sib}(r) = p \in L_{yz}$ 矛盾，对 $s_{u,v}$ 同理）。于是 $r \notin E_u$，故 $p$ 与 $r$ 同时存活于 $T'_u$ 中。由引理 2.6(5)，二者的像 $q_p, q_r$ 在 8 叶最优公式 $T'_u$（计算 $Q_{1-\varepsilon_u}(a,v,y,z)$）中构成樱桃门。因 $r \notin L_{yz} \cup \mathcal{L}_T(u)$，必有 $q_r \in \mathcal{L}_{T'_u}(\{a, v\})$；但引理 4.1(2) 要求 $T'_u$ 中每片 $\{a,v\}$-叶子的亲兄弟必属 $\{a,v\}$，与 $q_p \in \mathcal{L}_{T'_u}(\{y,z\})$ 矛盾。故 $r \in \mathcal{L}_T(u)$。对 $T'_v$ 重复完全相同的论证得 $r \in \mathcal{L}_T(v)$，与 $u \neq v$ 矛盾。

综合以上三点及 $|S| \ge 1$，对所有 $p \in L_{yz}$ 必有 $|S_T(p)| = 2$。

**第三步：$u_{\min}$ 与 $v_{\min}$ 均不落入任何 $S_T(p)$（$p \in L_{yz}$）。** 反设存在 $p \in L_{yz}$ 使 $u_{\min} \in \mathcal{L}(S_T(p))$。因 $|S_T(p)| = 2$，子树 $S_T(p)$ 是由 $u_{\min}$ 与另一片叶子 $r' = \mathrm{sib}(u_{\min})$ 构成的樱桃门。由引理 3.1(1) 用于 $u_{\min}$ 知 $r' \notin \mathcal{L}_T(u)$；由第二步 (1) 知 $r' \notin L_{yz}$；故 $r' \in \mathcal{L}_T(\{a, v\})$。又因 $\mathrm{sib}(r') = u_{\min} \notin \{u_a, u_v\}$，故 $r' \neq s_{u,a}$ 且 $r' \neq s_{u,v}$，于是 $r' \notin E_u$，即 $r' \in \mathrm{Surv}_{[u\mapsto\varepsilon_u]}(T)$。

考察子树限制 $\mathrm{restr}(S_T(p), [u \mapsto \varepsilon_u])$。因 $r' \in \mathcal{L}(S_T(p))$ 存活，由引理 2.6(3) 知 $S_T(p)$ 不坍缩为常数，故 $\mathrm{restr}(S_T(p), [u \mapsto \varepsilon_u]) = S' \in \mathcal{F}$ 为非常数公式。又 $S_T(p)$ 规模为 $2$ 且含被赋值的叶子 $u_{\min}$，故 $S'$ 规模必为 $1$，即与 $r'$ 同变量（属于 $\{a,v\}$）的单叶。于是存活叶子 $p \in \mathrm{Surv}_{[u\mapsto\varepsilon_u]}(T)$ 未暴露，由引理 2.6(4)，其在 $T'_u$ 中的像 $q_p \in \mathcal{L}_{T'_u}(\{y,z\})$ 的兄弟子树为单叶 $S' \in \mathcal{L}_{T'_u}(\{a,v\})$，即 $q_p$ 与一片 $\{a,v\}$-叶子在 $T'_u$ 中构成樱桃门，与引理 4.1(2) 矛盾。因此 $u_{\min} \notin \mathcal{L}(S_T(p))$ 对所有 $p \in L_{yz}$ 成立；对称地，$v_{\min} \notin \mathcal{L}(S_T(p))$ 对所有 $p \in L_{yz}$ 成立。

**第四步：不相交叶集计数导出矛盾。** 由第二步与第三步，以下三个叶集
$$
\bigsqcup_{p \in L_{yz}} \mathcal{L}(S_T(p)), \qquad L_{yz}, \qquad \{u_{\min}, v_{\min}\}
$$
是 $\mathcal{L}(T)$ 中两两不相交的子集，其基数分别为 $4 \times 2 = 8$、$4$ 与 $2$。由此得
$$
13 = |T| = |\mathcal{L}(T)| \ge 8 + 4 + 2 = 14,
$$
矛盾。命题 4.2 证毕。 $\square$

### 4.3 定理 1.1 与推论 1.2 的证明

**定理 1.1 的证明.** 直接复合给出上界 $L(M_\oplus) \le L(\mathrm{MAJ}_3)\,L(\mathrm{XOR}_2) = 5 \times 4 = 20$。设 $T$ 为计算 $M_\oplus$ 的最小标准公式，记 $s := L(M_\oplus)$。将 $M_\oplus$ 的任意一个变量赋为 $0$ 或 $1$，其所在的 $\mathrm{XOR}_2$ 退化为另一变量或其否定，所得函数与 $M_5$ NPN 等价，由命题 4.2 知其精确公式规模恒为 $14$；特别地 $s \ge 14$。取出现次数最多的变量 $x$，由平均原理 $c_T(x) \ge \lceil s/6 \rceil$。对 $x$ 应用引理 3.1(3) 得
$$
14 \le s - c_T(x) - \lceil c_T(x)/2 \rceil.
$$
若 $s \le 18$ 则 $c_T(x) \ge 3$，给出 $14 \le 18 - 3 - 2 = 13$，矛盾；若 $s = 19$ 则 $c_T(x) \ge \lceil 19/6 \rceil = 4$，给出 $14 \le 19 - 4 - 2 = 13$，矛盾。故 $L(M_\oplus) = 20$。

对任意 $m \ge 1$ 及实质依赖全部 $m$ 个变量的只读一次函数 $h_m$（满足 $L(h_m) = m$），由引理 3.2 立得 $L(G_m) = L(\mathrm{XOR}_2 \diamond h_m) = 4m$ 与 $L(H_{6m}) = L(M_\oplus \diamond h_m) = 20m = L(\mathrm{MAJ}_3)\,L(G_m)$。由文献 [5, 6, 7]，$\mathrm{Adv}^{\pm}(\mathrm{MAJ}_3)^2 = 4$、$\mathrm{Adv}^{\pm}(\mathrm{XOR}_2)^2 = 4$、$\mathrm{Adv}^{\pm}(h_m)^2 = m$，结合 (1.2) 得 $\mathrm{Adv}^{\pm}(H_{6m})^2 = 16m$ 与 $L(H_{6m}) / \mathrm{Adv}^{\pm}(H_{6m})^2 = 5/4$。 $\square$

**推论 1.2 的证明.** 在定理 1.1 中取 $m = 2$、$h_2 = \mathrm{AND}_2$。因 $\mathrm{IP}_4(x_1,x_2,x_3,x_4) = (x_1 \wedge x_2) \oplus (x_3 \wedge x_4) = (\mathrm{XOR}_2 \diamond \mathrm{AND}_2)(x_1,x_2,x_3,x_4)$，故 $H_{12} = \mathrm{MAJ}_3 \diamond \mathrm{IP}_4 = M_\oplus \diamond \mathrm{AND}_2$，立得 $L(H_{12}) = 20 \times 2 = 40 > 32 = \mathrm{Adv}^{\pm}(H_{12})^2$。

至于深度，由 $L(H_{12}) = 40$ 知任意计算 $H_{12}$ 的标准公式 $T$ 满足 $2^{d(T)} \ge |T| \ge 40 > 32 = 2^5$，故 $d(H_{12}) \ge 6$。另一方面，$(x_1 \wedge x_2) \vee (x_3 \wedge (x_1 \vee x_2))$（深度 3）、$(y \vee z) \wedge (\neg y \vee \neg z)$（深度 2）与 $u \wedge v$（深度 1）的直接复合给出 $d(H_{12}) \le 3 + 2 + 1 = 6$。因此 $d(H_{12}) = 6$，由 [2] 知 $D^{\mathrm{KW}}(H_{12}) = d(H_{12}) = 6$。 $\square$

## 5. 多数函数阶梯与 $J_6$ 的三叶子树刚性

下面转向定理 1.3 的证明。在第 5 至 7 节中，统一记 $X = (x_1, x_2, x_3)$、$Y = (y_1, y_2, y_3)$、$Z = (z_1, z_2, z_3)$ 为两两不相交的三元变量块，$a, b, p, q$ 为与 $Y, Z$ 不相交的单个变量。

### 5.1 阶梯精确值与单次出现下界

定义阶梯中间函数：
$$
\begin{aligned}
J_4(a, b, z_2, z_3) &:= \mathrm{MAJ}_3(a,\ b,\ z_2 \wedge z_3), \\
J_5(a, b, Z) &:= \mathrm{MAJ}_3(a,\ b,\ \mathrm{MAJ}_3(Z)), \\
J_6(a, p, q, Z) &:= \mathrm{MAJ}_3(a,\ p \wedge q,\ \mathrm{MAJ}_3(Z)), \\
J_6^d(a, p, q, Z) &:= \mathrm{MAJ}_3(a,\ p \vee q,\ \mathrm{MAJ}_3(Z)), \\
J_7^{\wedge\wedge}(x_2, x_3, y_2, y_3, Z) &:= \mathrm{MAJ}_3(x_2 \wedge x_3,\ y_2 \wedge y_3,\ \mathrm{MAJ}_3(Z)), \\
J_7^{\wedge\vee}(x_2, x_3, y_2, y_3, Z) &:= \mathrm{MAJ}_3(x_2 \wedge x_3,\ y_2 \vee y_3,\ \mathrm{MAJ}_3(Z)).
\end{aligned}
$$
由 $\mathrm{MAJ}_3^d = \mathrm{MAJ}_3$ 与 $\mathrm{AND}_2^d = \mathrm{OR}_2$，$J_6^d$ 确为 $J_6$ 的布尔对偶。

#### 引理 5.1（多数函数阶梯）
以下精确规模与结构下界成立：
1. $L(J_4) = L(J_4^d) = 6$。
2. $L(J_5) = 9$；且若标准公式 $T$ 计算 $J_5$ 并满足 $c_T(a) = 1$ 或 $c_T(b) = 1$，则 $|T| \ge 13$。
3. 对 $J_6$ 及其对偶 $J_6^d$：
   - (a) 若标准公式 $T$ 计算 $J_6$ 或 $J_6^d$ 且 $c_T(a) = 1$，则 $|T| \ge 15$；
   - (b) 若标准公式 $T$ 计算 $J_6$ 或 $J_6^d$ 且 $|T| \le 13$，则 $c_T(p) \ge 2$ 且 $c_T(q) \ge 2$；
   - (c) $L(J_6) = L(J_6^d) = 11$，且任意 11 叶公式 $T$ 必满足 $c_T(a) = c_T(p) = c_T(q) = 2$ 及 $\sum_{k=1}^3 c_T(z_k) = 5$。
4. $L(J_7^{\wedge\wedge}) = L(J_7^{\wedge\vee}) = 13$。

**证明.** (1) 公式 $((z_2 \wedge z_3) \wedge (a \vee b)) \vee (a \wedge b)$ 给出 $L(J_4) \le 6$。因 $z_2$ 实质相关，$c_T(z_2) \ge 1$，令 $z_2 := 1$ 消去全部 $z_2$-叶子得 $\mathrm{MAJ}_3(a,b,z_3)$（规模 5），故 $|T| \ge 1 + 5 = 6$。对偶即得 $L(J_4^d) = 6$。

(2) 将 $\mathrm{MAJ}_3(Z)$ 用 5 叶公式代入 $((a \vee b) \wedge \mathrm{MAJ}_3(Z)) \vee (a \wedge b)$ 得 $L(J_5) \le 9$。单次出现下界 $|T| \ge 1 + 2(1 + 5) = 13$ 由推论 3.4 立即给出。下证 $L(J_5) \ge 9$：反设最小公式 $T$ 满足 $|T| \le 8$。将任一 $z_k$ 赋 $0$ 或 $1$ 得 $J_4$ 或 $J_4^d$（规模 6）。若存在 $k$ 使 $c_T(z_k) \ge 2$，引理 3.1(3) 给出 $6 \le 8 - 2 - 1 = 5$，矛盾。故 $c_T(z_1) = c_T(z_2) = c_T(z_3) = 1$；但令 $a := 1, b := 0$ 将 $J_5$ 投影为 $\mathrm{MAJ}_3(Z)$，引理 2.3 要求 $\sum_{k=1}^3 c_T(z_k) \ge 5$，矛盾。故 $L(J_5) = 9$。

(3) 由布尔对偶仅证 $J_6$。(a) 由推论 3.4 立得 $|T| \ge 1 + 2(L(p \wedge q) + L(\mathrm{MAJ}_3(Z))) = 1 + 2(2 + 5) = 15$。(b) 反设 $|T| \le 13$ 且 $c_T(q) \le 1$；由实质依赖有 $c_T(q) = 1$ 且 $c_T(p) \ge 1$。令 $p := 1$ 消去全部 $p$-叶子得计算 $J_5(a, q, Z)$ 的公式 $T'$，满足 $|T'| \le 13 - 1 = 12$ 且 $c_{T'}(q) = 1$，与 (2) 矛盾；对称地 $c_T(p) \ge 2$。(c) 显式公式 $((a \vee (p \wedge q)) \wedge \mathrm{MAJ}_3(Z)) \vee (a \wedge (p \wedge q))$ 用 $1 + 2 + 5 + 1 + 2 = 11$ 片叶子，故 $L(J_6) \le 11$。若存在 $|T| \le 10$，由 (b) 知 $c_T(p) \ge 2$，令 $p := 1$ 得规模至多为 $10 - 2 = 8 < 9$ 的 $J_5$ 公式，与 (2) 矛盾。当 $|T| = 11$ 时，由 (a)(b) 得 $c_T(a), c_T(p), c_T(q) \ge 2$，由补集全赋值投影 $a := 1, p := 0, q := 0$ 及引理 2.3(1) 得 $\sum_{k=1}^3 c_T(z_k) \ge 5$，而 $2 + 2 + 2 + 5 = 11 = |T|$ 迫使每项取等。

(4) 对 $\star \in \{\wedge, \vee\}$，显式公式
$$
\bigl(((x_2 \wedge x_3) \vee (y_2 \star y_3)) \wedge \mathrm{MAJ}_3(Z)\bigr) \vee \bigl((x_2 \wedge x_3) \wedge (y_2 \star y_3)\bigr)
$$
使用 $(2 + 2) + 5 + (2 + 2) = 13$ 片叶子，故上界均为 $13$。反设 $|T| \le 12$ 计算 $J_7^{\wedge\wedge}$ 或 $J_7^{\wedge\vee}$。若 $\max\{c_T(x_2), c_T(x_3)\} \ge 2$，将出现次数较大者赋为 $1$ 消去至少 $2$ 叶，得规模至多 $10 < 11$ 的 $J_6$ 或 $J_6^d$ 公式，与 (3)(c) 矛盾；否则 $c_T(x_2) = c_T(x_3) = 1$，令 $x_2 := 1$ 得规模至多 $11$ 且 $c'(x_3) = 1$ 的 $J_6(x_3, y_2, y_3, Z)$ 或 $J_6^d(x_3, y_2, y_3, Z)$ 公式，与 (3)(a) 矛盾。 $\square$

### 5.2 最优 $J_6$ 公式的三叶子树刚性

#### 引理 5.2（最优 $J_6$ 与 $J_6^d$ 公式的三叶子树刚性）
设 $T$ 为计算 $J_6(a, p, q, Z)$ 或 $J_6^d(a, p, q, Z)$ 的任意 11 叶标准公式。则存在两个不可比位置 $w_1, w_2 \in \mathrm{Pos}(T)$，使得 $\mathcal{L}(T|_{w_1})$ 与 $\mathcal{L}(T|_{w_2})$ 将 $\mathcal{L}_T(\{a, p, q\})$ 划分为两棵两两不相交的三叶子树，每棵恰含 $a, p, q$ 的叶子各 $1$ 片（且不含任何 $Z$-叶子）。

**证明.** 由布尔对偶不妨设 $T$ 计算 $J_6$。由引理 5.1(3)(c)，$c_T(a) = c_T(p) = c_T(q) = 2$ 且 $|\mathcal{L}_T(Z)| = 5$。

考察单变量限制 $\rho_p := [p \mapsto 1]$，记 $T_q := \mathrm{restr}(T, \rho_p)$。因 $J_6|_{p=1} = J_5(a, q, Z)$，由引理 5.1(2) 与引理 2.6(3)（取 $D = \mathcal{L}_T(p)$）得
$$
9 = L(J_5) \le |T_q| \le |T| - c_T(p) = 11 - 2 = 9.
$$
故 $|T_q| = 9$，$T_q$ 为 $J_5(a, q, Z)$ 的最小公式，且 $\rho_p$ 关于 $\mathcal{L}_T(p)$ 紧：
$$
\mathrm{Surv}_{\rho_p}(T) = \mathcal{L}(T) \setminus \mathcal{L}_T(p). \tag{5.1}
$$

下面分析 9 叶最小公式 $T_q$ 中的两片 $a$-叶子 $q_{a,1}, q_{a,2}$。对 $J_5$ 令 $a := 0$ 或 $a := 1$ 分别得 $q \wedge \mathrm{MAJ}_3(Z)$ 与 $q \vee \mathrm{MAJ}_3(Z)$，由命题 3.6(3) 二者精确规模均为 $6$，且计算它们的任何公式都必须保留全部 $5$ 片 $Z$-叶子。由引理 3.1，$S_{T_q}(q_{a,1})$ 与 $S_{T_q}(q_{a,2})$ 不相交且不含 $a$。若 $\varepsilon_{T_q}(q_{a,1}) = \varepsilon_{T_q}(q_{a,2})$，引理 3.1(3) 给出 $6 \le 9 - 2 - 2 = 5$，矛盾。故两片 $a$-叶子在 $T_q$ 中吸收赋值相反；分别应用引理 3.1(3) 得 $6 + 2 + |S_{T_q}(q_{a,i})| \le 9$，迫使 $|S_{T_q}(q_{a,i})| = 1$（$i = 1, 2$）。进一步，单叶兄弟 $\mathrm{sib}(q_{a,i})$ 不属于 $Z$（否则令 $a := \varepsilon_{T_q}(q_{a,i})$ 后最多仅剩 $4$ 片 $Z$-叶子，与 $L(\mathrm{MAJ}_3(Z)) = 5$ 矛盾），也不属于 $\{a\}$（引理 3.1(1)）。于是 $q_{a,i}$ 与 $q_{q,i} := \mathrm{sib}(q_{a,i})$ 在 $T_q$ 中构成两个不相交的 $(a, q)$-樱桃门，记其父位置为 $\pi'_1, \pi'_2 \in \mathrm{Pos}(T_q)$（$i = 1, 2$）。

借起源映射 $\phi_{\rho_p}$ 将这两个父位置拉回原树 $T$：令 $u_i := \phi_{\rho_p}(\pi'_i) \in \mathrm{Pos}(T)$，并记 $\ell_{a,i} := \phi_{\rho_p}(q_{a,i}) \in \mathcal{L}_T(a)$、$\ell_{q,i} := \phi_{\rho_p}(q_{q,i}) \in \mathcal{L}_T(q)$。由引理 2.6(1)，$\ell_{a,i}, \ell_{q,i} \in \mathcal{L}(T|_{u_i})$，且 $\mathrm{restr}(T|_{u_i}, \rho_p) = T_q|_{\pi'_i}$ 仅含两片叶子 $q_{a,i}, q_{q,i}$。任取 $r \in \mathcal{L}(T|_{u_i}) \setminus \mathcal{L}_T(p)$，由 (5.1) 知 $r \in \mathrm{Surv}_{\rho_p}(T)$，记 $r = \phi_{\rho_p}(q_r)$（$q_r \in \mathcal{L}(T_q)$）；因为 $u_i = \phi_{\rho_p}(\pi'_i) \preceq \phi_{\rho_p}(q_r)$，由引理 2.6(1) 的前缀反射性得 $\pi'_i \preceq q_r$，故 $q_r \in \{q_{a,i}, q_{q,i}\}$ 从而 $r \in \{\ell_{a,i}, \ell_{q,i}\}$。由此建立精确包含关系
$$
\{\ell_{a,i}, \ell_{q,i}\} \subseteq \mathcal{L}(T|_{u_i}) \subseteq \{\ell_{a,i}, \ell_{q,i}\} \cup \mathcal{L}_T(p) \qquad (i = 1, 2). \tag{5.2}
$$

对称地，对 $\rho_q := [q \mapsto 1]$ 重复上述论证，得位置 $v_1, v_2 \in \mathrm{Pos}(T)$ 及同一对 $a$-叶子 $\ell_{a,1}, \ell_{a,2}$ 与两片 $p$-叶子 $\ell_{p,1}, \ell_{p,2}$ 的一一配对，满足
$$
\{\ell_{a,i}, \ell_{p,i}\} \subseteq \mathcal{L}(T|_{v_i}) \subseteq \{\ell_{a,i}, \ell_{p,i}\} \cup \mathcal{L}_T(q) \qquad (i = 1, 2). \tag{5.3}
$$

对每个 $i \in \{1, 2\}$，位置 $u_i$ 与 $v_i$ 拥有公共后代 $\ell_{a,i}$，故在前缀序 $\preceq$ 下必可比。令 $w_i \in \{u_i, v_i\}$ 为二者中较短的前缀（即 $w_i \preceq u_i$ 且 $w_i \preceq v_i$）。则 $T|_{w_i}$ 同时包含 $T|_{u_i}$ 与 $T|_{v_i}$，因而
$$
\{\ell_{a,i}, \ell_{p,i}, \ell_{q,i}\} \subseteq \mathcal{L}(T|_{w_i}).
$$
同时，因 $w_i \in \{u_i, v_i\}$，(5.2) 与 (5.3) 保证 $\mathcal{L}(T|_{w_i}) \subseteq \mathcal{L}_T(\{a, p, q\})$ 且 $\mathcal{L}(T|_{w_i}) \cap \mathcal{L}_T(a) = \{\ell_{a,i}\}$。由于 $\ell_{a,1} \neq \ell_{a,2}$，既不可能 $w_1 \preceq w_2$ 也不可能 $w_2 \preceq w_1$，故 $w_1 \perp w_2$。于是 $\mathcal{L}(T|_{w_1})$ 与 $\mathcal{L}(T|_{w_2})$ 是 6 元集 $\mathcal{L}_T(\{a, p, q\})$ 中两个不相交且大小均至少为 3 的子集，迫使 $|\mathcal{L}(T|_{w_1})| = |\mathcal{L}(T|_{w_2})| = 3$ 且 $\mathcal{L}(T|_{w_i}) = \{\ell_{a,i}, \ell_{p,i}, \ell_{q,i}\}$（$i = 1, 2$）。 $\square$

## 6. $K_7$ 与 $F_8$ 的精确规模

定义 7 变量与 8 变量函数：
$$
\begin{aligned}
K_7(a, Y, Z) &:= \mathrm{MAJ}_3\bigl(a,\ \mathrm{MAJ}_3(Y),\ \mathrm{MAJ}_3(Z)\bigr), \\
F_8(x_2, x_3, Y, Z) &:= \mathrm{MAJ}_3\bigl(x_2 \wedge x_3,\ \mathrm{MAJ}_3(Y),\ \mathrm{MAJ}_3(Z)\bigr), \\
F_8^d(x_2, x_3, Y, Z) &:= \mathrm{MAJ}_3\bigl(x_2 \vee x_3,\ \mathrm{MAJ}_3(Y),\ \mathrm{MAJ}_3(Z)\bigr).
\end{aligned}
$$

### 6.1 $K_7$ 的单次出现下界与精确规模

#### 引理 6.1（$K_7$ 的单次出现下界）
设 $T$ 为任意计算 $K_7(a, Y, Z)$ 的标准公式。
1. 若 $c_T(a) = 1$，则 $|T| \ge 21$。
2. 若对某个 $i \in \{1, 2, 3\}$ 有 $c_T(y_i) = 1$，则 $|T| \ge 17$ 且 $\sum_{k=1}^3 c_T(z_k) \ge 10$。对称地，若对某个 $k \in \{1, 2, 3\}$ 有 $c_T(z_k) = 1$，则 $|T| \ge 17$ 且 $\sum_{i=1}^3 c_T(y_i) \ge 10$。

**证明.** (1) 由推论 3.4 及 $L(\mathrm{MAJ}_3) = 5$ 立得 $|T| \ge 1 + 2(5 + 5) = 21$。

(2) 由对称性设 $c_T(y_1) = 1$。赋值 $(a, y_2, y_3, z_1, z_2, z_3) = (0, 1, 0, 1, 1, 0)$ 见证 $K_7(y_1 = 0) = 0 < 1 = K_7(y_1 = 1)$，故引理 3.3 将 $T$ 拆分为唯一 $y_1$-叶子与两族互不相交的旁支子树 $\{G_k\}_{k \in I_\wedge}$、$\{G_k\}_{k \in I_\vee}$，其合取与析取分别记为 $\alpha$ 与 $\beta$。

考察 $\alpha(a, y_2, y_3, Z)$ 在三个不相交变量块 $\{a\}$、$\{y_2, y_3\}$ 与 $Z$ 上的截面：
- 固定 $(y_2, y_3) := (1, 0)$（于是 $\mathrm{MAJ}_3(0,1,0) = 0$ 而 $\mathrm{MAJ}_3(1,1,0) = 1$）。再令 $a := 0$ 时，所有满足 $\mathrm{MAJ}_3(Z) = 1$ 的 $Z$ 均落于 $D$（故 $\alpha = 1$），所有满足 $\mathrm{MAJ}_3(Z) = 0$ 的 $Z$ 均落于 $Z_1$（故 $\alpha = 0$），因此 $\alpha(0, 1, 0, Z) = \mathrm{MAJ}_3(Z)$，需要至少 $5$ 片 $Z$-叶子；而令 $Z := (0, 0, 0)$ 时，$a = 1$ 落于 $D$ 且 $a = 0$ 落于 $Z_1$，故 $\alpha(a, 1, 0, 000) = a$，需要至少 $1$ 片 $a$-叶子。
- 固定 $a := 1$ 与 $Z := (0, 0, 0)$。此时 $(y_2, y_3) = (0, 0)$ 落于 $Z_1$（因 $K_7(1, (1,0,0), 000) = 0$），故 $\alpha(1, 0, 0, 000) = 0$，而 $(y_2, y_3) = (1, 0)$ 与 $(0, 1)$ 均落于 $D$，故 $\alpha(1, 1, 0, 000) = \alpha(1, 0, 1, 000) = 1$。因此 $\alpha(1, y_2, y_3, 000)$ 实质依赖 $y_2$ 与 $y_3$ 两者，需要至少 $2$ 片 $\{y_2, y_3\}$-叶子。

将引理 2.3 用于 $\{G_k\}_{k \in I_\wedge}$ 的合取公式，得 $\wedge$-旁支子树族至少含 $5$ 片 $Z$-叶子、$1$ 片 $a$-叶子及 $2$ 片 $\{y_2, y_3\}$-叶子，总规模 $\sum_{k \in I_\wedge} |G_k| \ge 8$。

对偶地考察 $\beta(a, y_2, y_3, Z)$：
- 固定 $(y_2, y_3) := (1, 0)$ 与 $a := 1$，得 $\beta(1, 1, 0, Z) = \mathrm{MAJ}_3(Z)$（分别用 $O_0$ 与 $D$），需至少 $5$ 片 $Z$-叶子；固定 $(y_2, y_3) := (1, 0)$ 与 $Z := (1, 1, 1)$，得 $\beta(a, 1, 0, 111) = a$，需至少 $1$ 片 $a$-叶子。
- 固定 $a := 0$ 与 $Z := (1, 1, 1)$，$(y_2, y_3) = (1, 1)$ 落于 $O_0$（$\beta = 1$）而 $(1, 0)$ 与 $(0, 1)$ 落于 $D$（$\beta = 0$），故实质依赖 $y_2, y_3$ 两者，需至少 $2$ 片 $\{y_2, y_3\}$-叶子。

于是 $\vee$-旁支子树族至少含 $5$ 片 $Z$-叶子且 $\sum_{k \in I_\vee} |G_k| \ge 8$。因两旁支子树族不相交，得 $|T| \ge 1 + 8 + 8 = 17$ 且 $\sum_{k=1}^3 c_T(z_k) \ge 5 + 5 = 10$。 $\square$

#### 命题 6.2（$K_7$ 的精确规模）
$L(K_7) = 17$。

**证明.** 显式公式 $(\mathrm{MAJ}_3(Y) \wedge (a \vee \mathrm{MAJ}_3(Z))) \vee (a \wedge \mathrm{MAJ}_3(Z))$ 用 $5 + (1 + 5) + (1 + 5) = 17$ 片叶子计算 $K_7$，故 $L(K_7) \le 17$。

反设 $L(K_7) \le 16$，取计算 $K_7$ 的最小标准公式 $T$，记 $s := |T| \le 16$。全部变量实质相关，由引理 6.1 与 $s \le 16$ 迫使 $c_T(a) \ge 2$ 且对所有 $v \in Y \cup Z$ 有 $c_T(v) \ge 2$。将任一 $v \in Y \cup Z$ 赋 $0$ 或 $1$ 得 $J_6$ 或 $J_6^d$，由引理 5.1(3)(c) 其精确规模为 $11$；故无 $v \in Y \cup Z$ 满足 $c_T(v) \ge 4$（否则引理 3.1(3) 给出 $11 \le s - 4 - 2 \le 10$，矛盾）。由此对所有 $v \in Y \cup Z$ 均有 $c_T(v) \in \{2, 3\}$。

先确立一个对任意 $(2,2,2)$ 块普遍成立的断言：

**断言 1.** 若 $s \le 16$ 且 $c_T(z_1) = c_T(z_2) = c_T(z_3) = 2$，则每片 $p \in \mathcal{L}_T(Z)$ 满足 $\mathcal{L}(S_T(p)) \cap \mathcal{L}_T(Z) = \varnothing$，从而 6 棵兄弟子树 $\{S_T(p) : p \in \mathcal{L}_T(Z)\}$ 两两不相交。

*断言 1 的证明.* 不妨设 $p \in \mathcal{L}_T(z_1)$。由引理 3.1(1)，$S_T(p)$ 不含 $z_1$-叶子。若 $S_T(p)$ 含 $z_2$-叶子（或对称地含 $z_3$-叶子），则令 $z_1 := \varepsilon_T(p)$ 消去 2 片 $z_1$-叶子与整棵 $S_T(p)$，得计算 $J_6(a, z_2, z_3, Y)$ 或 $J_6^d(a, z_2, z_3, Y)$ 的公式 $T'$，满足 $|T'| \le s - 2 - 1 \le 13$ 且 $c_{T'}(z_2) \le 2 - 1 = 1$，与引理 5.1(3)(b) 矛盾。不相交性由引理 3.5 立得。 $\square$

**排除 $s \le 15$。** 若 $s \le 15$，则无 $v \in Y \cup Z$ 满足 $c_T(v) = 3$（否则引理 3.1(3) 给出 $11 \le 15 - 3 - 2 = 10$，矛盾）。于是 $Y$ 与 $Z$ 均为 $(2,2,2)$ 且 $c_T(a) = s - 12 \in \{2, 3\}$。由断言 1，6 棵非空兄弟子树 $\{S_T(p) : p \in \mathcal{L}_T(Z)\}$ 两两不相交且不含 $Z$。因 $c_T(a) \le 3$，其中至少 $6 - 3 = 3$ 棵不含 $a$-叶子，从而每棵必至少含 $1$ 片 $Y$-叶子。由抽屉原理，这至少 3 片 $Z$-叶子中必有至少 2 片具有相同的吸收赋值 $\varepsilon^* \in \{0,1\}$。令 $z_1 = z_2 = z_3 := \varepsilon^*$ 且 $a := 1 - \varepsilon^*$，则 $K_7$ 退化为 $\mathrm{MAJ}_3(Y)$，同时消去全部 $Z$-叶子、全部 $a$-叶子及上述至少 2 棵不相交兄弟子树（至少消去 2 片 $Y$-叶子），所得计算 $\mathrm{MAJ}_3(Y)$ 的残余公式至多剩 $6 - 2 = 4 < 5 = L(\mathrm{MAJ}_3)$ 片叶子，矛盾。

**锁定 $s = 16$ 的四种形态。** 因此必有 $s = 16$。由 $c_T(a) \ge 2$ 与 $Y \cup Z$ 中 6 个变量次数均属于 $\{2,3\}$，有 $c_T(a) \in \{2, 3, 4\}$。在 $Y, Z$ 互换及块内变量重排的对称下，仅存四种形态：
$$
\begin{aligned}
\text{形态 I：} &\quad c_T(a) = 4,\quad Y = (2,2,2),\quad Z = (2,2,2); \\
\text{形态 II：} &\quad c_T(a) = 3,\quad Y = (2,2,3),\quad Z = (2,2,2); \\
\text{形态 III：} &\quad c_T(a) = 2,\quad Y = (2,3,3),\quad Z = (2,2,2); \\
\text{形态 IV：} &\quad c_T(a) = 2,\quad Y = (2,2,3),\quad Z = (2,2,3).
\end{aligned}
$$
下面逐一排除。

**情形 1：形态 I（$c_T(a) = 4, Y = Z = (2,2,2)$）。** 令 $a := 0$ 或 $a := 1$ 分别得 $\mathrm{MAJ}_3(Y) \wedge \mathrm{MAJ}_3(Z)$ 与 $\mathrm{MAJ}_3(Y) \vee \mathrm{MAJ}_3(Z)$，由命题 3.6(3) 二者精确规模均为 $10$，且任何计算公式必保留至少 $5$ 片 $Y$-叶子与 $5$ 片 $Z$-叶子。若至少 $3$ 片 $a$-叶子同向吸收于 $\varepsilon$，引理 3.1(3) 给出 $10 \le 16 - 4 - 3 = 9$，矛盾。故 $a$ 恰有 $2$ 片吸收于 $0$、$2$ 片吸收于 $1$。对 $\varepsilon = 0, 1$ 分别应用引理 3.1(3) 得 $10 + 4 + \sum_{p \in A_\varepsilon} |S_T(p)| \le 16$，迫使全部 4 片 $a$-叶子的兄弟均为单叶；且因 $6 - 5 = 1$，每个方向上被消去的 2 片单叶兄弟必为 $1$ 片 $Y$-叶子与 $1$ 片 $Z$-叶子。于是 4 片 $a$-叶子组成 4 个不相交的樱桃门：两个 $(a, Y)$-樱桃门 $C_1, C_2$ 与两个 $(a, Z)$-樱桃门 $C_3, C_4$。

考察断言 1 给出的 6 棵两两不相交且不含 $Z$ 的兄弟子树 $\{S_T(p) : p \in \mathcal{L}_T(Z)\}$。其中两棵正是 $C_3, C_4$ 中的两片单叶 $a$。对其余 4 片 $p \in \mathcal{L}_T(Z)$，断言每棵 $S_T(p)$ 均含 $Y$-叶子：若 $S_T(p)$ 不含 $a$-叶子，因非空且不含 $Z$ 必含 $Y$-叶子；若 $S_T(p)$ 含某片 $a$-叶子 $p_a$，因与 $C_3, C_4$ 不相交故 $p_a$ 必属于 $C_1$ 或 $C_2$，又因 $\mathrm{sib}(p_a) \in \mathcal{L}_T(Y)$ 而 $\mathrm{sib}(p)$ 为 $S_T(p)$ 之根，故 $\mathcal{L}(S_T(p)) \neq \{p_a\}$，从而 $S_T(p)$ 真包含 $p_a$，必整棵包含 $C_1$ 或 $C_2$，因而含 $Y$-叶子。抽屉原理给出这 4 片 $Z$-叶子中至少 2 片具相同吸收赋值 $\varepsilon^*$，令 $z_1 = z_2 = z_3 := \varepsilon^*$ 且 $a := 1 - \varepsilon^*$ 得规模至多 $6 - 2 = 4 < 5$ 的 $\mathrm{MAJ}_3(Y)$ 公式，矛盾。

**情形 2：形态 II 与形态 III（$Z = (2,2,2)$ 且存在 $v \in Y$ 使 $c_T(v) = 3$）。** 取满足 $c_T(v) = 3$ 的 $v \in Y$ 及其多数吸收赋值 $\varepsilon_v$，令 $\rho := [v \mapsto \varepsilon_v]$，记 $T' := \mathrm{restr}(T, \rho)$（计算 $J_6$ 或 $J_6^d$，其中 $Y \setminus \{v\}$ 为二元块、$Z$ 为多数块）。由引理 3.1(3)，
$$
11 = L(J_6) \le |T'| \le 16 - 3 - |A_{\varepsilon_v}| \le 11.
$$
故 $|T'| = 11$，$|A_{\varepsilon_v}| = 2$，两片多数吸收 $v$-叶子 $p_{v,1}, p_{v,2}$ 各有单叶亲兄弟 $s_{v,1}, s_{v,2}$，且 $\rho$ 关于删除集 $E_v = \mathcal{L}_T(v) \cup \{s_{v,1}, s_{v,2}\}$ 紧。

由引理 5.1(3)(c)，$T'$ 恰保留 $5$ 片 $Z$-叶子。因原树有 $6$ 片 $Z$-叶子，故 $s_{v,1}, s_{v,2}$ 中恰有一片属 $\mathcal{L}_T(Z)$（不妨记为 $s_{v,1} = \ell_z^*$，在 $T$ 中构成樱桃门 $C^* = \{p_{v,1}, \ell_z^*\}$），其余 $5$ 片 $Z$-叶子全部存活于 $T'$。由引理 5.2，$T'$ 的 $6$ 片非 $Z$-叶子被两棵两两不相交、不含 $Z$ 的三叶子树 $T'|_{w_1}$ 与 $T'|_{w_2}$ 划分。

统计这 5 片存活 $Z$-叶子在 $\rho$ 下被暴露的数量：
- **下界（至少 3 片被暴露）**：设存活 $Z$-叶子 $p = \phi_\rho(q) \in \mathrm{Surv}_\rho(T) \cap \mathcal{L}_T(Z)$ **未暴露**。由引理 2.6(4)，其在 $T'$ 中的兄弟子树 $S_{T'}(q)$ 满足 $\phi_\rho(\mathcal{L}(S_{T'}(q))) \subseteq \mathcal{L}(S_T(p))$，由断言 1 不含任何 $Z$-叶子，故 $\mathcal{L}(S_{T'}(q))$ 是 $\mathcal{L}(T'|_{w_1}) \sqcup \mathcal{L}(T'|_{w_2})$ 的非空子集。任取 $q' \in \mathcal{L}(S_{T'}(q)) \cap \mathcal{L}(T'|_{w_i})$（$i \in \{1, 2\}$），则 $\mathrm{sib}(q)$ 与 $w_i$ 有公共后代 $q'$ 而可比。不可能有 $w_i \prec \mathrm{sib}(q)$：写出 $q = \pi' d$（$\mathrm{sib}(q) = \pi'\bar{d}$），则 $w_i \preceq \pi' \prec q$ 推出 $q \in \mathcal{L}(T'|_{w_i})$，与 $T'|_{w_i}$ 不含 $Z$-叶子矛盾。因此 $\mathrm{sib}(q) \preceq w_i$，即 $\mathcal{L}(T'|_{w_i}) \subseteq \mathcal{L}(S_{T'}(q))$。因为不同 $Z$-叶子的原兄弟子树 $S_T(p)$ 两两不相交（断言 1），不同未暴露存活 $Z$-叶子的 $S_{T'}(q)$ 亦两两不相交；而仅有两棵三叶子树 $T'|_{w_1}, T'|_{w_2}$，故至多 2 片存活 $Z$-叶子未暴露，至少 $5 - 2 = 3$ 片被暴露。
- **上界（至多 2 片被暴露）**：由引理 2.7，被暴露存活 $Z$-叶子的原兄弟子树 $\{S_T(p) : p \in \mathrm{Exp}_\rho(T) \cap \mathcal{L}_T(Z)\}$ 两两不相交，且每棵至少含 $1$ 片 $v$-叶子。但 $p_{v,1}$ 不可能落入任何存活 $Z$-叶子 $p$ 的 $S_T(p)$ 中：若 $\mathcal{L}(S_T(p)) = \{p_{v,1}\}$ 则 $p = \mathrm{sib}(p_{v,1}) = \ell_z^*$ 未存活；若 $|S_T(p)| \ge 2$ 且 $p_{v,1} \in \mathcal{L}(S_T(p))$，则 $S_T(p)$ 必包含樱桃门 $C^* = \{p_{v,1}, \ell_z^*\}$ 从而含 $\ell_z^* \in \mathcal{L}_T(Z)$，与断言 1 矛盾。于是仅有其余 $2$ 片 $v$-叶子可用，故 $|\mathrm{Exp}_\rho(T) \cap \mathcal{L}_T(Z)| \le 2$，与 $\ge 3$ 矛盾。

**情形 3：形态 IV（$c_T(a) = 2, Y = (2,2,3), Z = (2,2,3)$）。** 不妨设 $c_T(y_3) = c_T(z_3) = 3$，$c_T(y_1) = c_T(y_2) = c_T(z_1) = c_T(z_2) = 2$。取 $y_3$ 的多数吸收赋值 $\varepsilon_{y_3}$，令 $\rho := [y_3 \mapsto \varepsilon_{y_3}]$。同情形 2，引理 3.1(3) 给出计算 $J_6(a, y_1, y_2, Z)$ 或 $J_6^d(a, y_1, y_2, Z)$ 的 11 叶紧公式 $T' := \mathrm{restr}(T, \rho)$，删除集为 $E_{y_3} = \mathcal{L}_T(y_3) \cup \{s_{y_3,1}, s_{y_3,2}\}$。

由引理 5.1(3)(c)，$T'$ 中 $a, y_1, y_2$ 各保留 $2$ 片、$Z$ 保留 $5$ 片，故 $\{a, y_1, y_2\}$ 全部 6 片叶子存活于 $T'$，而 $s_{y_3,1}, s_{y_3,2}$ 全属 $\mathcal{L}_T(Z)$。由引理 5.2，$T'$ 中 $\{a, y_1, y_2\}$ 的 6 片叶子划分为两棵不相交、不含 $Z$ 的三叶子树 $T'|_{w_1}, T'|_{w_2}$；特别地，$T'$ 中不存在任何连接 $\{y_1, y_2\}$ 与 $Z$ 的樱桃门。

对称地考察 $z_3$，其两片多数吸收叶子 $p_{z_3,1}, p_{z_3,2}$ 的单叶兄弟 $s_{z_3,1}, s_{z_3,2}$ 全属 $\mathcal{L}_T(Y)$。断言二者必全属 $\mathcal{L}_T(y_3)$：若某个 $s_{z_3,j} \in \mathcal{L}_T(\{y_1, y_2\})$，则樱桃门 $\{p_{z_3,j}, s_{z_3,j}\}$ 的两片叶子都不属于 $E_{y_3}$（$s_{z_3,j}$ 存活于 $T'$，而 $p_{z_3,j}$ 唯一亲兄弟为 $s_{z_3,j} \notin \mathcal{L}_T(y_3)$ 故不可能是 $s_{y_3,1}$ 或 $s_{y_3,2}$）；由引理 2.6(5)，该樱桃门将在 $T'$ 中保留为 $(\{y_1, y_2\}, Z)$-樱桃门，矛盾！故 $s_{z_3,1}, s_{z_3,2} \in \mathcal{L}_T(y_3)$；对称地 $s_{y_3,1}, s_{y_3,2} \in \mathcal{L}_T(z_3)$。由此在 $T'$ 中，$\{z_1, z_2\}$ 全部 4 片叶子存活，$z_3$ 恰剩 $1$ 片存活叶子 $q_{z_3}$。

现统计限制 $\rho = [y_3 \mapsto \varepsilon_{y_3}]$ 下的暴露存活叶子总数（引理 2.7 上限为 $c_T(y_3) = 3$）：
- **来自 $\mathcal{L}_T(\{a, y_1, y_2\})$ 至少 2 片**：每棵三叶子二叉树 $T'|_{w_i}$（$i \in \{1, 2\}$）内部必含一个樱桃门 $\{q'_i, q''_i\}$，其两片叶子对应 $\{a, y_1, y_2\}$ 中两个不同变量，故至少一片（不妨设 $q'_i$）属于 $\{y_1, y_2\}$（设为 $y_1$），另一片 $q''_i$ 属于 $\{a, y_2\}$。记其起源为 $p'_i = \phi_\rho(q'_i)$、$p''_i = \phi_\rho(q''_i)$。断言 $\{p'_i, p''_i\}$ 在原树 $T$ 中**不可能是樱桃门**：否则在 $T$ 中令 $y_1 := \varepsilon_T(p'_i)$ 消去 2 片 $y_1$-叶子及单叶兄弟 $p''_i$，得计算 $J_6(a, y_2, y_3, Z)$ 或 $J_6^d(a, y_2, y_3, Z)$ 的公式，规模至多 $16 - 3 = 13$，且要么 $c'(a) = 1$（违反引理 5.1(3)(a)），要么 $c'(y_2) = 1$（违反引理 5.1(3)(b)）。由引理 2.6(5)，$p'_i, p''_i$ 中至少有一片落于 $\mathrm{Exp}_\rho(T)$。因 $T'|_{w_1}$ 与 $T'|_{w_2}$ 不相交，得 $|\mathrm{Exp}_\rho(T) \cap \mathcal{L}_T(\{a, y_1, y_2\})| \ge 2$。
- **来自 $\mathcal{L}_T(\{z_1, z_2\})$ 至少 3 片**：设存活叶子 $p = \phi_\rho(q) \in \mathrm{Surv}_\rho(T) \cap \mathcal{L}_T(\{z_1, z_2\})$ **未暴露**（不妨设 $p \in \mathcal{L}_T(z_1)$）。首先，$S_T(p)$ 不含 $z_1$（引理 3.1(1)）也不含 $z_2$（否则令 $z_1 := \varepsilon_T(p)$ 消去至少 3 叶得规模 $\le 13$ 且 $c'(z_2) \le 1$ 的 $J_6/J_6^d$，违反引理 5.1(3)(b)）；由引理 2.6(4)，$S_{T'}(q)$ 不含 $\{z_1, z_2\}$-叶子。其次，$S_{T'}(q)$ 不可能与任一 $T'|_{w_i}$ 相交：如情形 2 所示，由 $q \notin \mathcal{L}(T'|_{w_i})$，一旦相交即迫使 $\mathcal{L}(T'|_{w_i}) \subseteq \mathcal{L}(S_{T'}(q))$，从而 $\phi_\rho(\mathcal{L}(T'|_{w_i})) \subseteq \mathcal{L}(S_T(p))$，这表明 $S_T(p)$ 至少有 3 片叶子且含一片 $a$-叶子！此时在 $T$ 中令 $z_1 := \varepsilon_T(p)$ 消去 2 片 $z_1$-叶子及整棵 $S_T(p)$，得规模至多 $16 - 2 - 3 = 11$ 且 $c'(a) \le 1$ 的 $J_6/J_6^d$ 公式，违反引理 5.1(3)(a)。因此 $\mathcal{L}(S_{T'}(q))$ 只能由唯一的存活 $z_3$-叶子 $q_{z_3}$ 组成，即 $\mathrm{sib}(q) = q_{z_3}$、$q = \mathrm{sib}(q_{z_3})$。故 4 片存活 $\{z_1, z_2\}$-叶子中至多 $1$ 片未暴露，至少 $3$ 片被暴露。

两组变量不相交，故 $|\mathrm{Exp}_\rho(T)| \ge 2 + 3 = 5 > 3 = c_T(y_3)$，与引理 2.7 矛盾。命题 6.2 证毕。 $\square$

### 6.2 $F_8$ 与 $F_8^d$ 的精确规模及吸收方向刚性

#### 命题 6.3（$F_8$ 与 $F_8^d$ 的精确规模及吸收方向刚性）
有 $L(F_8) = L(F_8^d) = 19$。进一步：
1. 若任意标准公式 $T$ 计算 $F_8$ 或 $F_8^d$ 且 $c_T(x_2) = 1$ 或 $c_T(x_3) = 1$，则 $|T| \ge 22$；
2. 任意计算 $F_8$（相应地，$F_8^d$）的 19 叶标准公式 $T$ 必满足 $c_T(x_2) = c_T(x_3) = 2$，且 $\mathcal{L}_T(\{x_2, x_3\})$ 中全部 4 片叶子的吸收赋值全为 $0$（相应地，全为 $1$）。

**证明.** 由布尔对偶（将每片叶子的吸收赋值精确翻转），仅需证明 $F_8$ 情形。

显式公式 $(\mathrm{MAJ}_3(Y) \wedge (\mathrm{MAJ}_3(Z) \vee (x_2 \wedge x_3))) \vee (\mathrm{MAJ}_3(Z) \wedge (x_2 \wedge x_3))$ 用 $5 + (5 + 2) + (5 + 2) = 19$ 片叶子计算 $F_8$，故 $L(F_8) \le 19$。

对 (1)，设 $T$ 计算 $F_8$ 且 $c_T(x_2) = 1$（$c_T(x_3) = 1$ 对称）。因 $x_3$ 实质相关，$c_T(x_3) \ge 1$。令 $x_3 := 1$ 消去全部 $x_3$-叶子，得计算 $K_7(x_2, Y, Z)$ 的公式 $T'$ 且 $c_{T'}(x_2) = 1$。由引理 6.1(1) 知 $|T'| \ge 21$，故 $|T| \ge 1 + 21 = 22$。

现设 $T$ 计算 $F_8$ 且 $|T| \le 19$。由 (1) 知 $c_T(x_2) \ge 2$ 且 $c_T(x_3) \ge 2$。令 $x_2 := 1$ 得计算 $K_7(x_3, Y, Z)$ 的公式，由命题 6.2 其规模至少为 $17$，故 $|T| \ge c_T(x_2) + 17 \ge 19$，证得 $L(F_8) = 19$。

最后设 $|T| = 19$（故 $T$ 为最小公式）。由 $c_T(x_i) + 17 \le 19$ 与 $c_T(x_i) \ge 2$（$i \in \{2, 3\}$）得 $c_T(x_2) = c_T(x_3) = 2$。若存在某片 $p \in \mathcal{L}_T(x_i)$ 满足 $\varepsilon_T(p) = 1$，则对 $x_i := 1$ 应用引理 3.1(3) 得 $17 = L(K_7) \le 19 - 2 - 1 = 16$，矛盾。故全部 4 片 $\{x_2, x_3\}$-叶子的吸收赋值全为 $0$。 $\square$

## 7. $\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3$ 的精确规模与 $25/16$ 超谱放大

本节完成定理 1.3 的证明。记 $R(X, Y, Z) := \mathrm{MAJ}_3(\mathrm{MAJ}_3(X), \mathrm{MAJ}_3(Y), \mathrm{MAJ}_3(Z))$（9 变量）。

**定理 1.3 的证明.** 直接复合给出上界 $L(R) \le L(\mathrm{MAJ}_3)^2 = 25$。设 $T$ 为计算 $R$ 的最小标准公式，记 $s := |T|$。将 $R$ 的任意一个变量赋为 $0$ 或 $1$，其所在块退化为二元与或二元或，得 $F_8$ 或 $F_8^d$，由命题 6.3 知其精确规模为 $19$；特别地 $s \ge 19$。

**第一步：排除 $s \le 23$ 并锁定 $s = 24$ 的三种块分布。** 若 $s \le 23$，取出现次数最多的变量 $v$，则 $c_T(v) \ge \lceil 19/9 \rceil = 3$，引理 3.1(3) 给出 $19 \le s - 3 - 2 \le 18$，矛盾。故 $s \ge 24$。

反设 $s = 24$。首先无变量满足 $c_T(v) \ge 4$（否则引理 3.1(3) 给出 $19 \le 24 - 4 - 2 = 18$，矛盾）。其次亦无变量满足 $c_T(v) = 1$：若 $c_T(x_1) = 1$，则其余 8 变量次数均至多为 $3$，故 $Y \cup Z$ 的 6 个变量至多占 $18$ 叶，从而 $c_T(x_2) + c_T(x_3) \ge 24 - 1 - 18 = 5$；令 $x_2 := 0$ 且 $x_3 := 1$ 将 $R$ 化为 $K_7(x_1, Y, Z)$ 并消去全部 $x_2, x_3$-叶子，得规模至多 $24 - 5 = 19$ 且 $c_{T'}(x_1) = 1$ 的公式 $T'$，与引理 6.1(1) 的下界 $21$ 矛盾。

由此全部 9 个变量均满足 $c_T(v) \in \{2, 3\}$；因总和为 $24$，恰有 $6$ 个变量次数为 $3$、$3$ 个变量次数为 $2$（且每块叶数至多为 $9$）。在三块置换与块内变量重排的对称下，仅存三种块分布：
$$
\begin{aligned}
\text{分布 I：}   &\quad X = (3,3,3),\quad Y = (3,3,3),\quad Z = (2,2,2); \\
\text{分布 II：}  &\quad X = (3,3,3),\quad Y = (2,3,3),\quad Z = (2,2,3); \\
\text{分布 III：} &\quad X = (2,3,3),\quad Y = (2,3,3),\quad Z = (2,3,3).
\end{aligned}
$$

此外，对**任意**满足 $c_T(v) = 3$ 的变量 $v$，取其多数吸收赋值 $\varepsilon_v \in \{0,1\}$，令 $T'_v := \mathrm{restr}(T, [v \mapsto \varepsilon_v])$（计算 $F_8$ 当 $\varepsilon_v = 0$，或 $F_8^d$ 当 $\varepsilon_v = 1$）。引理 3.1(3) 给出
$$
19 = L(F_8) \le |T'_v| \le 24 - 3 - |A_{\varepsilon_v}| \le 19.
$$
因此：
1. $v$ 恰有 $2$ 片多数吸收叶子（吸收于 $\varepsilon_v$）与 $1$ 片少数吸收叶子 $v_{\min}$（吸收于 $1 - \varepsilon_v$）；
2. 两片多数吸收叶子各有单叶亲兄弟 $s_{v,1}, s_{v,2}$，且限制 $[v \mapsto \varepsilon_v]$ 关于 5 叶删除集 $E_v := \mathcal{L}_T(v) \cup \{s_{v,1}, s_{v,2}\}$ 紧；
3. 由命题 6.3(2)，在 19 叶公式 $T'_v$ 中，$v$ 的两个同块伙伴各剩 $2$ 片叶子，且这 $4$ 片存活叶子的吸收赋值全等于 $\varepsilon_v$。

**第二步：排除分布 II 与分布 III（含 $(2,3,3)$ 块）。** 设某块（不妨为 $X = (u, v, w)$）满足 $c_T(u) = c_T(v) = 3$、$c_T(w) = 2$。在紧的 19 叶公式 $T'_u = \mathrm{restr}(T, [u \mapsto \varepsilon_u])$ 中，命题 6.3(2) 要求 $c_{T'_u}(v) = c_{T'_u}(w) = 2$；与原树 $(3, 2)$ 对照，$u$ 的两片多数单叶兄弟 $s_{u,1}, s_{u,2}$ 恰由 $1$ 片 $v$-叶子与 $1$ 片外块叶子（属 $Y \cup Z$）构成。对称地，$v$ 的两片多数单叶兄弟由 $1$ 片 $u$-叶子与 $1$ 片外块叶子 $\ell_t^* \in \mathcal{L}_T(t)$（$t \in Y \cup Z$）构成。记 $\ell_v^* := \mathrm{sib}(\ell_t^*) \in \mathcal{L}_T(v)$，则 $C_{vt} := \{\ell_v^*, \ell_t^*\}$ 是 $T$ 中的樱桃门。

依次施加两步限制：
1. 先令 $u := \varepsilon_u$ 得 $T_{19} := T'_u$。因为 $\ell_v^*$ 与 $\ell_t^*$ 互为唯一亲兄弟且均非 $u$-叶子，二者都不落于 $E_u$，均存活于 $T_{19}$；由引理 2.6(5)，二者的像在 $T_{19}$ 中构成樱桃门 $C'_{vt}$。由命题 6.3(2)，$c_{T_{19}}(v) = c_{T_{19}}(w) = 2$ 且 $T_{19}$ 中 $\{v, w\}$ 的全部 4 片叶子吸收赋值均为 $\varepsilon_u$。
2. 再在 $T_{19}$ 中令 $w := 1 - \varepsilon_u$ 得 $T_{17} := \mathrm{restr}(T_{19}, [w \mapsto 1 - \varepsilon_u])$。无论 $\varepsilon_u = 0$（$F_8|_{w=1} = K_7$）还是 $\varepsilon_u = 1$（$F_8^d|_{w=0} = K_7$），$T_{17}$ 均计算 $K_7(v, Y, Z)$。由命题 6.2 与引理 2.6(3)，
$$
17 = L(K_7) \le |T_{17}| \le |T_{19}| - c_{T_{19}}(w) = 19 - 2 = 17.
$$
故 $|T_{17}| = 17$ 且该限制关于 $\mathcal{L}_{T_{19}}(w)$ 紧，$T_{19}$ 中全部非 $w$-叶子存活于 $T_{17}$。特别地，$c_{T_{17}}(v) = 2$，且由引理 2.6(5)，$C'_{vt}$ 在 $T_{17}$ 中保留为樱桃门 $C''_{vt} = \{r_v, r_t\}$。

考察 $c_{T_{17}}(t) \ge 1$（$t \in Y \cup Z$ 在 $K_7$ 中实质相关）：
- 若 $c_{T_{17}}(t) = 1$，由引理 6.1(2) 用于 $T_{17}$，$\{Y, Z\}$ 中不含 $t$ 的另一多数块在 $T_{17}$ 中必至少有 $10$ 片叶子；但由引理 2.6(2) 限制不增加叶子数，而原树 $T$ 中每块至多 $9$ 片叶子，矛盾。
- 若 $c_{T_{17}}(t) \ge 2$，在 $T_{17}$ 中令 $t := \varepsilon_{T_{17}}(r_t)$，消去全部 $c_{T_{17}}(t) \ge 2$ 片 $t$-叶子及亲兄弟 $r_v \in \mathcal{L}_{T_{17}}(v)$，得计算 $J_6$ 或 $J_6^d$（首槽位为 $v$）的公式 $T''$，规模至多 $17 - 2 - 1 = 14$ 且 $c_{T''}(v) \le 2 - 1 = 1$（即 $c_{T''}(v) = 1$），与引理 5.1(3)(a) 的下界 $15$ 矛盾。

由此排除分布 II 与分布 III。

**第三步：排除分布 I（$X = (3,3,3), Y = (3,3,3), Z = (2,2,2)$）。** 先完全刻画任意 $(3,3,3)$ 块的内部结构：

**断言 2（$(3,3,3)$ 块的三叶子树划分）.** 设块 $B = (u, v, w)$ 满足 $c_T(u) = c_T(v) = c_T(w) = 3$（即 $B = X$ 或 $B = Y$）。则 $\mathcal{L}_T(B)$ 被 $T$ 中三棵两两不相交的三叶子树划分，每棵恰含 $u, v, w$ 的叶子各 $1$ 片。

*断言 2 的证明.* 对任意 $x \in \{u, v, w\}$，在紧的 19 叶公式 $T'_x = \mathrm{restr}(T, [x \mapsto \varepsilon_x])$ 中，由命题 6.3(2) 知 $x$ 的两个同块伙伴均由 $3$ 叶降为 $2$ 叶，故 $x$ 的两片多数吸收叶子的单叶亲兄弟必分别来自两个同块伙伴各一片。对每对互异变量 $x, y \in \{u, v, w\}$，记 $p_{x \to y} \in \mathcal{L}_T(x)$ 为亲兄弟 $s_{x \to y} := \mathrm{sib}(p_{x \to y})$ 属于 $\mathcal{L}_T(y)$ 的那片多数吸收 $x$-叶子，记 $p_{x, \min} \in \mathcal{L}_T(x)$ 为 $x$ 唯一的少数吸收叶子。于是 $\mathcal{L}_T(x) = \{p_{x \to y}, p_{x \to z}, p_{x, \min}\}$（$\{x, y, z\} = \{u, v, w\}$）。

*子断言 A：对任意互异 $x, y \in \{u, v, w\}$，有 $s_{x \to y} = p_{y \to x}$（即 $\{p_{x \to y}, p_{y \to x}\}$ 是多数–多数樱桃门）。* 记 $z$ 为块 $B$ 的第三个变量。有 $s_{x \to y} \in \mathcal{L}_T(y) = \{p_{y \to x}, p_{y \to z}, p_{y, \min}\}$。不可能有 $s_{x \to y} = p_{y \to z}$，否则 $\mathrm{sib}(p_{y \to z}) = p_{x \to y} \in \mathcal{L}_T(x)$，与 $s_{y \to z} \in \mathcal{L}_T(z)$ 矛盾。反设 $s_{x \to y} = p_{y, \min}$；则对称地 $s_{y \to x}$ 既不能等于 $p_{x \to z}$（同理），也不能等于 $p_{x \to y}$（其亲兄弟已为 $p_{y, \min} \neq p_{y \to x}$），故只能 $s_{y \to x} = p_{x, \min}$。于是 $M_1 := \{p_{x \to y}, p_{y, \min}\}$ 与 $M_2 := \{p_{y \to x}, p_{x, \min}\}$ 是 $T$ 中两个不相交的樱桃门。

现考察紧限制 $T'_z = \mathrm{restr}(T, [z \mapsto \varepsilon_z])$ 及其删除集 $E_z = \mathcal{L}_T(z) \cup \{s_{z \to x}, s_{z \to y}\}$。$M_1 \cup M_2$ 的 4 片叶子均不属于 $\mathcal{L}_T(z)$，也不可能等于 $s_{z \to x}$ 或 $s_{z \to y}$（它们各自的唯一亲兄弟均在 $\{x, y\}$ 内而不在 $\mathcal{L}_T(z)$ 内）。因此 $M_1, M_2$ 完整存活于 $T'_z$ 中。由引理 2.6(5)，$p_{x \to y}$ 与 $p_{x, \min}$ 在 $T'_z$ 中的像 $q_1, q_2 \in \mathcal{L}_{T'_z}(x)$ 保持原吸收赋值：
$$
\varepsilon_{T'_z}(q_1) = \varepsilon_T(p_{x \to y}) = \varepsilon_x \neq 1 - \varepsilon_x = \varepsilon_T(p_{x, \min}) = \varepsilon_{T'_z}(q_2),
$$
与命题 6.3(2) 要求 $T'_z$ 中所有存活 $x$-叶子吸收赋值同为 $\varepsilon_z$ 直接矛盾。子断言 A 证毕。

由子断言 A，块 $B$ 的 6 片多数吸收叶子配对为三个不相交的樱桃门：
$$
C_{uv} := \{p_{u \to v}, p_{v \to u}\}, \qquad
C_{uw} := \{p_{u \to w}, p_{w \to u}\}, \qquad
C_{vw} := \{p_{v \to w}, p_{w \to v}\},
$$
且 $v, w$ 对应的紧删除集精确为
$$
E_v = \mathcal{L}_T(v) \cup \{p_{u \to v}, p_{w \to v}\}, \qquad
E_w = \mathcal{L}_T(w) \cup \{p_{u \to w}, p_{v \to w}\}.
$$

*子断言 B：少数叶子 $p_{u, \min}$ 的兄弟子树 $S_T(p_{u, \min})$ 恰好等于樱桃门 $C_{vw}$。* 考察紧限制 $T'_v = \mathrm{restr}(T, [v \mapsto \varepsilon_v])$。樱桃门 $C_{uw}$ 的两片叶子均不在 $E_v$ 内而同时存活，由引理 2.6(5) 知 $p_{u \to w}$ 的像 $q_{u \to w}$ 保持吸收赋值 $\varepsilon_{T'_v}(q_{u \to w}) = \varepsilon_u$。叶子 $p_{u, \min}$ 亦不在 $E_v$ 内而存活为 $q_{u, \min}$。若 $p_{u, \min}$ 在 $[v \mapsto \varepsilon_v]$ 下**未暴露**，由引理 2.6(4) 得 $\varepsilon_{T'_v}(q_{u, \min}) = \varepsilon_T(p_{u, \min}) = 1 - \varepsilon_u \neq \varepsilon_{T'_v}(q_{u \to w})$，与命题 6.3(2) 矛盾。因此 $p_{u, \min}$ 必被暴露，即 $S_T(p_{u, \min})$ 在 $[v \mapsto \varepsilon_v]$ 下坍缩为常数；由引理 2.6(3)，$S_T(p_{u, \min})$ 的任何叶子都不存活于 $T'_v$，故 $\mathcal{L}(S_T(p_{u, \min})) \subseteq E_v$。

对 $[w \mapsto \varepsilon_w]$ 重复完全相同的论证（利用 $C_{uv}$ 存活），得 $\mathcal{L}(S_T(p_{u, \min})) \subseteq E_w$。两式取交集得
$$
\varnothing \neq \mathcal{L}(S_T(p_{u, \min})) \subseteq E_v \cap E_w = \{p_{v \to w}, p_{w \to v}\} = \mathcal{L}(C_{vw}).
$$
因 $p_{v \to w}$ 与 $p_{w \to v}$ 在 $T$ 中已构成樱桃门，二者中任何一片都不可能单独充当 $p_{u, \min}$ 的单叶兄弟；因此 $\mathcal{L}(S_T(p_{u, \min})) = \{p_{v \to w}, p_{w \to v}\}$，即 $S_T(p_{u, \min}) = C_{vw}$。于是 $p_{u, \min}$ 的父门子树是一棵叶集为 $\{p_{u, \min}, p_{v \to w}, p_{w \to v}\}$ 的三叶子树。

将子断言 B 对称应用于 $p_{v, \min}$ 与 $p_{w, \min}$，即得三棵两两不相交的三叶子树 $\{p_{u, \min}, p_{v \to w}, p_{w \to v}\}$、$\{p_{v, \min}, p_{u \to w}, p_{w \to u}\}$ 与 $\{p_{w, \min}, p_{u \to v}, p_{v \to u}\}$ 恰好划分 $\mathcal{L}_T(B)$。断言 2 证毕。 $\square$

对 $X$ 与 $Y$ 两块均应用断言 2，得 $\mathcal{L}_T(X \cup Y)$ 的 18 片叶子被六棵两两不相交、不含 $Z$ 的三叶子树 $T|_{w_1}, \dots, T|_{w_6}$ 精确划分。

最后考察 $Z = (2,2,2)$ 的 6 片叶子。对任意 $p \in \mathcal{L}_T(Z)$（不妨设 $p \in \mathcal{L}_T(z_1)$），$S_T(p)$ 不含 $z_1$-叶子（引理 3.1(1)），亦不含 $z_2$-或 $z_3$-叶子（否则令 $z_1 := \varepsilon_T(p)$ 消去 2 片 $z_1$-叶子及整棵 $S_T(p)$，得计算 $F_8(z_2, z_3, X, Y)$ 或 $F_8^d(z_2, z_3, X, Y)$ 的公式 $T'$，规模至多 $24 - 2 - 1 = 21$ 且 $c_{T'}(z_2) \le 1$，违反命题 6.3(1) 的下界 $22$）。故对所有 $p \in \mathcal{L}_T(Z)$ 有 $\mathcal{L}(S_T(p)) \cap \mathcal{L}_T(Z) = \varnothing$。由引理 3.5，六棵兄弟子树 $\{S_T(p) : p \in \mathcal{L}_T(Z)\}$ 两两不相交，且其叶集全落于 $\bigsqcup_{r=1}^6 \mathcal{L}(T|_{w_r})$ 内。

对每片 $p \in \mathcal{L}_T(Z)$，任取 $r \in \mathcal{L}(S_T(p))$，设 $r \in \mathcal{L}(T|_{w_j})$（$1 \le j \le 6$）；则 $\mathrm{sib}(p)$ 与 $w_j$ 有公共后代 $r$ 而可比。不可能有 $w_j \prec \mathrm{sib}(p)$：写出 $p = \pi d$ 得 $w_j \preceq \pi \prec p$，推出 $p \in \mathcal{L}(T|_{w_j})$，与 $T|_{w_j}$ 不含 $Z$-叶子矛盾。故 $\mathrm{sib}(p) \preceq w_j$，即 $\mathcal{L}(T|_{w_j}) \subseteq \mathcal{L}(S_T(p))$ 且 $|S_T(p)| \ge 3$。因这 6 棵两两不相交的兄弟子树全部装在 18 叶集合 $\mathcal{L}_T(X \cup Y)$ 中，迫使每片 $p \in \mathcal{L}_T(Z)$ 均满足 $|S_T(p)| = 3$，且 $\{S_T(p) : p \in \mathcal{L}_T(Z)\}$ 与 $\{T|_{w_1}, \dots, T|_{w_6}\}$ 一一对应。

进而对每个 $k \in \{1, 2, 3\}$，$z_k$ 的两片叶子 $p_{k,1}, p_{k,2}$ 必具**相反**吸收赋值：若 $\varepsilon_T(p_{k,1}) = \varepsilon_T(p_{k,2}) = \varepsilon$，则引理 3.1(3) 给出
$$
19 = L(F_8) \le 24 - 2 - |S_T(p_{k,1})| - |S_T(p_{k,2})| = 24 - 2 - 3 - 3 = 16,
$$
矛盾。不妨设 $\varepsilon_T(p_{1,1}) = 0$、$\varepsilon_T(p_{1,2}) = 1$。

现在令 $z_1 := 0$ 得 $T' := \mathrm{restr}(T, [z_1 \mapsto 0])$，它计算 $F_8(z_2, z_3, X, Y)$。由引理 3.1(3)，
$$
19 = L(F_8) \le |T'| \le 24 - c_T(z_1) - |S_T(p_{1,1})| = 24 - 2 - 3 = 19,
$$
故 $|T'| = 19$ 且限制关于 $D := \{p_{1,1}, p_{1,2}\} \sqcup \mathcal{L}(S_T(p_{1,1}))$ 紧。考察 $z_2$ 的两片叶子 $p_{2,1}, p_{2,2}$ 及其兄弟子树 $S_T(p_{2,1}), S_T(p_{2,2})$。由于 6 棵兄弟子树 $\{S_T(p) : p \in \mathcal{L}_T(Z)\}$ 两两不相交且不含 $Z$，集合 $\{p_{2,1}, p_{2,2}\} \cup \mathcal{L}(S_T(p_{2,1})) \cup \mathcal{L}(S_T(p_{2,2}))$ 与 $D$ 完全不相交，其全部叶子均存活于 $T'$。由引理 2.6(3)，$S_T(p_{2,1})$ 与 $S_T(p_{2,2})$ 在 $[z_1 \mapsto 0]$ 下均不坍缩为常数，故 $p_{2,1}$ 与 $p_{2,2}$ **均未暴露**。由引理 2.6(4)，二者在 $T'$ 中的像 $q_{2,1}, q_{2,2} \in \mathcal{L}_{T'}(z_2)$ 保持其相反的原吸收赋值：
$$
\varepsilon_{T'}(q_{2,1}) = \varepsilon_T(p_{2,1}) \neq \varepsilon_T(p_{2,2}) = \varepsilon_{T'}(q_{2,2}),
$$
这与命题 6.3(2) 要求 19 叶 $F_8$ 公式中两片 $z_2$-叶子吸收赋值全为 $0$ 直接矛盾。

因此 $s = 24$ 不可能，证得 $L(R) = 25$。

**第四步：提升至只读一次无穷族。** 对任意 $m \ge 1$ 及实质依赖全部 $m$ 个变量的只读一次函数 $h_m$，引理 3.2 立即给出 $L(\widetilde{H}_{9m}) = L(R \diamond h_m) = 25m = L(\mathrm{MAJ}_3)^2 L(h_m)$。由 $\mathrm{Adv}^{\pm}(\mathrm{MAJ}_3)^2 = 4$ [7] 与 $\mathrm{Adv}^{\pm}(h_m)^2 = m$ 及 (1.2) 得 $\mathrm{Adv}^{\pm}(\widetilde{H}_{9m})^2 = 16m$，故 $L(\widetilde{H}_{9m}) / \mathrm{Adv}^{\pm}(\widetilde{H}_{9m})^2 = (5/4)^2 = 25/16$。 $\square$

## 8. 结语与机器核验形式化对应

### 8.1 迭代多数猜想

精确结果 $L(\mathrm{MAJ}_3) = 5$ 与 $L(\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3) = 25$ 自然引出一般猜想：对任意迭代层数 $k \ge 1$，德摩根公式规模是否保持严格可乘性，即
$$
L(\mathrm{MAJ}_3^{\diamond k}) \stackrel{?}{=} 5^k \qquad (k \ge 1).
$$
由于 $n = 3^k$ 变量上 $\mathrm{Adv}^{\pm}(\mathrm{MAJ}_3^{\diamond k})^2 = 4^k$，若该猜想成立，将给出德摩根公式规模与平方广义量子对抗界之间显式的多项式分离 $L(f) = \mathrm{Adv}^{\pm}(f)^{\log_2 5}$（即比值为 $(5/4)^k = n^{\log_3(5/4)}$），远超对抗界 $4^k$ [4] 与 Ueno 的单调下界 $4^k + \frac{13}{36}(8/3)^k$ [9]。值得注意，本文证明 $L(\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3) = 25$ 仅依赖单变量限制下最优小公式的吸收方向与子树刚性；能否将此类刚性推进至 $k = 3$（$L(\mathrm{MAJ}_3^{\diamond 3}) = 125$?）是一个颇具吸引力的纯组合问题。

### 8.2 独立 Lean 4 形式化模块对应

本文的全部主公式规模定理、$\mathrm{MAJ}_3 \diamond \mathrm{IP}_4$ 的精确二元门深度定理以及证明所需的全部组合结构引理的 Lean 版本均已在纯 Lean 4（`leanprover/lean4:v4.37.0-rc1`，无 Mathlib 或任何第三方依赖）中完成独立形式化与内核验证。作为对照与推论引用的外部文献结论——包括广义量子对抗谱下界 (1.1) [1, 定理 7]、$\mathrm{Adv}^{\pm}(\mathrm{MAJ}_3) = \mathrm{Adv}^{\pm}(\mathrm{XOR}_2) = 2$ [7, 表 1]、复合乘法性 (1.2) 与只读一次函数计算 [5, 定理 7.2] [6]，以及 Karchmer–Wigderson 通信深度等价 $D^{\mathrm{KW}}(f) = d(f)$ [2]——未在本仓库 Lean 代码中形式化。各模块对应如下：
- [Defs.lean](lean/Maj3FormulaSize/Defs.lean) 与 [Symmetry.lean](lean/Maj3FormulaSize/Symmetry.lean)：标准公式、规模、深度、$L(f)$、$L^*(f)$、NPN 与布尔对偶对称、单子集投影下界（引理 2.3(1)）与引理 3.2；
- [Positions.lean](lean/Maj3FormulaSize/Positions.lean)：树位置几何、纯语法限制、起源映射、引理 2.6、引理 2.7、引理 3.1、引理 3.3 与引理 3.5；
- [Ladder.lean](lean/Maj3FormulaSize/Ladder.lean)：推论 3.4、命题 3.6、引理 5.1 与引理 5.2；
- [XorMaj.lean](lean/Maj3FormulaSize/XorMaj.lean)：引理 4.1、命题 4.2、定理 1.1（公式规模部分）与推论 1.2（$L(\mathrm{MAJ}_3 \diamond \mathrm{IP}_4) = 40$ 及 $d(\mathrm{MAJ}_3 \diamond \mathrm{IP}_4) = 6$）；
- [PropAB.lean](lean/Maj3FormulaSize/PropAB.lean)：引理 6.1、命题 6.2 与命题 6.3；
- [MajMaj.lean](lean/Maj3FormulaSize/MajMaj.lean) 与 [MainTheorems.lean](lean/Maj3FormulaSize/MainTheorems.lean)：定理 1.3（公式规模部分）及顶层定理汇总；
- [Audit.lean](lean/Audit.lean)：对全部 28 条导出定理执行 `#print axioms`，核验零 `sorry`、零警告，且全部仅依赖 Lean 4 标准内核公理 `propext`、`Classical.choice` 与 `Quot.sound`。

## 参考文献

[1] Peter Høyer, Troy Lee, and Robert Špalek. Negative weights make adversaries stronger. In *Proceedings of the 39th Annual ACM Symposium on Theory of Computing (STOC 2007)*, pages 526–535. ACM, 2007.

[2] Mauricio Karchmer and Avi Wigderson. Monotone circuits for connectivity require super-logarithmic depth. *SIAM Journal on Discrete Mathematics*, 3(2):255–265, 1990.

[3] V. M. Khrapchenko. Complexity of the realization of a linear function in the class of $\Pi$-circuits. *Mathematical Notes of the Academy of Sciences of the USSR*, 9(1):21–23, 1971. (Russian original in *Matematicheskie Zametki* 9(1):35–40, 1971.)

[4] Sophie Laplante, Troy Lee, and Márió Szegedy. The quantum adversary method and classical formula size lower bounds. *Computational Complexity*, 15(2):163–196, 2006.

[5] Ben W. Reichardt. Span programs and quantum query complexity: The general adversary bound is nearly tight for every boolean function. In *Proceedings of the 50th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2009)*, pages 544–551. IEEE, 2009.

[6] Ben W. Reichardt. Reflections for quantum query algorithms. In *Proceedings of the 22nd Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2011)*, pages 560–569. SIAM, 2011.

[7] Ben W. Reichardt and Robert Špalek. Span-program-based quantum algorithm for evaluating formulas. *Theory of Computing*, 8(13):291–319, 2012. (Preliminary version in *STOC 2008*.)

[8] Bella A. Subbotovskaya. Realizations of linear functions by formulas using $+, \cdot, -$. *Soviet Mathematics Doklady*, 2:110–112, 1961. (Russian original in *Doklady Akademii Nauk SSSR* 136(3):553–555, 1961.)

[9] Kenya Ueno. A stronger LP bound for formula size lower bounds via clique constraints. *Theoretical Computer Science*, 434:87–97, 2012. (Preliminary version in *STACS 2009*, LIPIcs Vol. 3, pp. 685–696.)

[10] S. V. Yablonskii. Realization of a linear function in the class of $\Pi$-circuits. *Doklady Akademii Nauk SSSR*, 94(5):805–806, 1954. (In Russian.)
