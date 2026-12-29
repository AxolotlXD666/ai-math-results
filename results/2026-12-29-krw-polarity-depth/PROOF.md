# 极性分裂、反向奇偶—多数复合的精确公式复杂度与极小元数否定—深度严格分离

> **验证范围说明**：本文档是 `krw-polarity-depth` 项目的完整中文严谨数学证明手稿。文中主体定理（第 2 至第 5 节：单侧正叶祖先链引理、精确正叶复杂度 $L^+$、极性分裂异或复合定理、反向奇偶—多数与奇偶—阈值双参数无穷族的精确规模与精确 KRW 深度可加性、深度 3 樱桃奇偶屏障命题、以及 6 变量函数 $J_6$ 上的极小元数单调与非单调深度严格分离 $d(J_6) = 4 < 5 = d_m(J_6)$）全部已在零外部依赖的纯 Lean 4（`v4.37.0-rc1`）中完成形式化与内核核验（0 `sorry`、0 编译警告、零 `native_decide`，`Audit.lean` 中全部 33 条顶层定理仅依赖标准内核公理 `[propext, Classical.choice, Quot.sound]`）。其中第 5.4 节 $d_m(J_6) = 5$ 的形式化采用「纯组合樱桃奇偶排斥引理 + 36 个深度 1 单调真值表与 70/49 个 Pareto 深度 2 支配表在 Lean 内核 `decide` 中的有限核验」混合结构，其余所有主体定理均为 100% 纯组合论证。广义量子对抗界 $\operatorname{Adv}^{\pm}(f)$ 与 Karchmer–Wigderson 通信复杂度等价 $d(f) = D^{\mathrm{KW}}(f)$ 作为外部文献基准引用，未在 Lean 中形式化。**附录 A** 汇总了若干尚待纯组合化的 C++ 独立穷举计算定理（包括 $d(\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3) = d_m(\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3) = 6$ 与 $n \le 5$ 锐性等），并在文中与 Lean 核验定理严格区分。

**摘要.** 记 $L(f)$、$d(f)$ 分别为标准非单调德摩根公式（基底 $\{\wedge_2, \vee_2, \neg\}$）的最小叶子数与最小二元门深度（由 Karchmer–Wigderson 定理等于确定性通信深度 $D^{\mathrm{KW}}(f)$），记 $L_m(f)$、$d_m(f)$ 为其单调（无负文字）对应量，并引入**正叶复杂度** $L^+(f)$ 为所有（允许任意多负文字与任意大总规模的）非单调德摩根公式中正文字叶子的最小数目。本文围绕 Karchmer–Raz–Wigderson（KRW）深度复合猜想与超谱公式下界，建立三组互补的精确结果：

1. **单侧正叶祖先链引理与极性分裂异或复合定理**：对任意含恰好一片正文字 $+w$（可含任意多片负文字 $\neg w$）的公式 $T$，其 $+w$ 祖先链上的 $\wedge$-兄弟与 $\vee$-兄弟分别给出分离函数 $\alpha, \beta$ 满足 $1 + L^{+*}(\alpha) + L^{+*}(\beta) \le L^+(T)$。由此纯组合证得 $L^+(\mathrm{MAJ}_3) = 5$、$L^+(T_3^4) = L^+(T_2^4) = 8$、单调只读一次外复合精确法则 $L^+(h_m \diamond g) = m\,L^+(g)$，以及一般极性分裂下界
$$
L(f \oplus g) \ge 2\,L^+(f) + 2\,L^+(g),
$$
当 $L^+(f) = L(f)$ 且 $L^+(g) = L(g)$ 时严格取等。
2. **反向奇偶—多数与奇偶—阈值双参数无穷族的精确规模、交换性与精确 KRW 深度可加性**：令 $h_m$ 为任意 $m$ 元单调只读一次函数、$h'_r$ 为任意 $r$ 元只读一次函数，则
$$
L\bigl((\mathrm{XOR}_2 \diamond h_m \diamond \mathrm{MAJ}_3) \diamond h'_r\bigr) = 20mr, \qquad
L\bigl((\mathrm{XOR}_2 \diamond h_m \diamond T_3^4) \diamond h'_r\bigr) = 32mr.
$$
特别地，$L(\mathrm{XOR}_2 \diamond \mathrm{MAJ}_3) = 20 = L(\mathrm{MAJ}_3 \diamond \mathrm{XOR}_2)$、$L(\mathrm{IP}_4 \diamond \mathrm{MAJ}_3) = 40 = L(\mathrm{MAJ}_3 \diamond \mathrm{IP}_4)$，呈现出外层与内层精确交换律；而 $T_3^4$ 族以单调门限函数给出比 $5/4$ 更高的常数超谱比值 $32mr / (24mr) = 4/3$。当 $h_{2^k}, h'_{2^l}$ 为深度分别为 $k, l$ 的平衡二叉树只读一次函数时，两族均满足**精确 KRW 深度可加性** $d = 5 + k + l$。
3. **深度 3 樱桃奇偶屏障与极小元数（$n = 6$）单调与非单调深度严格分离**：证明 6 变量函数 $J_6(a, p, q, z_1, z_2, z_3) := \mathrm{MAJ}_3(a, p \wedge q, \mathrm{MAJ}_3(z_1, z_2, z_3))$ 满足
$$
L(J_6) = L_m(J_6) = 11, \qquad d(J_6) = d(J_6^d) = 4 < 5 = d_m(J_6),
$$
其中非单调深度 4 上界由一个仅含**单处取反**（$\neg z_2$）的 16 叶显式公式实现，而单调深度 5 下界由深度 3 樱桃奇偶排斥引理与 Pareto 深度 2 支配刻画确立。结合附录 A 对全部 7,579 个 5 变量非常数单调函数的穷举验证（$n \le 5$ 恒有 $d(f) = d_m(f)$），$n = 6$ 且仅需单处否定即构成非单调否定降低单调公式深度的最小可能元数。

---

## 1. 引言与研究背景

确定布尔函数在德摩根基底 $\{\wedge_2, \vee_2, \neg\}$ 下的精确公式规模 $L(f)$ 与精确二元门深度 $d(f)$ 是电路复杂性理论的经典核心问题。由 Karchmer 与 Wigderson [1] 确立的通信等价定理，$d(f)$ 精确等于寻找 $f(x) = 1, f(y) = 0$ 输入差异坐标的确定性通信深度 $D^{\mathrm{KW}}(f)$。在此基础上，Karchmer、Raz 与 Wigderson [2] 提出著名的 **KRW 深度复合猜想**：对于非常数布尔函数 $f, g$ 的不相交块复合 $f \diamond g$，是否存在近似可加性 $d(f \diamond g) \approx d(f) + d(g)$；若此猜想成立，则可直接推出 $\mathrm{P} \not\subseteq \mathrm{NC}^1$。

近期（2026 年 12 月），Ari Karchmer 与 Mauricio Karchmer [10]（arXiv:2612.41222）构造了一族 $n$ 变量布尔函数 $F$，使得 $d(F) = 2\log n + O(\log\log n)$ 而自复合满足 $d(F \diamond F) = 3\log n + O(\log\log n)$，以渐近 $3/4$ 的因子否证了强形式（近精确可加）的 KRW 猜想。这一突破使得下列两个基础问题尤为突出：
1. 在哪些结构化函数族（特别是奇偶校验与单调多数/门限函数的**反向复合** $\mathrm{XOR}_k \diamond h_m \diamond g$）上，**精确**规模乘法性与**精确** KRW 深度可加性仍然成立，甚至突破广义量子对抗谱界 $\operatorname{Adv}^{\pm}(f)^2$ [5, 6, 7, 8]？
2. 在小元数单调布尔函数上，常规（允许否定）德摩根公式的精确深度 $d(f)$ 何时开始严格小于单调深度 $d_m(f)$？非单调文字能否在**不减少最优规模**（$L(f) = L_m(f)$）的前提下，通过增大规模实现严格的**规模—深度权衡**与**单调—非单调深度分离**？

在姊妹项目 `maj3-formula-size` 中，已对以 $\mathrm{MAJ}_3$ 为外层的复合函数确立了 $L(\mathrm{MAJ}_3 \diamond \mathrm{XOR}_2) = 20$、$L(\mathrm{MAJ}_3 \diamond \mathrm{IP}_4) = 40$（从而 $d(\mathrm{MAJ}_3 \diamond \mathrm{IP}_4) = 6$）以及 $L(\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3) = 25$（对照 Laplante–Lee–Szegedy [5] 的 $4^k$ 下界与 Ueno [9] 的单调下界 $L_m(\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3) \ge 20$）。然而，该文并未处理以奇偶函数为外层的**反向复合** $\mathrm{XOR}_2 \diamond \mathrm{MAJ}_3$ 与 $\mathrm{IP}_4 \diamond \mathrm{MAJ}_3$，也未解决 $25 \le 32 = 2^5$ 时 $\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3$ 的精确深度（5 还是 6）以及中间阶梯函数 $J_6$ 的深度结构。

本文提出**单侧正叶复杂度** $L^+(f)$ 与**深度 3 樱桃奇偶屏障**两项新组合技术，完整解决了反向奇偶—多数/门限无穷族的精确规模与 KRW 深度，发现了 6 变量阶梯函数 $J_6$ 上意想不到的「单否定深度 4 构造 + 单调深度 5 下界」极小元数分离，并在附录 A 中报告了 $\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3$ 精确深度为 6 的完整 C++ 穷举验证。

### 1.1 主要结果一览（Lean 4 形式化核验）

| 编号 | 函数与家族 | Lean 定理名 | 精确结论 | $\operatorname{Adv}^{\pm}(f)^2$（文献基准） |
| :--- | :--- | :--- | :--- | :---: |
| 引理 3.1 | 任意含唯一 $+w$ 叶公式 | `positive_leaf_ancestor_chain` | $1 + L^{+*}(\alpha) + L^{+*}(\beta) \le L^+(T)$ | — |
| 定理 3.2 | $\mathrm{MAJ}_3$, $T_3^4$, $T_2^4$ | `L_plus_maj3`, `L_plus_t34`, `L_plus_t24` | $L^+(\mathrm{MAJ}_3)=5$, $L^+(T_3^4)=L^+(T_2^4)=8$ | $4, 6, 6$ |
| 定理 3.3 | 单调只读一次外复合 $h_m \diamond g$ | `L_plus_comp_monoReadOnce` | $L^+(h_m \diamond g) = m\,L^+(g)$ | — |
| 定理 3.4 | 一般不相交异或复合 $f \oplus g$ | `formulaSize_xor_ge_two_L_plus`, `formulaSize_xor_eq` | $L(f \oplus g) \ge 2L^+(f)+2L^+(g)$（$L^+=L$ 时取等） | — |
| 推论 4.1 | $a \oplus \mathrm{MAJ}_3$, $h_m \oplus \mathrm{MAJ}_3$ | `litXorMaj3_formula_size/depth`, `readOnce_xor_maj3_formula_size` | $L=12, d=4$; $L(h_m \oplus \mathrm{MAJ}_3)=10+2m$ | $9, (\sqrt{m}+2)^2 = m + 4\sqrt{m} + 4$ |
| 定理 4.2 | $\mathrm{XOR}_2 \diamond \mathrm{MAJ}_3$, $\mathrm{IP}_4 \diamond \mathrm{MAJ}_3$ | `xor2_comp_maj3_formula_size/depth`, `ip4_comp_maj3_formula_size/depth` | $L=20, d=5$; $L=40, d=6$（与正向复合精确交换） | $16, 32$ |
| 定理 4.3 | $(\mathrm{XOR}_2 \diamond h_m \diamond \mathrm{MAJ}_3) \diamond h'_r$ | `revFamily_maj3_formula_size/depth` | $L = 20mr$（比值 $5/4$）；平衡树 $d = 5+k+l$ | $16mr$ |
| 定理 4.4 | $(\mathrm{XOR}_2 \diamond h_m \diamond T_3^4) \diamond h'_r$ | `revFamily_thr3_4_formula_size/depth` | $L = 32mr$（比值 $4/3 > 5/4$）；平衡树 $d = 5+k+l$ | $24mr$ |
| 命题 5.1 | $\mathrm{MAJ}_3(Y) \vee (z_1 \wedge (z_2 \vee z_3))$ | `maj3OrAndOr_formula_size/depth` | $L = 8 = 2^3$，但 $d = 4 > 3$ | — |
| 定理 5.2 | $J_5$ 与 $J_6 = \mathrm{MAJ}_3(a, p \wedge q, \mathrm{MAJ}_3(Z))$ | `j5_formula_size`, `j6_complete_profile` | $L(J_5)=9$; $L(J_6)=L_m(J_6)=11$; $d(J_6)=4 < 5=d_m(J_6)$ | — |

---

## 2. 预备知识与极性计数框架

设 $V$ 为有限非空变量集。沿用标准无常数德摩根公式定义 $\mathcal{F}(V)$：叶子为带极性文字 $\ell = (v, \sigma)$（$\sigma = \mathrm{true}$ 为正文字 $+v$，$\sigma = \mathrm{false}$ 为负文字 $\neg v$），内部节点为二元门 $\star \in \{\wedge, \vee\}$。公式 $T \in \mathcal{F}(V)$ 为**单调公式**当且仅当所有叶子的极性均为 $\mathrm{true}$。

#### 定义 2.1（极性计数与正叶复杂度）
对任意 $T \in \mathcal{F}(V)$ 及 $x \in V$：
- 记 $c_T^+(x)$ 与 $c_T^-(x)$ 分别为 $T$ 中正文字 $+x$ 与负文字 $\neg x$ 的出现次数，总次数 $c_T(x) = c_T^+(x) + c_T^-(x)$；
- 记 $L^+(T) := \sum_{x \in V} c_T^+(x)$ 为 $T$ 的正叶总数，$L^-(T) := \sum_{x \in V} c_T^-(x)$ 为负叶总数，显然 $L^+(T) + L^-(T) = |T|$；
- 对任意布尔函数 $f : \{0,1\}^V \to \{0,1\}$，定义其**正叶复杂度**与**辅助正叶复杂度**：
$$
L^+(f) := \min\bigl\{ L^+(T) : T \in \mathcal{F}(V),\ [T] = f \bigr\}, \qquad
L^{+*}(f) := \begin{cases} 0, & f \text{ 为常函数}, \\ L^+(f), & f \text{ 非常数}. \end{cases}
$$

注意 $L^+(f)$ 是在**全体非单调德摩根公式**上取极小值，对 $L^-(T)$ 与总规模 $|T|$ 不作任何限制。显然有 $L^+(f) \le L(f) \le L_m(f)$。对公式 $T$ 取逻辑非 $\neg T$（所有内部门 $\wedge \leftrightarrow \vee$ 互换、全部叶子极性翻转）严格交换 $L^+$ 与 $L^-$：$L^+(\neg T) = L^-(T)$ 且 $c_{\neg T}^+(x) = c_T^-(x)$。

#### 引理 2.2（反单调性、上升边与极性投影下界）
1. **反单调性**（`eval_antimono_of_posCountVar_zero`）：若 $c_T^+(w) = 0$，则对任意赋值 $\alpha$，若 $[T](\alpha[w \mapsto 1]) = 1$，必有 $[T](\alpha[w \mapsto 0]) = 1$。换言之，$T$ 关于变量 $w$ 单调不增。
2. **上升边准则**（`posCountVar_pos_of_rising`）：若存在赋值 $\alpha$ 使得 $f(\alpha[w \mapsto 0]) = 0$ 且 $f(\alpha[w \mapsto 1]) = 1$（称 $w$ 在 $f$ 中有一条**上升边**），则任意计算 $f$ 的公式 $T$ 必满足 $c_T^+(w) \ge 1$。
3. **纯语法常数传播保持极性计数**：对部分赋值 $\rho$，递归向上做吸收/中性化简得到的 $T|_\rho$（当其非常数时）满足 $c_{T|_\rho}^+(x) \le c_T^+(x)$、$c_{T|_\rho}^-(x) \le c_T^-(x)$、$L^+(T|_\rho) \le L^+(T)$、$|T|_\rho| \le |T|$ 及 $d(T|_\rho) \le d(T)$。
4. **双极性投影下界**（`posCountSum_ge_of_projection`, `negCountSum_ge_of_neg_projection`）：若在不相交变量子集 $U \subseteq V$ 之外固定某部分赋值 $\rho$ 后，函数 $F|_\rho$（经无极性翻转的变量重命名）等于非常数函数 $f_1$，则对任意计算 $F$ 的公式 $T$ 有 $\sum_{x \in U} c_T^+(x) \ge L^+(f_1)$；若 $F|_\rho$ 等于 $\neg f_1$，则对 $\neg T$ 施用前述结论立得 $\sum_{x \in U} c_T^-(x) \ge L^+(f_1)$。

**证明要点.** (1) 对 $T$ 结构归纳：当 $T$ 为叶子时，$c_T^+(w) = 0$ 排除 $+w$，而 $\neg w$ 随 $w$ 递增从 $1$ 变为 $0$，其他变量不变；内部门 $\wedge, \vee$ 均保单调。(2) 由 (1) 直接反证。(3)(4) 按 `Formula.restrict` 递归归纳即得。$\square$

---

## 3. 单侧正叶祖先链引理与极性分裂异或复合定理

传统 Subbotovskaya / Khrapchenko 方法或双侧祖先链引理要求变量 $w$ 在公式中**总出现次数** $c_T(w) = 1$（即既无第二个 $+w$ 也无任何 $\neg w$）。本节的关键突破在于：**即使公式中含有任意多片负文字 $\neg w$，只要正文字 $+w$ 恰好出现一次（$c_T^+(w) = 1$），该唯一 $+w$ 叶子的祖先链仍然给出完整的正叶分解下界！**

### 3.1 单侧正叶祖先链引理

#### 引理 3.1（单侧正叶祖先链引理，`positive_leaf_ancestor_chain`）
设 $T \in \mathcal{F}(V)$ 计算布尔函数 $f$，且对某变量 $w \in V$ 满足 $c_T^+(w) = 1$（对 $c_T^-(w)$ 无任何限制）。记唯一正叶 $+w$ 到根路径上所有 $\wedge$-祖先的另一侧兄弟子树集合为 $\mathcal{A}$，所有 $\vee$-祖先的另一侧兄弟子树集合为 $\mathcal{B}$，并定义
$$
\alpha(\mathbf{x}) := \bigwedge_{G \in \mathcal{A}} [G](\mathbf{x}[w \mapsto 1]), \qquad
\beta(\mathbf{x}) := \bigvee_{G \in \mathcal{B}} [G](\mathbf{x}[w \mapsto 0])
$$
（空合取取 $1$，空析取取 $0$）。则对任意赋值 $\mathbf{x} \in \{0,1\}^V$，下列四条性质同时成立：
1. **上升边分离**：若 $f(\mathbf{x}[w \mapsto 0]) = 0$ 且 $f(\mathbf{x}[w \mapsto 1]) = 1$，则 $\alpha(\mathbf{x}) = 1$ 且 $\beta(\mathbf{x}) = 0$；
2. **$w=1$ 零点排斥**：若 $f(\mathbf{x}[w \mapsto 1]) = 0$，则 $\alpha(\mathbf{x}) = 0$；
3. **$w=0$ 一点覆盖**：若 $f(\mathbf{x}[w \mapsto 0]) = 1$，则 $\beta(\mathbf{x}) = 1$；
4. **正叶预算不等式**：
$$
1 + L^{+*}(\alpha) + L^{+*}(\beta) \le L^+(T).
$$

**证明.** 对 $T$ 作结构归纳（对应 Lean 中 `positive_leaf_ancestor_chain_list`）。
- **基步**：$T$ 为叶子。由 $c_T^+(w) = 1$ 知 $T = (+w)$，此时 $\mathcal{A} = \mathcal{B} = \emptyset$，$\alpha \equiv 1, \beta \equiv 0$，四条性质显然成立。
- **归纳步**：设 $T = L \star R$。由于 $c_L^+(w) + c_R^+(w) = 1$，不失一般性设 $c_L^+(w) = 1$ 且 $c_R^+(w) = 0$。由引理 2.2(1)，子树 $R$ 关于 $w$ **反单调**：
$$
[R](\mathbf{x}[w \mapsto 1]) = 1 \implies [R](\mathbf{x}[w \mapsto 0]) = 1. \tag{3.1}
$$
对 $L$ 施用归纳假设得到列表 $\mathcal{A}_L, \mathcal{B}_L$ 满足 $1 + \sum_{G \in \mathcal{A}_L} L^+(G) + \sum_{G \in \mathcal{B}_L} L^+(G) \le L^+(L)$ 及对应三条语义性质。
  - **情形 $\star = \wedge$**：令 $\mathcal{A} := R :: \mathcal{A}_L$、$\mathcal{B} := \mathcal{B}_L$。正叶计数立即给出 $1 + \sum_{\mathcal{A}} L^+ + \sum_{\mathcal{B}} L^+ \le L^+(L) + L^+(R) = L^+(T)$。验证语义性质：
    - 若 $[T](\mathbf{x}[w \mapsto 0]) = 0$ 且 $[T](\mathbf{x}[w \mapsto 1]) = 1$，则由 $[L \wedge R](\mathbf{x}[w \mapsto 1]) = 1$ 得 $[L](\mathbf{x}[w \mapsto 1]) = 1$ 且 $[R](\mathbf{x}[w \mapsto 1]) = 1$；再由反单调性 (3.1) 立得 $[R](\mathbf{x}[w \mapsto 0]) = 1$！于是 $[L \wedge R](\mathbf{x}[w \mapsto 0]) = 0$ 迫使 $[L](\mathbf{x}[w \mapsto 0]) = 0$。对 $L$ 用归纳假设得 $\alpha_L(\mathbf{x}) = 1, \beta_L(\mathbf{x}) = 0$，连同 $[R](\mathbf{x}[w \mapsto 1]) = 1$ 即得 $\alpha(\mathbf{x}) = 1$ 且 $\beta(\mathbf{x}) = 0$。
    - 若 $\alpha(\mathbf{x}) = 1$，则 $[R](\mathbf{x}[w \mapsto 1]) = 1$ 且 $\alpha_L(\mathbf{x}) = 1$，由归纳假设得 $[L](\mathbf{x}[w \mapsto 1]) = 1$，故 $[T](\mathbf{x}[w \mapsto 1]) = 1$（逆否即性质 2）。
    - 若 $\beta(\mathbf{x}) = 0$，则 $\beta_L(\mathbf{x}) = 0$，由归纳假设得 $[L](\mathbf{x}[w \mapsto 0]) = 0$，故 $[T](\mathbf{x}[w \mapsto 0]) = 0$（逆否即性质 3）。
  - **情形 $\star = \vee$**：令 $\mathcal{A} := \mathcal{A}_L$、$\mathcal{B} := R :: \mathcal{B}_L$。正叶计数同样立得。验证语义性质：
    - 若 $[T](\mathbf{x}[w \mapsto 0]) = 0$ 且 $[T](\mathbf{x}[w \mapsto 1]) = 1$，则由 $[L \vee R](\mathbf{x}[w \mapsto 0]) = 0$ 得 $[L](\mathbf{x}[w \mapsto 0]) = 0$ 且 $[R](\mathbf{x}[w \mapsto 0]) = 0$；由 (3.1) 的逆否命题立得 $[R](\mathbf{x}[w \mapsto 1]) = 0$！于是 $[L \vee R](\mathbf{x}[w \mapsto 1]) = 1$ 迫使 $[L](\mathbf{x}[w \mapsto 1]) = 1$。对 $L$ 用归纳假设得 $\alpha_L(\mathbf{x}) = 1, \beta_L(\mathbf{x}) = 0$，连同 $[R](\mathbf{x}[w \mapsto 0]) = 0$ 得 $\alpha(\mathbf{x}) = 1, \beta(\mathbf{x}) = 0$。
    - 若 $\alpha(\mathbf{x}) = 1$，则 $\alpha_L(\mathbf{x}) = 1$，得 $[L](\mathbf{x}[w \mapsto 1]) = 1$，故 $[T](\mathbf{x}[w \mapsto 1]) = 1$。
    - 若 $\beta(\mathbf{x}) = 0$，则 $[R](\mathbf{x}[w \mapsto 0]) = 0$ 且 $\beta_L(\mathbf{x}) = 0$，得 $[L](\mathbf{x}[w \mapsto 0]) = 0$，故 $[T](\mathbf{x}[w \mapsto 0]) = 0$。

最后，若 $\alpha$ 为常函数则 $L^{+*}(\alpha) = 0 \le \sum_{\mathcal{A}} L^+(G)$；若 $\alpha$ 非常数，则 $\mathcal{A} \ne \emptyset$，将 $\mathcal{A}$ 中公式用 $\wedge$ 串接并限制 $w \mapsto 1$，按引理 2.2(3) 得计算 $\alpha$ 的公式且其正叶数不超过 $\sum_{\mathcal{A}} L^+(G)$，从而 $L^{+*}(\alpha) \le \sum_{\mathcal{A}} L^+(G)$。对 $\beta$ 同理，合即得不等式 (4)。$\square$

### 3.2 精确正叶复杂度：$L^+(\mathrm{MAJ}_3) = 5$、$L^+(T_3^4) = L^+(T_2^4) = 8$ 与单调只读一次外复合

#### 定理 3.2（基础门限函数的精确正叶复杂度，`L_plus_maj3`, `L_plus_t34`, `L_plus_t24`）
1. **推广的 $\mathrm{MAJ}_3$ 核下界**（`L_plus_ge_five_of_maj3_core`）：任意 3 元布尔函数 $g$ 若在全部汉明重为 2 的输入上取 $1$、在全部汉明重为 1 的输入上取 $0$，则 $L^+(g) \ge 5$。特别地，$L^+(\mathrm{MAJ}_3) = L(\mathrm{MAJ}_3) = 5$。
2. 对 4 变量门限函数 $T_3^4(x_0,x_1,x_2,x_3) := [\sum x_i \ge 3]$ 与 $T_2^4(x_0,x_1,x_2,x_3) := [\sum x_i \ge 2]$，有
$$
L^+(T_3^4) = L(T_3^4) = 8, \qquad L^+(T_2^4) = L(T_2^4) = 8.
$$

**证明.**
1. 设 $T$ 计算满足 $\mathrm{MAJ}_3$ 核条件的 $g$。每个变量均有上升边（例如 $(0,1,0) \to (1,1,0)$），故 $c_T^+(i) \ge 1$（$i \in \{0,1,2\}$）。若三者均 $\ge 2$，则 $L^+(T) \ge 6 \ge 5$。否则由对称性设 $c_T^+(w) = 1$，其余两变量记为 $u, v$。对 $w$ 施用引理 3.1 得 $\alpha, \beta$ 满足 $1 + L^{+*}(\alpha) + L^{+*}(\beta) \le L^+(T)$。
   - 在 $(u=1, v=0)$ 与 $(u=0, v=1)$ 处，$w$ 翻转引起 $g$ 从 $0$ 升至 $1$，故 $\alpha = 1, \beta = 0$；
   - 在 $(u=0, v=0)$ 处，$g(w=1, 0, 0) = 0$，故 $\alpha(u=0, v=0) = 0$。于是 $\alpha$ 在 $u$ 与 $v$ 上各有上升边，由引理 2.2(2) 得 $L^{+*}(\alpha) \ge 2$；
   - 在 $(u=1, v=1)$ 处，$g(w=0, 1, 1) = 1$，故 $\beta(u=1, v=1) = 1$。于是 $\beta$ 在 $u$ 与 $v$ 上亦各有上升边，得 $L^{+*}(\beta) \ge 2$。
   综上 $L^+(T) \ge 1 + 2 + 2 = 5$。上界由 5 叶单调公式 $(x_0 \wedge x_1) \vee (x_2 \wedge (x_0 \vee x_1))$ 给出。
2. 对 $T_3^4$，上界由 8 叶深度 3 单调公式 $((x_0 \wedge x_1) \wedge (x_2 \vee x_3)) \vee ((x_2 \wedge x_3) \wedge (x_0 \vee x_1))$ 给出。下界：设 $T$ 计算 $T_3^4$。若 $\forall i \in \{0,1,2,3\}, c_T^+(i) \ge 2$，则 $L^+(T) \ge 8$。否则由 $S_4$ 对称性（经对换 $0 \leftrightarrow w$ 保持 $T_3^4$ 与 $L^+(T)$ 不变），不妨设 $c_T^+(0) = 1$。对 $w = 0$ 施用引理 3.1 得 $\alpha, \beta$：
   - 固定 $x_0 = 0$，在 $(x_1, x_2, x_3)$ 的 3 个重为 2 的向量处，$x_0$ 翻转使 $T_3^4$ 从 $0$ 升至 $1$，故 $\alpha = 1, \beta = 0$；而在 3 个重为 1 的向量处，$T_3^4(1, x_1, x_2, x_3) = 0$，故 $\alpha = 0$。于是 $\alpha|_{x_0 = 0}$ 满足 $\mathrm{MAJ}_3$ 核条件，由第 1 条与引理 2.2(4) 得 $L^{+*}(\alpha) \ge 5$；
   - 在 $(x_0=0, 1, 1, 1)$ 处 $T_3^4 = 1$，故 $\beta(0,1,1,1) = 1$，而 $\beta$ 在 3 个重为 2 的向量处为 $0$，于是 $\beta$ 在 $x_1, x_2, x_3$ 上各有上升边，得 $L^{+*}(\beta) \ge 3$。
   从而 $L^+(T) \ge 1 + 5 + 3 = 9 \ge 8$！
   对 $T_2^4$，上界由 $((x_0 \vee x_1) \wedge (x_2 \vee x_3)) \vee ((x_0 \wedge x_1) \vee (x_2 \wedge x_3))$ 给出；下界完全对偶：若 $c_T^+(0) = 1$，则 $\alpha$ 在 $x_1, x_2, x_3$ 上各有上升边（$L^{+*}(\alpha) \ge 3$），而 $\beta|_{x_0 = 0}$ 满足 $\mathrm{MAJ}_3$ 核条件（$L^{+*}(\beta) \ge 5$），同样得 $L^+(T) \ge 1 + 3 + 5 = 9 \ge 8$。$\square$

#### 定理 3.3（单调只读一次外复合的正叶精确法则，`L_plus_comp_monoReadOnce`）
设 $h : \{0,1\}^m \to \{0,1\}$ 为实质依赖全部 $m$ 个变量的单调只读一次函数（即存在规模 $m$ 的单调公式 $T_h$ 计算 $h$），$g : \{0,1\}^n \to \{0,1\}$ 为任意非常数布尔函数。则
$$
L^+(h \diamond g) = m\,L^+(g).
$$

**证明.** 上界：将 $T_h$ 的第 $i$ 片正叶替换为 $g$ 的正叶最优公式（作用于第 $i$ 块变量），因 $T_h$ 无负叶，所得公式计算 $h \diamond g$ 且正叶数恰为 $m\,L^+(g)$。下界：设 $T$ 计算 $h \diamond g$，取 $g(x^{(0)}) = 0, g(x^{(1)}) = 1$。对每个块索引 $i \in \{1,\dots,m\}$，因 $h$ 单调且实质依赖第 $i$ 位，存在固定其余 $m-1$ 位的向量 $w$ 满足 $h(w[i \mapsto 0]) = 0$ 且 $h(w[i \mapsto 1]) = 1$。将所有 $i' \ne i$ 的块分别赋值为 $x^{(w_{i'})}$，则 $h \diamond g$ 在第 $i$ 块上严格投影为 $g$（无取反）。由引理 2.2(4)，第 $i$ 块的正叶总数 $\ge L^+(g)$。对 $m$ 个互不相交的变量块求和即得 $L^+(T) \ge m\,L^+(g)$。$\square$

### 3.3 一般极性分裂异或复合定理

#### 定理 3.4（极性分裂异或复合定理，`formulaSize_xor_ge_two_L_plus`, `formulaSize_xor_eq`）
设 $f : \{0,1\}^n \to \{0,1\}$ 与 $g : \{0,1\}^m \to \{0,1\}$ 为作用在不相交变量集 $X, Y$ 上的任意非常数布尔函数。则
$$
L(f \oplus g) \ge 2\,L^+(f) + 2\,L^+(g).
$$
特别地，若 $L^+(f) = L(f)$ 且 $L^+(g) = L(g)$，则严格等式成立：
$$
L(f \oplus g) = 2\,L(f) + 2\,L(g), \qquad
L(\mathrm{XOR}_2 \diamond f) = 4\,L(f).
$$

**证明.** 设 $T$ 为计算 $f \oplus g$ 的任意德摩根公式，取 $f(x^{(0)}) = 0, f(x^{(1)}) = 1$ 以及 $g(y^{(0)}) = 0, g(y^{(1)}) = 1$。
- 将 $Y := y^{(0)}$ 固定，则 $(f \oplus g)|_{Y = y^{(0)}} = f$，由引理 2.2(4) 得 $\sum_{x \in X} c_T^+(x) \ge L^+(f)$；
- 将 $Y := y^{(1)}$ 固定，则 $(f \oplus g)|_{Y = y^{(1)}} = \neg f$，由引理 2.2(4)（对 $\neg T$）得 $\sum_{x \in X} c_T^-(x) \ge L^+(f)$；
- 同理，分别固定 $X := x^{(0)}$ 与 $X := x^{(1)}$ 得 $\sum_{y \in Y} c_T^+(y) \ge L^+(g)$ 与 $\sum_{y \in Y} c_T^-(y) \ge L^+(g)$。

因为 $X \cap Y = \emptyset$ 且对每个变量 $c_T(v) = c_T^+(v) + c_T^-(v)$，直接相加即得
$$
|T| = \sum_{x \in X} \bigl(c_T^+(x) + c_T^-(x)\bigr) + \sum_{y \in Y} \bigl(c_T^+(y) + c_T^-(y)\bigr) \ge 2\,L^+(f) + 2\,L^+(g).
$$
当 $L^+(f) = L(f)$ 且 $L^+(g) = L(g)$ 时，显式上界公式 $(T_f \vee T_g) \wedge (\neg T_f \vee \neg T_g)$ 的规模恰为 $2L(f) + 2L(g)$，上下界精确闭合。令 $g = f$ 得 $L(\mathrm{XOR}_2 \diamond f) = 4L(f)$。$\square$

---

## 4. 反向奇偶—多数与奇偶—阈值双参数无穷族及其精确 KRW 深度

将第 3 节的极性分裂机制与投影限制引理（右复合任意只读一次函数 $L(F \diamond h'_r) = r\,L(F)$，见 `Symmetry.lean` 中 `comp_readOnce_formula_size`）结合，立得一系列非单调反向复合无穷族的精确公式规模与精确深度。

#### 推论 4.1（单文字与一般只读一次函数的异或多数复合）
1. `litXorMaj3_formula_size/depth`：$L(a \oplus \mathrm{MAJ}_3) = 12$，且精确深度 $d(a \oplus \mathrm{MAJ}_3) = 4$。
2. `readOnce_xor_maj3_formula_size`：对任意实质依赖全部 $m$ 个变量的只读一次函数 $h_m$（允许含负文字），
$$
L(h_m \oplus \mathrm{MAJ}_3) = 10 + 2m.
$$

**证明.** 对 (1)，因 $L^+(\mathrm{id}_1) = L(\mathrm{id}_1) = 1$ 与 $L^+(\mathrm{MAJ}_3) = L(\mathrm{MAJ}_3) = 5$，由定理 3.4 立得 $L(a \oplus \mathrm{MAJ}_3) = 12$。下界 $d \ge 4$ 由 $12 > 8 = 2^3$ 直接推出；深度 4 上界由 12 叶公式
$$
\bigl((a \vee (x_1 \wedge x_2)) \vee (x_3 \wedge (x_1 \vee x_2))\bigr) \wedge \bigl((\neg a \vee (\neg x_1 \wedge \neg x_2)) \vee (\neg x_3 \wedge (\neg x_1 \vee \neg x_2))\bigr)
$$
实现（利用自对偶性 $\neg \mathrm{MAJ}_3(X) = \mathrm{MAJ}_3(\neg X)$）。对 (2)，因 $h_m$ 的规模-$m$ 公式中每个变量恰出现一次，通过逐变量极性翻转（NPN 不变性，见 `readOnce_exists_flip_mono`）可将 $h_m$ 等价化为单调只读一次函数 $\tilde{h}_m$，由定理 3.3 得 $L^+(\tilde{h}_m) = m = L(\tilde{h}_m)$，再由定理 3.4 立得 $L(h_m \oplus \mathrm{MAJ}_3) = 2m + 10$。$\square$

#### 定理 4.2（反向复合精确交换律：$\mathrm{XOR}_2 \diamond \mathrm{MAJ}_3$ 与 $\mathrm{IP}_4 \diamond \mathrm{MAJ}_3$）
1. `xor2_comp_maj3_formula_size/depth`：
$$
L(\mathrm{XOR}_2 \diamond \mathrm{MAJ}_3) = 20 = L(\mathrm{MAJ}_3 \diamond \mathrm{XOR}_2), \qquad
d(\mathrm{XOR}_2 \diamond \mathrm{MAJ}_3) = 5 = d(\mathrm{MAJ}_3 \diamond \mathrm{XOR}_2).
$$
2. `ip4_comp_maj3_formula_size/depth`：对 $\mathrm{IP}_4 = \mathrm{XOR}_2 \diamond \mathrm{AND}_2$，
$$
L(\mathrm{IP}_4 \diamond \mathrm{MAJ}_3) = 40 = L(\mathrm{MAJ}_3 \diamond \mathrm{IP}_4), \qquad
d(\mathrm{IP}_4 \diamond \mathrm{MAJ}_3) = 6 = d(\mathrm{MAJ}_3 \diamond \mathrm{IP}_4).
$$

**证明.** 由定理 3.2 与 3.4 立得 $L(\mathrm{XOR}_2 \diamond \mathrm{MAJ}_3) = 4 \cdot 5 = 20$；结合 $d(\mathrm{XOR}_2) \le 2$、$d(\mathrm{MAJ}_3) = 3$ 与 $20 > 16 = 2^4$，得 $d(\mathrm{XOR}_2 \diamond \mathrm{MAJ}_3) = 5$。对 $\mathrm{IP}_4 \diamond \mathrm{MAJ}_3 = \mathrm{XOR}_2 \diamond (\mathrm{AND}_2 \diamond \mathrm{MAJ}_3)$，由定理 3.3 知 $L^+(\mathrm{AND}_2 \diamond \mathrm{MAJ}_3) = 2 \cdot 5 = 10 = L(\mathrm{AND}_2 \diamond \mathrm{MAJ}_3)$，再由定理 3.4 得 $L = 4 \cdot 10 = 40$；由 $d(\mathrm{IP}_4) \le 3$、$d(\mathrm{MAJ}_3) = 3$ 与 $40 > 32 = 2^5$，得 $d = 6$。注：上述右端的正向复合等号 $L(\mathrm{MAJ}_3 \diamond \mathrm{XOR}_2) = 20$、$d(\mathrm{MAJ}_3 \diamond \mathrm{XOR}_2) = 5$ 以及 $L(\mathrm{MAJ}_3 \diamond \mathrm{IP}_4) = 40$、$d(\mathrm{MAJ}_3 \diamond \mathrm{IP}_4) = 6$ 引自配套工作 `maj3-formula-size`，本项目的 Lean 4 定理形式化核验的是左端反向复合的精确值。$\square$

#### 定理 4.3 与 定理 4.4（双参数反向无穷族：超谱比值 $5/4$ 与 $4/3$ 及精确 KRW 深度可加性）
设 $h_m : \{0,1\}^m \to \{0,1\}$ 为任意单调只读一次函数（$m \ge 1$），$h'_r : \{0,1\}^r \to \{0,1\}$ 为任意只读一次函数（$r \ge 1$）。则：
1. **反向奇偶—多数双参数族**（`revFamily_maj3_formula_size`）：
$$
L\bigl((\mathrm{XOR}_2 \diamond h_m \diamond \mathrm{MAJ}_3) \diamond h'_r\bigr) = 20mr, \qquad
\frac{L}{\operatorname{Adv}^{\pm 2}} = \frac{20mr}{16mr} = \frac{5}{4}.
$$
2. **反向奇偶—门限双参数族**（`revFamily_thr3_4_formula_size`，突破 $5/4$ 至 $4/3$）：
$$
L\bigl((\mathrm{XOR}_2 \diamond h_m \diamond T_3^4) \diamond h'_r\bigr) = 32mr, \qquad
\frac{L}{\operatorname{Adv}^{\pm 2}} = \frac{32mr}{24mr} = \frac{4}{3} > \frac{5}{4}.
$$
（外部基准注：对于 4 变量单调门限函数 $T_3^4$，由 [7, 8] 知 $\operatorname{Adv}^{\pm}(T_3^4) = \sqrt{6}$，故 $\operatorname{Adv}^{\pm}(T_3^4)^2 = 6$，从而 $\operatorname{Adv}^{\pm}((\mathrm{XOR}_2 \diamond h_m \diamond T_3^4) \diamond h'_r)^2 = 4 \cdot m \cdot 6 \cdot r = 24mr$；该外部基准仅作对照，不参与证明。）
3. **平衡二叉树上的精确 KRW 深度可加性**（`revFamily_maj3_formula_depth`, `revFamily_thr3_4_formula_depth`）：当 $m = 2^k, r = 2^l$ 且 $d(h_{2^k}) \le k, d(h'_{2^l}) \le l$ 时，
$$
d\bigl((\mathrm{XOR}_2 \diamond h_{2^k} \diamond \mathrm{MAJ}_3) \diamond h'_{2^l}\bigr) = 5 + k + l = d(\mathrm{XOR}_2) + d(h_{2^k}) + d(\mathrm{MAJ}_3) + d(h'_{2^l}),
$$
且将 $\mathrm{MAJ}_3$ 换为 $T_3^4$ 后精确深度同样为 $5 + k + l$。

**证明.** 记 $g \in \{\mathrm{MAJ}_3, T_3^4\}$，由定理 3.2 有 $L^+(g) = L(g)$。由定理 3.3 得 $L^+(h_m \diamond g) = m\,L(g)$，同时次可乘上界给出 $L(h_m \diamond g) \le m\,L(g)$，故 $L^+(h_m \diamond g) = L(h_m \diamond g) = m\,L(g)$。再由定理 3.4 得 $L(\mathrm{XOR}_2 \diamond h_m \diamond g) = 4m\,L(g)$。最后由投影限制引理（`comp_readOnce_formula_size`）右复合 $h'_r$ 严格乘以 $r$，得 $4mr\,L(g)$（$20mr$ 与 $32mr$）。对于精确深度，上界由深度次可加性给得 $d \le 2 + k + 3 + l = 5 + k + l$；下界由 $2^{4 + k + l} = 16 \cdot 2^k \cdot 2^l < 20 \cdot 2^k \cdot 2^l < 32 \cdot 2^k \cdot 2^l = L \le 2^d$ 立即迫使 $d \ge 5 + k + l$。$\square$

---

## 5. 深度 3 樱桃奇偶屏障与 $J_6$ 的极小元数否定—深度严格分离

当一个函数的精确规模满足 $L(f) \le 2^k$ 时，平凡下界 $d(f) \ge \lceil \log_2 L(f) \rceil$ 失效，无法判断 $d(f) \le k$ 还是 $d(f) \ge k + 1$。本节引入**满深度 3 树的樱桃奇偶屏障**，首先对 6 变量函数 $\mathrm{MAJ}_3(Y) \vee (z_1 \wedge (z_2 \vee z_3))$ 给出规模恰等于 $2^3 = 8$ 但深度严格为 4 的极简纯组合证明，然后应用于阶梯函数 $J_6$ 确立其极小元数（$n = 6$）单调与非单调深度严格分离。

### 5.1 樱桃奇偶抽取与结构消除引理

称深度为 1 的子树 $(\ell_1 \star \ell_2)$（两个叶子共父门）为一个**樱桃（cherry）**。对任意满深度 3 公式 $T$（即 $d(T) \le 3$ 且 $|T| = 8$），由 $|S| \le 2^{d(S)}$ 逐层分解知 $T$ 恰为四棵深度为 1 的樱桃树经三道顶层门拼成的满二叉树。由此立得：

#### 引理 5.1（深度 3 樱桃奇偶抽取与吸收消除，`exists_mixed_cherry_of_depth3_odd`, `varCountSum_restrict_lt_of_kills`, `eval_indep_of_unique_in_cherry`）
1. **混合樱桃存在性**：设 $T \in \mathcal{F}(V)$ 满足 $d(T) \le 3$ 与 $|T| = 8$，$U \subseteq V$ 满足 $\sum_{x \in U} c_T(x)$ 为**奇数**。则 $T$ 必包含一棵混合樱桃子树 $(\ell_u \star \ell_v)$，其中 $\ell_u$ 属于 $U$ 且 $\ell_v$ 属于 $V \setminus U$。
2. **吸收减叶**：若部分赋值 $\rho$ 使 $T|_\rho$ 非常数，且 $\rho$ 使混合樱桃中的 $\ell_v$ 取父门 $\star$ 的吸收值（$\wedge$ 为 $0$，$\vee$ 为 $1$），则该樱桃整体坍缩为常数，导致 $\sum_{x \in U} c_{T|_\rho}(x) \le \sum_{x \in U} c_T(x) - 1$。
3. **唯一叶子屏蔽**：若 $c_T(u) = 1$ 且 $u$ 的唯一叶子位于樱桃 $(\ell_u \star \ell_v)$ 中，则对任意使 $\ell_v$ 取吸收值的赋值 $\alpha$，均有 $[T](\alpha[u \mapsto 0]) = [T](\alpha[u \mapsto 1])$。

### 5.2 命题 5.1（深度 3 樱桃奇偶屏障，`maj3OrAndOr_formula_size`, `maj3OrAndOr_formula_depth`）

考虑 6 变量单调函数 $F_6(y_1, y_2, y_3, z_1, z_2, z_3) := \mathrm{MAJ}_3(y_1, y_2, y_3) \vee (z_1 \wedge (z_2 \vee z_3))$。则：
$$
L(F_6) = 8 = 2^3, \qquad \text{但} \qquad d(F_6) = 4.
$$

**证明.** 规模与深度上界直接由 8 叶深度 4 公式 $\mathrm{MAJ}_3(Y) \vee (z_1 \wedge (z_2 \vee z_3))$ 给出。对于规模下界，限制 $Z := (0,0,0)$ 得 $F_6|_{Z=000} = \mathrm{MAJ}_3(Y)$，故 $c_T(Y) \ge 5$；又 $F_6$ 实质依赖 $z_1, z_2, z_3$（分别在 $(000, \cdot, 1, 0)$ 与 $(000, 1, \cdot, 0)$、$(000, 1, 0, \cdot)$ 处翻转），故 $c_T(z_j) \ge 1$，合计 $|T| \ge 5 + 3 = 8$。

反设存在公式 $T$ 满足 $[T] = F_6$ 且 $d(T) \le 3$。则 $8 \le |T| \le 2^3 = 8$，故 $|T| = 8$、$c_T(Y) = 5$（奇数！）且 $c_T(z_1) = c_T(z_2) = c_T(z_3) = 1$。由引理 5.1(1)，$T$ 含一棵混合樱桃 $(\ell_y \star \ell_z)$，其中 $y \in Y, z \in Z$。记 $t \in \{0,1\}$ 为使 $\ell_z(t) = \operatorname{absorb}(\star)$ 的布尔值。定义 $Z$-赋值 $\rho$ 如下：
- 若 $t = 0$，令 $(z_1, z_2, z_3) := (0,0,0)$；
- 若 $t = 1$，仅令 $z := 1$，其余两个 $Z$-变量置为 $0$。

容易核对：无论 $z \in \{z_1, z_2, z_3\}$ 与 $t \in \{0,1\}$ 取何值，该赋值 $\rho$ 均满足 $z_1 \wedge (z_2 \vee z_3) = 0$，因此 $F_6|_\rho = \mathrm{MAJ}_3(Y)$！另一方面，在 $\rho$ 下 $\ell_z$ 取吸收值，由引理 5.1(2) 知限制后的公式 $T' = T|_\rho$ 满足 $c_{T'}(Y) \le 4 < 5 = L(\mathrm{MAJ}_3)$，矛盾！故 $d(F_6) = 4$。$\square$

### 5.3 $J_5$ 与 $J_6$ 的精确规模及 $J_6$ 的单否定深度 4 构造

定义 5 变量与 6 变量阶梯函数：
$$
J_5(a, b, z_1, z_2, z_3) := \mathrm{MAJ}_3\bigl(a, b, \mathrm{MAJ}_3(Z)\bigr), \qquad
J_6(a, p, q, z_1, z_2, z_3) := \mathrm{MAJ}_3\bigl(a, p \wedge q, \mathrm{MAJ}_3(Z)\bigr),
$$
以及 $J_6$ 的布尔对偶 $J_6^d(a, p, q, z_1, z_2, z_3) = \mathrm{MAJ}_3(a, p \vee q, \mathrm{MAJ}_3(Z))$。

#### 命题 5.2（$J_5, J_6$ 的精确规模与 $d(J_6) = 4$，`j5_formula_size`, `j6_formula_size`, `j6_monoFormulaSize`, `j6_formula_depth`, `j6d_formula_depth`）
1. $L(J_5) = 9$ 且 $L(J_6) = L_m(J_6) = 11$。
2. 存在仅含**单处负文字**（$\neg z_2$）的 16 叶深度 4 德摩根公式计算 $J_6$：
$$
\begin{aligned}
T_{16}^{(4)} := \Bigl(\bigl((a \wedge z_1) \vee (p \wedge q)\bigr) &\wedge \bigl((a \vee z_1) \wedge (z_2 \vee z_3)\bigr)\Bigr) \\
\vee\ \Bigl(\bigl((a \wedge z_2) \vee (p \wedge q)\bigr) &\wedge \bigl((a \vee z_2) \wedge (\neg z_2 \vee z_3)\bigr)\Bigr),
\end{aligned}
$$
从而精确非单调深度为 $d(J_6) = d(J_6^d) = 4$。

**证明.**
1. **利用引理 3.1 的极简规模证明**：
   - 对 $J_5$：9 叶单调公式 $(a \wedge b) \vee ((a \vee b) \wedge \mathrm{MAJ}_3(Z))$ 给出上界。设 $T$ 计算 $J_5$。若 $c_T(a) \ge 2$ 且 $c_T(b) \ge 2$，则联合 $J_5|_{a=1,b=0} = \mathrm{MAJ}_3(Z)$ 得 $|T| \ge 2 + 2 + 5 = 9$。若 $c_T(a) \le 1$，则因 $a$ 有上升边知 $c_T^+(a) = 1$；对 $a$ 施用引理 3.1 得 $\alpha, \beta$，易验 $\alpha$ 在 $b$ 上有上升边且 $\alpha|_{a=b=0}$ 含 $\mathrm{MAJ}_3(Z)$ 核（$L^{+*}(\alpha) \ge 1+5=6$），$\beta$ 在 $b$ 上有上升边且 $\beta|_{a=0,b=1}$ 含 $\mathrm{MAJ}_3(Z)$ 核（$L^{+*}(\beta) \ge 1+5=6$），故 $|T| \ge L^+(T) \ge 1 + 6 + 6 = 13 \ge 9$。对称处理 $c_T(b) \le 1$ 即证 $L(J_5) = 9$。
   - 对 $J_6$：11 叶深度 5 单调公式 $(a \wedge (p \wedge q)) \vee ((a \vee (p \wedge q)) \wedge \mathrm{MAJ}_3(Z))$ 给出 $L(J_6) \le L_m(J_6) \le 11$。下界：设 $T$ 计算 $J_6$。若 $c_T(a), c_T(p), c_T(q) \ge 2$，结合 $J_6|_{a=1,p=q=0} = \mathrm{MAJ}_3(Z)$ 得 $|T| \ge 2 + 2 + 2 + 5 = 11$。若 $c_T(a) \le 1$，由引理 3.1 得 $L^{+*}(\alpha) \ge 1 + 1 + 5 = 7$ 与 $L^{+*}(\beta) \ge 1 + 1 + 5 = 7$，故 $|T| \ge 1 + 7 + 7 = 15 \ge 11$。若 $c_T(p) \le 1$，令 $q := 1$ 限制得计算 $J_5(a, p, Z)$ 且 $c_{T'}(p) \le 1$ 的公式 $T'$，由前段 $J_5$ 结论立得 $|T| \ge |T'| \ge 13 \ge 11$。$c_T(q) \le 1$ 同理。
2. **深度 4 单否定恒等式**：记 $B := p \wedge q$。利用一般 1-否定 MUX—$\mathrm{MAJ}_3$ 恒等式：
   - 当 $z_2 = 0$ 时，$\neg z_2 \vee z_3 = 1$ 且 $a \wedge z_2 = 0$，右支简化为 $B \wedge a = a \wedge p \wedge q$；左支简化为 $((a \wedge z_1) \vee B) \wedge (a \vee z_1) \wedge z_3 = \mathrm{MAJ}_3(a, B, z_1) \wedge z_3$。两支取或恰得 $(a \wedge B) \vee (\mathrm{MAJ}_3(a, B, z_1) \wedge z_3) = \mathrm{MAJ}_3(a, B, z_1 \wedge z_3) = J_6|_{z_2=0}$！
   - 当 $z_2 = 1$ 时，$z_2 \vee z_3 = 1$ 且 $\neg z_2 \vee z_3 = z_3$，左支简化为 $\mathrm{MAJ}_3(a, B, z_1)$，右支简化为 $((a \vee B) \wedge z_3)$。两支取或恰得 $\mathrm{MAJ}_3(a, B, z_1 \vee z_3) = J_6|_{z_2=1}$！
   因此 $[T_{16}^{(4)}] = J_6$，且 $d(T_{16}^{(4)}) = 4$（深度下界由 $L(J_6) = 11 > 8 = 2^3$ 直接给出）。取对偶公式 $(T_{16}^{(4)})^d$ 得 $d(J_6^d) = 4$。$\square$

### 5.4 定理 5.3（$J_6$ 的精确单调深度 $d_m(J_6) = 5$ 与极小元数严格分离）

#### 定理 5.3（`j6_monoFormulaDepth`, `j6_depth_lt_monoDepth`, `j6_complete_profile`）
$$
d_m(J_6) = 5, \qquad \text{从而} \qquad d(J_6) = 4 < 5 = d_m(J_6).
$$

**证明结构（纯组合樱桃奇偶排斥 + Lean 内核 Pareto 深度 2 支配核验）.**
单调深度上界 $d_m(J_6) \le 5$ 已由 11 叶单调公式给出。反设存在深度 $\le 4$ 的单调公式 $T$ 计算 $J_6$。因 $L(J_6) = 11 > 1$，$T = A \star B$，其中 $A, B$ 为深度 $\le 3$ 的单调公式。
- 若 $\star = \vee$，则 $A \le J_6, B \le J_6$ 且 $A \vee B = J_6$；
- 若 $\star = \wedge$，则对偶公式 $T^d = A^d \vee B^d$ 为两个深度 $\le 3$ 单调公式之或，满足 $A^d \le J_6^d, B^d \le J_6^d$ 且 $A^d \vee B^d = J_6^d$。

因此只需证明：无论是 $J_6$（7 个极小项：$apq$、行 $R_a = \{az_1z_2, az_1z_3, az_2z_3\}$ 与行 $R_{pq} = \{pqz_1z_2, pqz_1z_3, pqz_2z_3\}$）还是 $J_6^d$（11 个极小项：$ap, aq$ 以及 $3 \times 3$ 网格 $\{a, p, q\} \times \{z_1z_2, z_1z_3, z_2z_3\}$），都不能表为两个深度 $\le 3$ 单调公式之或。

**第一步（纯组合樱桃奇偶排斥引理）**：
1. **`j6_mono_d3_rowA_exclusive`**：任意满足 $S \le J_6$ 的深度 $\le 3$ 单调公式 $S$，若覆盖 $R_a$ 的全部 3 个极小项，则必然漏掉 $apq$ 且漏掉 $R_{pq}$ 的全部 3 个极小项。
   *证明*：反设 $S$ 还覆盖 $apq$ 或 $R_{pq}$ 中某项。则限制 $a=1, p=q=0$ 得 $S|_{1,0,0} = \mathrm{MAJ}_3(Z)$，故 $c_S(Z) \ge 5$；又 $S$ 实质依赖 $a, p, q$，故 $c_S(a), c_S(p), c_S(q) \ge 1$。由 $|S| \le 2^3 = 8$ 迫使 $|S| = 8$、$c_S(a) = c_S(p) = c_S(q) = 1$ 且 $c_S(Z) = 5$（奇数）。由引理 5.1(1) 存在单调混合樱桃 $(u \star z)$（$u \in \{a,p,q\}, z \in Z$）：
   - 若 $\star = \wedge$ 且 $u \in \{p, q\}$，赋值 $(1, 0, 0)$ 使 $u \wedge z = 0$ 吸收消去 $z$，与 $S|_{1,0,0} = \mathrm{MAJ}_3(Z)$ 需 5 片 $Z$-叶矛盾；
   - 若 $\star = \wedge$ 且 $u = a$，因 $c_S(a) = 1$，在 $R_a$ 中满足 $z = 0$ 的那个极小项处由引理 5.1(3) 得 $S$ 与 $a$ 无关，导出 $S(0,0,0, \dots) = 1$，矛盾于 $S \le J_6$；
   - 若 $\star = \vee$，当 $u = a, p, q$ 时分别取赋值 $(1,0,0)$、$(1,1,0)$、$(1,0,1)$，均有 $J_6$ 限制为 $\mathrm{MAJ}_3(Z)$ 且 $u \vee z = 1$ 吸收消去 $z$，导致 $Z$-叶数 $\le 4$，矛盾！
2. **`j6_mono_d3_rowPQ_exclusive`**：对称地，任意满足 $S \le J_6$ 的深度 $\le 3$ 单调公式 $S$，若覆盖 $R_{pq}$ 的全部 3 个极小项，则必漏掉 $apq$ 与全部 $R_a$（证明同上：对 $p \wedge z, q \wedge z$ 利用唯一叶屏蔽，对 $a \vee z$ 在 $z = 1$ 处利用唯一叶屏蔽，对其余情形在 $(0,1,1)$ 处吸收消去 $z$）。
3. **`j6d_mono_d3_no_full_row_all_rows`**：任意满足 $S \le J_6^d$ 的深度 $\le 3$ 单调公式 $S$，不能覆盖某一行 $r \in \{a, p, q\}$ 的全部 3 个网格项的同时还触及另外两行各至少一项（证明完全统一：限制行 $r$ 为 $1$、另两行为 $0$ 得 $c_S(Z) \ge 5$，三行均触及得 $c_S(a)=c_S(p)=c_S(q)=1$、$c_S(Z)=5$；混合樱桃 $(u \star z)$ 当 $u=r, \star=\vee$ 或 $u \ne r, \star=\wedge$ 时在行-$r$ 限制下吸收消去 $z$；当 $u=r, \star=\wedge$ 时在行 $r$ 中 $z=0$ 项处唯一叶屏蔽矛盾；当 $u \ne r, \star=\vee$ 时在 $Z = 111$ 处唯一叶屏蔽导致 $S(0,0,0,1,1,1) = 1$ 矛盾！）。

**第二步（深度 3 覆盖二分引理与内核 Pareto 支配核验）**：
将任意深度 $\le 3$ 单调公式 $S$ 映射为其在极小项集与极大零点集上的位掩码对 $(u, v)$：
- **引理 `j6_mono_d3_cover_apq`**：若单调深度 $\le 3$ 公式 $S \le J_6$ 覆盖 $apq$，则 $S$ 必然漏掉全部 $R_a$ 或漏掉全部 $R_{pq}$。
- **引理 `j6d_mono_d3_cover_ap`**：若单调深度 $\le 3$ 公式 $S \le J_6^d$ 覆盖 $ap$，则必满足二者之一：
  (i) $S$ 漏掉某整行 $u \in \{a, p, q\}$ 且在另外两行各漏掉至少一个网格项；或
  (ii) $S$ 漏掉 $aq$ 且至少漏掉两整列（至多触及一列）。

在 Lean 4 内核中，任意 6 变量单调深度 $\le 1$ 公式恰对应 36 个 $(u, v)$ 位掩码（`mono_d1_mem_d1J6`, `mono_d1_mem_d1J6d`）。进一步，任何覆盖基点（$apq$ 或 $ap$）的单调深度 $\le 2$ 公式的 $(u, v)$ 掩码均被大小为 70（对 $J_6$）或 49（对 $J_6^d$）的 Pareto 支配表所支配；而满足 $v = 0$ 的单调深度 $\le 2$ 公式被大小为 7（对 $J_6$）或 19（对 $J_6^d$）的极小项支配表所支配。由于两项性质均对 $u$ 向下封闭，在 Lean 内核以纯 `decide`（无 `native_decide`）验证 8 条有限位运算命题即得上述两条覆盖二分引理。

**第三步（组合收尾）**：
- **排除 $J_6 = A \vee B$**（`j6_not_or_two_mono_d3`）：不失一般性设 $A$ 覆盖 $apq$。由 `rowA_exclusive` 与 `rowPQ_exclusive` 知 $A$ 在 $R_a$ 与 $R_{pq}$ 中各至少漏一项，故 $B$ 同时触及 $R_a$ 与 $R_{pq}$。再由 `cover_apq`，$A$ 必漏掉整个 $R_a$（于是 $B$ 覆盖整个 $R_a$ 并触及 $R_{pq}$，与 `rowA_exclusive` 矛盾）或漏掉整个 $R_{pq}$（于是 $B$ 覆盖整个 $R_{pq}$ 并触及 $R_a$，与 `rowPQ_exclusive` 矛盾）！
- **排除 $J_6^d = A \vee B$**（`j6d_not_or_two_mono_d3`）：不失一般性设 $A$ 覆盖 $ap$，对 $A$ 施用 `cover_ap`：
  - 若 $A$ 满足 (i)，则 $B$ 覆盖被 $A$ 漏掉的整行 $u$ 且在另两行各触及至少一项，直接与 `j6d_mono_d3_no_full_row_all_rows` 矛盾！
  - 若 $A$ 满足 (ii)，则 $B$ 覆盖 $aq$ 且完整覆盖两整列（6 个网格项，从而触及全部三行与两列）。将 $B$ 中的变量 $p \leftrightarrow q$ 对换得到 $B' \le J_6^d$ 覆盖 $ap$ 且仍触及全部三行与两列，同时违背 (i) 与 (ii)，与 `cover_ap` 矛盾！

综上，$d_m(J_6) = 5 > 4 = d(J_6)$。$\square$

---

## 6. Lean 4 形式化架构与公理审计对应表

本项目位于 `E:\Process\dsh-workspaces\krw-polarity-depth\`，采用纯 Lean 4 `v4.37.0-rc1`（零 Mathlib、零外部依赖），总编译时间约 12 秒，全部 33 条顶层定理在 `Audit.lean` 中的 `#print axioms` 输出均为 `[propext, Classical.choice, Quot.sound]`：

| 文件模块 | 对应本文章节与核心定理 |
| :--- | :--- |
| `KrwPolarityDepth/Defs.lean` | 第 2 节：标准与单调德摩根公式、$L, d, L_m, d_m, L^+, L^{+*}$、纯语法限制 `restrict` 与全部目标函数 |
| `KrwPolarityDepth/Symmetry.lean` | 第 2 节：引理 2.2（反单调性、上升边、双极性投影下界）、NPN/对偶不变性与投影限制引理 `comp_readOnce_formula_size` |
| `KrwPolarityDepth/PositiveLeaves.lean` | 第 3 节：引理 3.1（`positive_leaf_ancestor_chain`）、定理 3.2（`L_plus_maj3/t34/t24`）、定理 3.3（`L_plus_comp_monoReadOnce`）与定理 3.4（`formulaSize_xor_ge_two_L_plus`, `formulaSize_xor_eq`, `formulaSize_comp_xor2_eq`） |
| `KrwPolarityDepth/ReverseFamilies.lean` | 第 4 节：推论 4.1、定理 4.2（`xor2/ip4_comp_maj3_formula_size/depth`）与定理 4.3/4.4（`revFamily_maj3/thr3_4_formula_size/depth`） |
| `KrwPolarityDepth/DepthBarriers.lean` | 第 5 节：引理 5.1、命题 5.1（`maj3OrAndOr_formula_size/depth`）、命题 5.2（`j5/j6_formula_size`, `j6_formula_depth`）与定理 5.3（`j6_monoFormulaDepth`, `j6_depth_lt_monoDepth`） |
| `KrwPolarityDepth/MainTheorems.lean` & `Audit.lean` | 全套 33 条顶层定理汇出与标准公理零漏洞审计 |

---

## 附录 A：独立 C++ 穷举验证的计算定理（未在 Lean 中形式化）

以下五项结果在研究阶段由独立的 bit-parallel C++17 穷举程序（位于临时研究目录 `tmp/track3_*.cpp`）在全部真值表空间上 100% 穷举验证，尚未转化为 Lean 4 形式化证明，故严格单列如下以作区分：

1. **二层迭代三元多数函数的精确 KRW 深度可加性**：
   $$
   d(\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3) = d_m(\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3) = 6 = 3 + 3.
   $$
   由于 $L(\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3) = 25 \le 32 = 2^5$，平凡对数界 $\lceil \log_2 25 \rceil = 5$ 无法区分深度 5 与深度 6。利用 $\operatorname{Aut}(\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3) = S_3 \wr S_3$（阶 1,296，203 个轨道）对 9 变量 512 位真值表上全部非单调深度 $\le 3$ 子公式作完整分支搜索（`track3_9var_nm_d5_COMPLETE.cpp`，耗时 42.4 秒），证实深度 5 的 $\vee$-$\vee$ 与 $\wedge$-$\vee$ 情形最多覆盖 12/27 个极小项，$\wedge$-$\wedge$ 情形满足半数覆盖条件的候选对为 0。该结果确认在单调自对偶迭代函数 $\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3$ 上，精确 KRW 深度可加性 $3 + 3 = 6$ 依然严格成立。
2. **$n = 6$ 为单调与非单调深度严格分离的最小元数（$n \le 5$ 锐性）**：对全部 7,579 个 5 变量非常数单调布尔函数作完整非单调与单调深度穷举（`track3_5var_mono_vs_nm_depth.cpp`），证实 $n \le 5$ 上无任何例外地恒有 $d(f) = d_m(f)$。因此定理 5.3 的 6 变量函数 $J_6$ 在变量个数与否定次数（仅 1 处）两项指标上均达到绝对极小。
3. **$J_6$ 上的精确规模—深度权衡**：对 6 变量非单调深度 4 公式穷举最小叶数（`track3_j6_size_depth.py`）给出 $L_4(J_6) = 16 > 11 = L_5(J_6)$，表明命题 5.2 中 16 叶单否定深度 4 公式在所有深度 4 非单调公式中已达最小叶数。
4. **7 变量阶梯函数的精确深度**：由 $L_4(J_6) = 16$ 及 7 变量穷举（`track3_j7_d4.cpp`）得 $d(J_7^{\wedge\wedge}) = d(J_7^{\wedge\vee}) = 5$。
5. **五元多数函数 $\mathrm{MAJ}_5$ 的同时最优规模与深度**：对 5 变量 32 位真值表穷举规模 $\le 13$ 的非单调公式（`track3_maj5_exact13.cpp`）证实 $L(\mathrm{MAJ}_5) = L_m(\mathrm{MAJ}_5) = 14$ 且 $d(\mathrm{MAJ}_5) = d_m(\mathrm{MAJ}_5) = 5$，由 `verify.py` 中已核验的 14 叶深度 5 单调公式同时达到。

---

## 参考文献

1. M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic depth*, SIAM J. Discrete Math. 3(2) (1990), 255–265.
2. M. Karchmer, R. Raz, and A. Wigderson, *Super-logarithmic depth lower bounds via the direct sum in communication complexity*, Computational Complexity 5(3–4) (1995), 191–204.
3. V. M. Khrapchenko, *A method of determining lower bounds for the complexity of $\Pi$-schemes*, Math. Notes Acad. Sci. USSR 10 (1971), 474–479.
4. B. A. Subbotovskaya, *Realizations of linear functions by formulas using $\vee, \wedge, -$*, Soviet Math. Dokl. 2 (1961), 110–112.
5. S. Laplante, T. Lee, and M. Szegedy, *The quantum adversary method and classical formula size lower bounds*, Computational Complexity 15(2) (2006), 163–196.
6. P. Høyer, T. Lee, and R. Špalek, *Negative weights make adversaries stronger*, Proc. 39th ACM STOC (2007), 526–535.
7. B. W. Reichardt, *Span programs and quantum query complexity: The general adversary bound is nearly tight for every Boolean function*, Proc. 50th IEEE FOCS (2009), 544–551; *Reflections for quantum query algorithms*, Proc. 22nd ACM-SIAM SODA (2011), 560–569.
8. B. W. Reichardt and R. Špalek, *Span-program-based quantum algorithm for evaluating formulas*, Theory of Computing 8(13) (2012), 291–319.
9. K. Ueno, *A Stronger LP Bound for Formula Size Lower Bounds via Clique Constraints*, Proc. 26th STACS (2009), 685–696 (journal version: Theoretical Computer Science 434 (2012), 87–97); *Formula Complexity of Ternary Majorities*, Proc. 18th COCOON (2012), LNCS 7434, 433–444.
10. A. Karchmer and M. Karchmer, *A Counterexample to a Strong Form of the KRW Conjecture*, arXiv:2612.41222 (December 2026).
