# 平衡递归三元多数函数的超谱指数德摩根公式下界：封闭五类块限制收缩法

**摘要.** 记 $L(f)$ 与 $L_m(f)$ 分别为计算非常数（及单调）布尔函数 $f$ 的非单调德摩根公式（基底 $\{\wedge_2, \vee_2, \neg\}$）与单调公式（基底 $\{\wedge_2, \vee_2\}$）的最小叶子数，记 $d(f)$ 为最小二元门深度（等价于确定性 Karchmer–Wigderson 通信复杂度 $D^{\mathrm{KW}}(f)$）。对 $h \ge 1$ 层的平衡递归三元多数函数 $\mathrm{BRecMAJ}_3^h := \mathrm{MAJ}_3^{\diamond h}$（变量数 $N = 3^h$），已知广义量子对抗谱界给出 $\operatorname{Adv}^{\pm}(\mathrm{BRecMAJ}_3^h)^2 = 4^h = N^{\log_3 4}$，而朴素逐层代入给出上界 $L(\mathrm{BRecMAJ}_3^h) \le L_m(\mathrm{BRecMAJ}_3^h) \le 5^h = N^{\log_3 5}$。Ueno（STACS 2009 / TCS 2012）利用带团约束与秩约束的 Karchmer–Kushilevitz–Nisan 线性规划在单调情形下研究了 $\mathrm{BRecMAJ}_3^h$，但其渐近底数仍停留在谱底数 $4$，且明确将一般非单调德摩根情形留作公开问题。

本文引入**封闭五类块分布族上的条件限制收缩法**，对任意非常数布尔函数 $f : \{0,1\}^n \to \{0,1\}$ 证明了无条件的复合公式规模下界
$$
L(f \diamond \mathrm{MAJ}_3) \ge \frac{9}{2}\, L(f), \qquad L_m(f \diamond \mathrm{MAJ}_3) \ge \frac{9}{2}\, L_m(f) \quad (\text{当 } f \text{ 单调}).
$$
该定理证明的核心是在均匀平衡块限制分布 $\mathrm{FULL}^n$ 下对局部极小公式建立精确的 $2/9$ 期望叶子收缩界（引理 4.2），而后者由一个仅含五类块分布（$\mathrm{FULL}$、$\mathrm{COND}$、$\mathrm{SINGLE}$、$\mathrm{CONST}$、$\mathrm{EMPTY}$）的条件封闭族上的普遍 $1/4$ 收缩引理（引理 4.1）封闭支撑。我们进一步构造显式单调只读一次公式族 $T_k$（规模 $3k$）、非退化混合族 $M_k$ 及多层嵌套族 $A^{(h)}$（规模 $3^h$），证明 $2/9$ 是单层 $\mathrm{FULL}^n$ 收缩引理的精确最优常数，同时 $(2/9)^h$ 是多层顶层嵌套平衡投影 $\mathrm{FULL}^{\otimes h}_{\mathrm{top}}$ 下纯语法收缩的精确渐近极限。

将上述复合定理逐层迭代，我们首次对非单调德摩根公式在指数层面突破了 $4^h$ 量子对抗谱障碍：对一切 $h \ge 1$ 无条件成立
$$
L_m(\mathrm{BRecMAJ}_3^h) \ge L(\mathrm{BRecMAJ}_3^h) \ge 5 \cdot \left(\frac{9}{2}\right)^{h-1} = \frac{10}{9}\, N^{\log_3(9/2)} \approx \frac{10}{9}\, N^{1.36907},
$$
与广义量子对抗谱界 $4^h = N^{\log_3 4} \approx N^{1.26186}$ 之间形成多项式指数分离 $(9/8)^h = N^{\log_3(9/8)} \approx N^{0.10721}$，并在 $h = 3$（27 个变量）处即给出无条件超谱通信深度下界 $d(\mathrm{BRecMAJ}_3^3) = D^{\mathrm{KW}}(\mathrm{BRecMAJ}_3^3) \ge 7 > 6 = 2h$，以及渐近超线性深度分离 $d(\mathrm{BRecMAJ}_3^h) - 2h \to \infty$。结合二层精确值 $L(\mathrm{BRecMAJ}_3^2) = 25$，常系数进一步提升至 $L(\mathrm{BRecMAJ}_3^h) \ge 25 \cdot (9/2)^{h-2}$（$h \ge 2$），从而 $L(\mathrm{BRecMAJ}_3^3) \ge 113$、$L(\mathrm{BRecMAJ}_3^4) \ge 509$、$L(\mathrm{BRecMAJ}_3^5) \ge 2291$。此外，本文对 Ueno（STACS 2009）的 $S_h^{\mathrm{mon}}$ 通信子矩阵方法进行了精确审计，揭示了其在 $h = 2$ 处的 24 叶协议上限障碍以及会议版式 (6.2) 在 $h \ge 3$ 时的对偶可行性缺口。本文的核心定理 1.1、定理 1.2(1) 与定理 1.3 已在纯 Lean 4（`v4.37.0-rc1`，零外部依赖、零 `sorry`、仅依赖标准内核公理）中完成完整机器形式化与审计；定理 1.2(2)–(3) 及第 6.2 节由本文手稿证明并经独立脚本 `verify.py` 核验。

## 1. 引言与主要定理

德摩根公式规模 $L(f)$ 与布尔函数复合 $f \diamond g$ 的关系处于公式复杂度理论、量子查询复杂度与 Karchmer–Wigderson（KW）通信复杂度交叉的核心位置。设 $f : \{0,1\}^n \to \{0,1\}$ 与 $g : \{0,1\}^m \to \{0,1\}$ 为布尔函数，定义其不相交块复合 $f \diamond g : \{0,1\}^{nm} \to \{0,1\}$ 为
$$
(f \diamond g)\bigl(X^{(1)}, \dots, X^{(n)}\bigr) := f\bigl(g(X^{(1)}), \dots, g(X^{(n)})\bigr),
$$
其中 $X^{(1)}, \dots, X^{(n)} \in \{0,1\}^m$ 作用在 $n$ 个两两不相交的输入块上。特别地，令 $\mathrm{MAJ}_3(x_0, x_1, x_2) := (x_0 \wedge x_1) \vee (x_2 \wedge (x_0 \vee x_1))$ 为三元多数函数，归纳定义 $h$ 层平衡递归三元多数函数 $\mathrm{BRecMAJ}_3^h : \{0,1\}^{3^h} \to \{0,1\}$ 为
$$
\mathrm{BRecMAJ}_3^0(x) := x, \qquad \mathrm{BRecMAJ}_3^{h+1} := \mathrm{BRecMAJ}_3^h \diamond \mathrm{MAJ}_3.
$$
该函数在 Valiant（1984）关于多数函数 $O(n^{5.3})$ 规模单调公式的经典概率构造 [14] 中扮演放大器角色，同时也是检验量子对抗谱界能否刻画经典公式规模的核心基准函数。

由 Laplante、Lee 与 Szegedy [8] 及 Høyer、Lee 与 Špalek [5] 的谱下界定理，对任意布尔函数 $f$ 均有 $L(f) \ge \operatorname{Adv}^{\pm}(f)^2$，其中 $\operatorname{Adv}^{\pm}(f)$ 为广义（含负权）量子对抗界。结合 Reichardt 与 Špalek [10, 11] 对 $\mathrm{MAJ}_3$ 张成程序与复合乘法性的刻画，已有精确等式
$$
\operatorname{Adv}^{\pm}(\mathrm{MAJ}_3) = 2, \qquad \operatorname{Adv}^{\pm}(\mathrm{BRecMAJ}_3^h)^2 = 4^h = N^{\log_3 4} \approx N^{1.26186} \quad (N = 3^h).
$$
另一方面，将 5 叶最优公式 $\mathrm{MAJ}_3(x_0, x_1, x_2)$ 逐层代入即得平凡上界 $L(\mathrm{BRecMAJ}_3^h) \le L_m(\mathrm{BRecMAJ}_3^h) \le 5^h = N^{\log_3 5} \approx N^{1.46497}$。尽管单层函数已呈现严格超谱比值 $L(\mathrm{MAJ}_3) / \operatorname{Adv}^{\pm}(\mathrm{MAJ}_3)^2 = 5/4$，但并非所有超谱函数在迭代复合下都能保持高于谱底数的指数：例如三元奇偶校验满足 $L(\mathrm{PARITY}_3) = 10 > 9 = \operatorname{Adv}^{\pm}(\mathrm{PARITY}_3)^2$，而 Yablonskii [15] 早已证明 $L(\mathrm{PARITY}_3 \diamond \mathrm{PARITY}_3) = L(\mathrm{PARITY}_9) \le 88 < 100$，渐近上仍有 $L(\mathrm{PARITY}_{3^h}) = \Theta(9^h)$，其超谱指数完全坍缩回谱底数 $9$。因此，确定 $L(\mathrm{BRecMAJ}_3^h)$ 与 $L_m(\mathrm{BRecMAJ}_3^h)$ 是否具有严格大于 $4$ 的指数底数，成为极具代表性的公开问题。

此前围绕 $\mathrm{BRecMAJ}_3^h$ 的研究主要停留在单调通信矩阵子块或有限层精确分析。Ueno [13] 强化了 Karchmer–Kushilevitz–Nisan [6] 的分式覆盖线性规划，在单调情形下声称得到 $L_m(\mathrm{BRecMAJ}_3^2) \ge 20$ 与 $L_m(\mathrm{BRecMAJ}_3^h) \ge 4^h + \frac{13}{36}(8/3)^h = (1 + o(1))4^h$，其指数底数仍为 $4$，且文中明确指出由于非单调通信矩阵中极小项与极大项不再形成单色单元素格，其方法不能直接推广到非单调德摩根公式。在我们的配套工作 `maj3-formula-size` 中，通过纯组合路径起源演算确立了 $h = 2$ 的精确非单调规模 $L(\mathrm{BRecMAJ}_3^2) = L_m(\mathrm{BRecMAJ}_3^2) = 25$，但该刚性方法高度依赖二层局部计数，尚不能直接推广到任意高度 $h$。

本文通过完全不同的随机块限制方法解决了任意高度 $h$ 的指数分离问题。不同于 Subbotovskaya [12] 与 Håstad [3] 针对独立单比特随机限制 $\mathcal{R}_p$ 的收缩分析，我们构造作用于每个三变量块 $B_i = \{x_{i,0}, x_{i,1}, x_{i,2}\}$ 上的**平衡块限制分布** $\mathrm{FULL}$：每块以等概率 $1/6$ 选定一个自由变量并给其余两个变量赋予相反常量 $\{0,1\}$，从而精确地将 $\mathrm{MAJ}_3(B_i)$ 投影为该块唯一自由变量上的恒等函数。然而，对公式顶部门剥离一个叶子文字时，非吸收事件的条件化会破坏块内均匀性。本文的关键发现是：将该条件化过程沿局部极小公式树递归展开，所有可能出现的块条件分布自动封闭在一个仅含五类状态的小族 $\mathcal{D}_5$ 内，而且在这个封闭族上普遍成立**紧的 $1/4$ 收缩律**，进而在顶层 $\mathrm{FULL}^n$ 处一步强化为**精确紧的 $2/9$ 收缩律**。

### 1.1 主要定理

#### 定理 1.1（普遍 $9/2$ 复合公式下界）
设 $n \ge 1$，$f : \{0,1\}^n \to \{0,1\}$ 为任意非常数布尔函数。则其与三元多数函数的不相交块复合满足非单调德摩根公式规模下界
$$
L(f \diamond \mathrm{MAJ}_3) \ge \frac{9}{2}\, L(f), \quad \text{即} \quad 9\, L(f) \le 2\, L(f \diamond \mathrm{MAJ}_3).
$$
进一步，若 $f$ 为非常数单调布尔函数，则单调公式规模亦满足
$$
L_m(f \diamond \mathrm{MAJ}_3) \ge \frac{9}{2}\, L_m(f), \quad \text{即} \quad 9\, L_m(f) \le 2\, L_m(f \diamond \mathrm{MAJ}_3).
$$

#### 定理 1.2（$2/9$ 收缩常数的精确紧致性与多层极限）
1. 对任意整数 $k \ge 1$，考虑 $3k$ 变量单调只读一次公式
   $$
   T_k := \bigwedge_{i=0}^{k-1} \bigl(u_i \vee (v_i \wedge w_i)\bigr), \qquad |T_k| = 3k.
   $$
   则 $T_k$ 为单调局部极小公式，且在均匀平衡块限制 $\rho \sim \mathrm{FULL}^k$ 下精确取到引理 4.2 的等号：
   $$
   \mathbb{E}_{\rho \sim \mathrm{FULL}^k}\bigl[|\operatorname{restr}(T_k, \rho)|_0\bigr] = \frac{2}{3}\, k = \frac{2}{9}\, |T_k|.
   $$
2. 即使限定公式在 $\mathrm{FULL}^{k+1}$ 的所有 $6^{k+1}$ 个实现下永不退化为常数，单调公式 $M_k := \mathrm{MAJ}_3(B_0) \wedge \bigwedge_{i=1}^k (u_i \vee (v_i \wedge w_i))$（规模 $5 + 3k$）仍满足 $\mathbb{E}[|\operatorname{restr}(M_k, \rho)|_0] = 1 + \frac{2}{3}k$，比值 $\frac{1 + 2k/3}{5 + 3k} \to \frac{2}{9}$。
3. 对任意高度 $h \ge 1$，令 $A^{(h)}$ 为 $A(u,v,w) := u \vee (v \wedge w)$ 的 $h$ 重迭代复合（规模 $|A^{(h)}| = 3^h$，单调只读一次）。在将 $\mathrm{BRecMAJ}_3^h$ 一步投影到单变量的顶层嵌套平衡限制分布 $\mathrm{FULL}^{\otimes h}_{\mathrm{top}}$ 下，恒有精确等式
   $$
   \mathbb{E}_{\rho \sim \mathrm{FULL}^{\otimes h}_{\mathrm{top}}}\bigl[|\operatorname{restr}(A^{(h)}, \rho)|_0\bigr] = \left(\frac{2}{3}\right)^h = \left(\frac{2}{9}\right)^h |A^{(h)}|.
   $$
   因而 $(9/2)^h$ 是纯 $\mathrm{FULL}^{\otimes h}_{\mathrm{top}}$ 语法收缩在所有高度 $h$ 上的精确渐近极限。

#### 定理 1.3（$\mathrm{BRecMAJ}_3^h$ 的无条件超谱指数下界与通信深度分离）
1. **单层精确规模与无条件全高度下界**：作为定理 1.1 作用在恒等函数上的直接推论，有 $L(\mathrm{MAJ}_3) = L_m(\mathrm{MAJ}_3) = 5$。对一切 $h \ge 1$（$N = 3^h$），无条件成立
   $$
   L_m(\mathrm{BRecMAJ}_3^h) \ge L(\mathrm{BRecMAJ}_3^h) \ge 5 \cdot \left(\frac{9}{2}\right)^{h-1} = \frac{10}{9}\left(\frac{9}{2}\right)^h = \frac{10}{9}\, N^{\log_3(9/2)}.
   $$
   特别地，逐层向上取整立得 $L(\mathrm{BRecMAJ}_3^2) \ge 23$、$L(\mathrm{BRecMAJ}_3^3) \ge 104$，以及 $h = 3$ 处的无条件超谱二元门深度与确定性 KW 通信深度下界
   $$
   d(\mathrm{BRecMAJ}_3^3) = D^{\mathrm{KW}}(\mathrm{BRecMAJ}_3^3) \ge 7 > 6 = 2 \cdot 3.
   $$
2. **与量子对抗谱界的指数发散与超线性深度分离**：对任意 $K \in \mathbb{N}$ 与 $C \in \mathbb{N}$，均存在 $h \in \mathbb{N}$ 使得
   $$
   L(\mathrm{BRecMAJ}_3^h) > K \cdot 4^h = K \cdot \operatorname{Adv}^{\pm}(\mathrm{BRecMAJ}_3^h)^2, \qquad d(\mathrm{BRecMAJ}_3^h) > 2h + C.
   $$
   渐近上，超谱比值按 $\Omega((9/8)^h) = \Omega(N^{\log_3(9/8)}) \approx \Omega(N^{0.10721})$ 指数增长，深度较谱下界 $2h$ 呈线性增益 $\Omega\bigl((\log_2(9/2) - 2)h\bigr) \approx \Omega(0.169925\,h)$。
3. **结合二层精确值 $L(\mathrm{BRecMAJ}_3^2) = 25$ 的强化常数**：若已知 $L(\mathrm{BRecMAJ}_3^2) \ge 25$（由配套仓库 `maj3-formula-size` 已形式化确立），则对一切 $h \ge 2$ 成立
   $$
   L(\mathrm{BRecMAJ}_3^h) \ge 25 \cdot \left(\frac{9}{2}\right)^{h-2} = \frac{100}{81}\left(\frac{9}{2}\right)^h,
   $$
   特别地给出 $L(\mathrm{BRecMAJ}_3^3) \ge 113$、$L(\mathrm{BRecMAJ}_3^4) \ge 509$、$L(\mathrm{BRecMAJ}_3^5) \ge 2291$。

## 2. 预备知识与局部极小性

设 $V$ 为有限布尔变量集。采用标准无常数德摩根公式类 $\mathcal{F}(V)$：原子节点为文字 $\ell = (v, \sigma)$（其中 $v \in V$，$\sigma \in \{0,1\}$，$\sigma = 1$ 表正文字 $v$，$\sigma = 0$ 表负文字 $\neg v$）；内部节点为 $(L \star R)$（$\star \in \{\wedge, \vee\}$）。记二元门 $\star$ 的**吸收元**与**单位元**分别为
$$
\operatorname{abs}(\wedge) = 0, \quad \operatorname{neu}(\wedge) = 1; \qquad \operatorname{abs}(\vee) = 1, \quad \operatorname{neu}(\vee) = 0.
$$
若公式 $T$ 的每个叶子均满足 $\sigma = 1$，则称 $T$ 为**单调公式**。公式 $T$ 的叶子规模 $|T|$ 归纳定义为 $|(v,\sigma)| = 1$ 与 $|L \star R| = |L| + |R|$；二元门深度 $d(T)$ 定义为 $d(v,\sigma) = 0$ 与 $d(L \star R) = 1 + \max\{d(L), d(R)\}$，易归纳验证 $|T| \le 2^{d(T)}$。记 $c_T(v)$ 为变量 $v$ 在 $T$ 中作为叶子（不论正负极性）出现的次数。

对部分赋值 $\rho : V \to \{0, 1, *\}$（在 Lean 形式化中记为 `V → Option Bool`，其中 `none` 表示自由变量 `*`），定义**纯语法常数传播限制** $\operatorname{restr}(T, \rho) \in \{0, 1\} \cup \mathcal{F}(V)$ 如下：
1. 若 $T = (v, \sigma)$：当 $\rho(v) = *$ 时输出 $(v, \sigma)$；当 $\rho(v) = b \in \{0,1\}$ 时输出常数 $\operatorname{evalLit}(\sigma, b)$。
2. 若 $T = (L \star R)$，设 $L' = \operatorname{restr}(L, \rho)$、$R' = \operatorname{restr}(R, \rho)$：
   - 若 $L', R' \in \{0,1\}$，输出常数 $L' \star R'$；
   - 若 $L' = b \in \{0,1\}$ 且 $R' \in \mathcal{F}(V)$，当 $b = \operatorname{abs}(\star)$ 时输出常数 $\operatorname{abs}(\star)$，否则输出 $R'$；
   - 若 $L' \in \mathcal{F}(V)$ 且 $R' = c \in \{0,1\}$，当 $c = \operatorname{abs}(\star)$ 时输出常数 $\operatorname{abs}(\star)$，否则输出 $L'$；
   - 若 $L', R' \in \mathcal{F}(V)$，输出公式 $(L' \star R')$。

定义限制后规模 $|\operatorname{restr}(T, \rho)|_0$：当 $\operatorname{restr}(T, \rho) \in \{0,1\}$ 时为 $0$，否则为输出公式的叶子数。直接由定义检查四类分支立得以下两条基本语法性质：
- **（S1 次可加性）** 对任意内部节点 $T = L \star R$ 与任意 $\rho$，均有 $|\operatorname{restr}(L \star R, \rho)|_0 \le |\operatorname{restr}(L, \rho)|_0 + |\operatorname{restr}(R, \rho)|_0$。
- **（S2 叶子剥离不等式）** 对任意文字 $\ell = (v,\sigma)$、子树 $R$ 与任意 $\rho$，有
  $$
  |\operatorname{restr}(\ell \star R, \rho)|_0 \le \begin{cases} 1 + |\operatorname{restr}(R, \rho)|_0, & \rho(v) = *, \\ 0, & \rho(v) = b \text{ 且 } \operatorname{evalLit}(\sigma, b) = \operatorname{abs}(\star), \\ |\operatorname{restr}(R, \rho)|_0, & \rho(v) = b \text{ 且 } \operatorname{evalLit}(\sigma, b) = \operatorname{neu}(\star). \end{cases}
  $$
  镜像形式 $|\operatorname{restr}(R \star \ell, \rho)|_0$ 完全对称。此外，$\operatorname{restr}(T, \rho)$ 仅依赖于 $\rho$ 在 $\{v \in V : c_T(v) > 0\}$ 上的取值，且当 $T$ 单调而 $\operatorname{restr}(T, \rho)$ 未坍缩为常数时，输出公式仍保持单调性。

#### 定义 2.1（Subbotovskaya 局部极小性）
称公式 $T \in \mathcal{F}(V)$ 是**局部极小**的（记作 $\mathrm{LocalMin}(T)$），如果对 $T$ 的每个内部节点 $L \star R$：
1. 若 $L = (v, \sigma)$ 为单叶子，则 $c_R(v) = 0$；
2. 若 $R = (v, \sigma)$ 为单叶子，则 $c_L(v) = 0$。

#### 引理 2.2（极小规模公式自动局部极小）
设 $f : \{0,1\}^V \to \{0,1\}$ 为非常数布尔函数。若 $T \in \mathcal{F}(V)$ 是计算 $f$ 的极小规模德摩根公式（$|T| = L(f)$），则 $\mathrm{LocalMin}(T)$ 成立。同样，若 $f$ 单调且 $T$ 是计算 $f$ 的极小规模单调公式（$|T| = L_m(f)$），则 $\mathrm{LocalMin}(T)$ 成立。

**证明.** 用反证法。假定 $T$ 不满足局部极小性，则 $T$ 中必存在某个内部子公式 $S$（设为 $\ell \star R$ 或 $R \star \ell$，其中 $\ell = (v, \sigma)$）满足 $c_R(v) > 0$。令 $b_0 \in \{0,1\}$ 为使 $\operatorname{evalLit}(\sigma, b_0) = \operatorname{neu}(\star)$ 的唯一布尔值，令 $\rho_0$ 为仅将 $v$ 固定为 $b_0$、其余所有变量留空 $*$ 的单点部分赋值。

考虑将子公式 $S = \ell \star R$ 替换为 $\ell \star \operatorname{restr}(R, \rho_0)$。对任意全赋值 $\alpha : V \to \{0,1\}$：
- 若 $\alpha(v) \neq b_0$，则 $[\ell](\alpha) = \operatorname{abs}(\star)$，故无论右子树取何值，原公式与替换后公式在 $S$ 处均恒取 $\operatorname{abs}(\star)$；
- 若 $\alpha(v) = b_0$，则 $\alpha$ 与 $\rho_0$ 相容，故 $[\operatorname{restr}(R, \rho_0)](\alpha) = [R](\alpha)$，两者的值在 $S$ 处仍完全一致。

现在按 $\operatorname{restr}(R, \rho_0)$ 的形态分两种情形：
1. 若 $\operatorname{restr}(R, \rho_0)$ 坍缩为常数 $c \in \{0,1\}$：当 $c = \operatorname{neu}(\star)$ 时，子公式 $S$ 在一切赋值下等价于单叶子 $\ell$（规模从 $1 + |R| \ge 2$ 严格降至 $1$）；当 $c = \operatorname{abs}(\star)$ 时，子公式 $S$ 恒为常数 $\operatorname{abs}(\star)$，沿树根逐层向上作常数传播，因为 $f$ 非常数，整个公式不会坍缩为常数，且至少消除了 $S$ 的全部叶子，所得公式 $T'$ 严格满足 $|T'| < |T|$。
2. 若 $\operatorname{restr}(R, \rho_0)$ 仍为公式 $R'$：由于 $c_R(v) > 0$ 且 $\rho_0(v) = b_0$，对 $R$ 结构归纳立知至少一个标有 $v$ 的叶子被消除，故 $|R'| < |R|$。于是用 $\ell \star R'$ 替换 $S$ 后所得公式 $T'$ 与 $T$ 语义完全等价且 $|T'| < |T|$。

在两种情形中，常数传播均不引入任何负文字，因此当 $T$ 单调时 $T'$ 亦保持单调性。这与 $T$ 的极小规模性矛盾。$\square$

## 3. 封闭五类块分布族与条件转移演算

设输入变量按 $n$ 个三元块组织为 $V = \{0, \dots, n-1\} \times \{0, 1, 2\}$，每个块 $i$ 含三个坐标 $0, 1, 2$。定义单块上的**五类块分布族** $\mathcal{D}_5$（包含 16 个非空具体分布与 1 个零质量退化态），每个非空分布由一个有限多重集（实际为无重列表）$O(d) \subseteq \{0, 1, *\}^3$ 及其**允许变量子集** $A(d) \subseteq \{0, 1, 2\}$ 刻画：

1. **类型 1：$\mathrm{FULL}$**（1 个分布，基数 $|O| = 6$，允许集 $A = \{0, 1, 2\}$）。其 6 个等概率结果为所有恰含一个 $*$、一个 $0$、一个 $1$ 的三元组：
   $$
   O(\mathrm{FULL}) = \bigl\{(*,0,1), (*,1,0), (0,*,1), (0,1,*), (1,*,0), (1,0,*)\bigr\}.
   $$
   易见对任意 $o \in O(\mathrm{FULL})$，存在唯一坐标 $z \in \{0,1,2\}$ 满足 $o_z = *$，且对任意 $b \in \{0,1\}$ 恒有 $\mathrm{MAJ}_3\bigl((o_j).\mathrm{getD}(b)\bigr) = b$。

2. **类型 2：$\mathrm{COND}(x, c)$**（$x \in \{0,1,2\}, c \in \{0,1\}$，共 6 个分布，基数 $|O| = 4$，允许集 $A = \{0,1,2\} \setminus \{x\}$）。它是 $\mathrm{FULL}$ 条件化在事件 $\{o_x \neq c\}$ 上所得的 4 个等概率结果。对任意 $y \in A$，直接清点可见其边缘分布满足
   $$
   \Pr[o_y = *] = \frac{1}{4}, \qquad \Pr[o_y = c] = \frac{1}{2}, \qquad \Pr[o_y = 1 - c] = \frac{1}{4}.
   $$

3. **类型 3：$\mathrm{SINGLE}(x)$**（$x \in \{0,1,2\}$，共 3 个分布，基数 $|O| = 3$，允许集 $A = \{x\}$）。它在唯一允许坐标 $x$ 上取 $\{*, 0, 1\}$ 的均匀分布（各占 $1/3$）。

4. **类型 4：$\mathrm{CONST}(x, b)$**（$x \in \{0,1,2\}, b \in \{0,1\}$，共 6 个分布，基数 $|O| = 1$，允许集 $A = \{x\}$）。它在唯一允许坐标 $x$ 上以概率 $1$ 取常值 $b$。

5. **类型 5：$\mathrm{EMPTY}$**（零质量态，表示事件概率为 $0$ 的吸收分支，对应允许集为空，对期望之和贡献 $0$）。

对于全局块分布配置 $D : \{0, \dots, n-1\} \to \mathcal{D}_5^{\neq \emptyset}$，各块相互独立，总样本空间基数为 $|D| := \prod_{i=0}^{n-1} |O(D_i)|$。若公式 $T$ 中所有出现的变量 $(i, x)$（即 $c_T(i, x) > 0$）均满足 $x \in A(D_i)$，则称 $T$ 为 **$D$-允许**的（记作 $\mathrm{Admissible}(D, T)$）。特别地，当 $D \equiv \mathrm{FULL}$ 时允许集为全集，故一切公式均是 $\mathrm{FULL}^n$-允许的。定义未归一化的期望限制规模总和为
$$
S(D, T) := \sum_{\rho \in O(D)} |\operatorname{restr}(T, \rho)|_0, \qquad \mathbb{E}_{\rho \sim D}\bigl[|\operatorname{restr}(T, \rho)|_0\bigr] = \frac{S(D, T)}{|D|}.
$$

### 3.1 剥离转移的封闭性与精确预算表

设 $T = \ell \star R$ 为 $D$-允许局部极小公式，其中 $\ell = (i, x, \sigma)$ 为单叶子，故 $x \in A(D_i)$ 且由局部极小性有 $c_R(i, x) = 0$。令 $c_{\mathrm{abs}} := \operatorname{absInput}(\sigma, \star) \in \{0,1\}$ 为使文字 $\ell$ 落入吸收元 $\operatorname{abs}(\star)$ 的唯一输入值（即 $\operatorname{evalLit}(\sigma, c_{\mathrm{abs}}) = \operatorname{abs}(\star)$）。记单块分布 $d = D_i$ 在坐标 $x$ 处关于事件 $\{o_x = *\}$ 与非吸收事件 $\{o_x \neq c_{\mathrm{abs}}\}$ 的计数与概率分别为
$$
p_{\mathrm{surv}} := \Pr_{o \sim d}[o_x = *], \qquad p_{\mathrm{na}} := \Pr_{o \sim d}[o_x \neq c_{\mathrm{abs}}].
$$
由于 $c_R(i, x) = 0$，子树 $R$ 的限制结果不依赖变量 $(i, x)$，且其他块 $k \neq i$ 独立于块 $i$。因此对非吸收事件 $\{o_x \neq c_{\mathrm{abs}}\}$ 条件化后，块 $i$ 在剩余允许坐标 $A(d) \setminus \{x\}$ 上的条件边缘分布 $d' = \operatorname{next}(d, x, \sigma, \star)$ 决定了一个新的配置 $D' := D[i \mapsto d']$。由叶子剥离不等式 (S2) 逐点求和即得条件分解不等式
$$
\mathbb{E}_D\bigl[|\operatorname{restr}(\ell \star R, \rho)|_0\bigr] \le p_{\mathrm{surv}} + p_{\mathrm{na}}\, \mathbb{E}_{D'}\bigl[|\operatorname{restr}(R, \rho)|_0\bigr]. \tag{3.1}
$$

#### 命题 3.1（封闭性与 96 种转移的精确预算）
对 $\mathcal{D}_5$ 中的全部 16 个非空具体分布 $d$、一切 $x \in A(d)$、$\sigma \in \{0,1\}$ 与 $\star \in \{\wedge, \vee\}$（共计 $1 \times 12 + 6 \times 8 + 3 \times 4 + 6 \times 4 = 96$ 种情形），条件分布 $d' = \operatorname{next}(d, x, \sigma, \star)$ 始终封闭在 $\mathcal{D}_5$ 内，且 $A(d) \setminus \{x\} \subseteq A(d')$，从而 $R$ 自动保持 $D'$-允许。下表列出全部转移类型（记 $z$ 为块内除 $x, y$ 外的第三坐标，$c_{\mathrm{abs}} := \operatorname{absInput}(\sigma, \star)$）：

| 原状态 $d$（基数） | 剥离坐标与吸收条件 | $p_{\mathrm{surv}}$ | $p_{\mathrm{na}}$ | 转移后状态 $d'$ | $p_{\mathrm{surv}} + \frac{1}{2} p_{\mathrm{na}}$ | 对比 $\frac{3}{4}$ |
| :--- | :--- | :---: | :---: | :--- | :---: | :---: |
| $\mathrm{FULL}$ ($6$) | 任意 $x \in \{0,1,2\}$ | $1/3$ | $2/3$ | $\mathrm{COND}(x, c_{\mathrm{abs}})$ | $2/3$ | $< 3/4$ |
| $\mathrm{COND}(y, c)$ ($4$) | $x \neq y$，$c_{\mathrm{abs}} = c$ | $1/4$ | $1/2$ | $\mathrm{CONST}(z, c)$ | $1/2$ | $< 3/4$ |
| $\mathrm{COND}(y, c)$ ($4$) | $x \neq y$，$c_{\mathrm{abs}} = 1-c$ | $1/4$ | $3/4$ | $\mathrm{SINGLE}(z)$ | $5/8$ | $< 3/4$ |
| $\mathrm{SINGLE}(x)$ ($3$) | 唯一允许坐标 $x$ | $1/3$ | $2/3$ | 无剩余允许坐标（任意有效块态） | $2/3$ | $< 3/4$ |
| $\mathrm{CONST}(x, b)$ ($1$) | $b = c_{\mathrm{abs}}$（必然吸收） | $0$ | $0$ | $\mathrm{EMPTY}$（乘子 $0$） | $0$ | $< 3/4$ |
| $\mathrm{CONST}(x, b)$ ($1$) | $b \neq c_{\mathrm{abs}}$（必然单位元） | $0$ | $1$ | 无剩余允许坐标（任意有效块态） | $1/2$ | $< 3/4$ |

**证明.** 逐行核验条件边缘分布即可。
- **从 $\mathrm{FULL}$ 出发**：对任意 $x$，6 个结果中恰有 2 个满足 $o_x = *$、2 个满足 $o_x = c_{\mathrm{abs}}$、2 个满足 $o_x = 1 - c_{\mathrm{abs}}$。故 $p_{\mathrm{surv}} = 2/6 = 1/3$，$p_{\mathrm{na}} = 4/6 = 2/3$，非吸收条件下的 4 个结果恰为 $O(\mathrm{COND}(x, c_{\mathrm{abs}}))$。
- **从 $\mathrm{COND}(y, c)$ 出发**（$x \neq y$，记剩余坐标为 $z$）：不妨设 $(y, x, z) = (0, 1, 2)$ 且 $c = 0$（其余情形由坐标置换与比特取反完全对称）。此时 $O(\mathrm{COND}(0, 0)) = \{(*,0,1), (*,1,0), (1,*,0), (1,0,*)\}$。
  - 若 $c_{\mathrm{abs}} = c$（此处 $c_{\mathrm{abs}} = 0$）：排除 $o_1 = 0$ 后剩余的结果恰为 $(*,1,0)$ 与 $(1,*,0)$（共 2 个，$p_{\mathrm{surv}} = 1/4, p_{\mathrm{na}} = 2/4 = 1/2$），两者在坐标 $z = 2$ 上恒取 $0 = c$，故转移后的条件分布恰为 $\mathrm{CONST}(z, c)$。
  - 若 $c_{\mathrm{abs}} = 1 - c$：当 $c = 0, c_{\mathrm{abs}} = 1$ 时，排除 $o_1 = 1$ 即排除 $(*,1,0)$，剩下 $(*,0,1), (1,*,0), (1,0,*)$ 共 3 个结果（$p_{\mathrm{surv}} = 1/4, p_{\mathrm{na}} = 3/4$），其在坐标 $z = 2$ 上的取值恰为 $\{1, 0, *\}$ 的均匀分布，即 $\mathrm{SINGLE}(z)$。
- **从 $\mathrm{SINGLE}(x)$ 或 $\mathrm{CONST}(x, b)$ 出发**：此时 $A(d) = \{x\}$，由 $c_R(i, x) = 0$ 可知 $R$ 不含块 $i$ 的任何变量，故对块 $i$ 保持任意有效状态（如 $\mathrm{CONST}(x, 0)$）或将非吸收分支乘以相应重数，所有其他块独立不变，且 $p_{\mathrm{surv}} + \frac{1}{2} p_{\mathrm{na}} \le \frac{2}{3} < \frac{3}{4}$。

在全部 96 种情形中，恒有 $p_{\mathrm{na}} \le 1$ 且 $p_{\mathrm{surv}} + \frac{1}{2} p_{\mathrm{na}} \le \frac{2}{3} < \frac{3}{4}$（Lean 4 `BlockDist.lean` 中的 `peel_budget_quarter` 与 `peelBlock_sum_le` 以及 `verify.py` 对全部 96 种情形逐一完成了机器核验）。$\square$

### 3.2 二叶樱桃节点的精确界

#### 命题 3.2（樱桃节点的 $1/2$ 普遍界与 $4/9$ 满态界）
设 $T = \ell_1 \star \ell_2$ 为规模 $2$ 的 $D$-允许局部极小公式（即 $\ell_1 = (i_1, x_1, \sigma_1)$ 与 $\ell_2 = (i_2, x_2, \sigma_2)$ 对应两个不同变量 $(i_1, x_1) \neq (i_2, x_2)$，且 $x_1 \in A(D_{i_1}), x_2 \in A(D_{i_2})$）。则：
1. 对任意配置 $D : \{0, \dots, n-1\} \to \mathcal{D}_5^{\neq \emptyset}$，恒有
   $$
   \mathbb{E}_{\rho \sim D}\bigl[|\operatorname{restr}(\ell_1 \star \ell_2, \rho)|_0\bigr] \le \frac{1}{2} = \frac{1}{4} \cdot |T|.
   $$
2. 当 $D \equiv \mathrm{FULL}$ 时，进一步有
   $$
   \mathbb{E}_{\rho \sim \mathrm{FULL}^n}\bigl[|\operatorname{restr}(\ell_1 \star \ell_2, \rho)|_0\bigr] \le \frac{4}{9} = \frac{2}{9} \cdot |T|,
   $$
   其中同块情形上界为 $1/3$，跨块情形精确取到 $4/9$。

**证明.** 记 $g(\ell_1, \ell_2) := |\operatorname{restr}(\ell_1 \star \ell_2, \rho)|_0$。
1. **同块情形（$i_1 = i_2 = i$，$x_1 \neq x_2$）**：因 $x_1, x_2 \in A(D_i)$ 且不同，块分布 $D_i$ 只能为 $\mathrm{FULL}$ 或 $\mathrm{COND}(y, c)$（其中 $y \notin \{x_1, x_2\}$）。在任意 $o \in O(\mathrm{FULL})$ 中至多一个坐标为 $*$，故 $g \in \{0, 1\}$。
   - 若 $D_i = \mathrm{FULL}$（6 个结果）：仅当 $o_{x_1} = *$ 且 $o_{x_2}$ 使 $\ell_2$ 取单位元（1 个结果），或 $o_{x_2} = *$ 且 $o_{x_1}$ 使 $\ell_1$ 取单位元（1 个结果）时 $g = 1$；故最多 2 个结果使 $g = 1$，期望 $\le 2/6 = 1/3 < 4/9 < 1/2$。
   - 若 $D_i = \mathrm{COND}(y, c)$（4 个结果）：同理至多 2 个结果满足 $o_{x_1} = *$ 或 $o_{x_2} = *$（事实上 $o_{x_1} = *$ 仅 1 个，$o_{x_2} = *$ 仅 1 个），故总和 $\le 2$，期望 $\le 2/4 = 1/2$。
2. **跨块情形（$i_1 \neq i_2$）**：块 $i_1$ 与 $i_2$ 相互独立。对任一单块 $d \in \mathcal{D}_5^{\neq \emptyset}$ 与允许坐标 $x \in A(d)$，记 $p := \Pr_d[o_x = *]$，$q := \Pr_d[o_x \neq c_{\mathrm{abs}}]$（包含自由态与单位元态）。注意到当 $\ell_1$ 存活（概率 $p_1$）且 $\ell_2$ 非吸收（概率 $q_2$）时 $\ell_1$ 对规模贡献 $1$，对称地 $\ell_2$ 贡献 $p_2 q_1$，从而恒有精确公式
   $$
   \mathbb{E}_D[g] = p_1 q_2 + p_2 q_1.
   $$
   核查五类分布对每个 $(p, q)$ 的取值：
   - $\mathrm{FULL}$ 与 $\mathrm{SINGLE}$：$(p, q) = (1/3, 2/3)$；
   - $\mathrm{COND}$：$p = 1/4$，$q \in \{1/2, 3/4\}$，总有 $p = 1/4, q \le 3/4$；
   - $\mathrm{CONST}$：$p = 0$，$q \in \{0, 1\}$。

   据此分对验证 $p_1 q_2 + p_2 q_1 \le 1/2$：
   - 若某块为 $\mathrm{CONST}$（不妨 $p_1 = 0, q_1 \le 1$），则 $p_1 q_2 + p_2 q_1 = p_2 q_1 \le p_2 \le 1/3 < 1/2$；
   - 若两块均属于 $\{\mathrm{FULL}, \mathrm{SINGLE}\}$（$p = 1/3, q = 2/3$），则 $p_1 q_2 + p_2 q_1 = \frac{1}{3}\cdot\frac{2}{3} + \frac{1}{3}\cdot\frac{2}{3} = \frac{4}{9} < \frac{1}{2}$；
   - 若一块为 $\mathrm{COND}$（$p_1 = 1/4, q_1 \le 3/4$）而另一块属于 $\{\mathrm{FULL}, \mathrm{SINGLE}\}$（$p_2 = 1/3, q_2 = 2/3$），则 $p_1 q_2 + p_2 q_1 \le \frac{1}{4}\cdot\frac{2}{3} + \frac{1}{3}\cdot\frac{3}{4} = \frac{1}{6} + \frac{1}{4} = \frac{5}{12} < \frac{1}{2}$；
   - 若两块均为 $\mathrm{COND}$（$p_1 = p_2 = 1/4, q_1, q_2 \le 3/4$），则 $p_1 q_2 + p_2 q_1 \le 2 \cdot \frac{1}{4}\cdot\frac{3}{4} = \frac{3}{8} < \frac{1}{2}$。

   全部情形均严格满足 $\le 1/2$，且当 $D \equiv \mathrm{FULL}$ 时跨块情形精确等于 $4/9$。$\square$

## 4. 块限制收缩引理与 $9/2$ 复合下界定理

本节证明两个核心收缩引理并导出定理 1.1。为与 Lean 4 纯自然数形式化完全对应，我们在叙述中同时给出期望形式与等价的无分母整数不等式。

#### 引理 4.1（封闭五类族上的普遍 $1/4$ 收缩）
对任意 $n \ge 1$、任意配置 $D : \{0, \dots, n-1\} \to \mathcal{D}_5^{\neq \emptyset}$ 以及任意规模 $|T| \ge 2$ 的 $D$-允许局部极小公式 $T \in \mathcal{F}(\{0,\dots,n-1\} \times \{0,1,2\})$，恒有
$$
\mathbb{E}_{\rho \sim D}\bigl[|\operatorname{restr}(T, \rho)|_0\bigr] \le \frac{1}{4}\, |T|, \qquad \text{等价地} \qquad 4\, S(D, T) \le |D|\cdot |T|.
$$

**证明.** 对公式规模 $s = |T| \ge 2$ 作强归纳。因 $s \ge 2$，$T$ 必形如 $L \star R$，且由 $\mathrm{LocalMin}(T)$ 及 $\mathrm{Admissible}(D, T)$ 可知 $L, R$ 均为 $D$-允许局部极小公式。按子树规模分三种情形：
- **情形 1（$|L| \ge 2$ 且 $|R| \ge 2$）**：由次可加性 (S1) 与归纳假设，
  $$
  \mathbb{E}_D[|\operatorname{restr}(T, \rho)|_0] \le \mathbb{E}_D[|\operatorname{restr}(L, \rho)|_0] + \mathbb{E}_D[|\operatorname{restr}(R, \rho)|_0] \le \frac{1}{4}|L| + \frac{1}{4}|R| = \frac{1}{4}|T|.
  $$
- **情形 2（$|L| = |R| = 1$，樱桃节点）**：由局部极小性，$L$ 与 $R$ 的底层变量必不同，直接应用命题 3.2(1) 得 $\mathbb{E}_D[|\operatorname{restr}(T, \rho)|_0] \le \frac{1}{2} = \frac{1}{4}\cdot 2 = \frac{1}{4}|T|$。
- **情形 3（$|L| = 1$ 且 $|R| \ge 2$，或对称情形 $|L| \ge 2$ 且 $|R| = 1$）**：不妨设 $L = (i, x, \sigma)$ 且 $|R| = s - 1 \ge 2$。由局部极小性 $c_R(i, x) = 0$。应用式 (3.1) 与命题 3.1，得到新配置 $D' = D[i \mapsto \operatorname{next}(D_i, x, \sigma, \star)]$，且 $R$ 为 $D'$-允许局部极小公式。对其应用归纳假设 $\mathbb{E}_{D'}[|\operatorname{restr}(R, \rho)|_0] \le \frac{1}{4}|R|$，并利用命题 3.1 中全部 96 种转移均满足的 $p_{\mathrm{na}} \le 1$ 与 $p_{\mathrm{surv}} + \frac{1}{2}p_{\mathrm{na}} \le \frac{3}{4}$，结合 $|R| \ge 2$ 计算得
  $$
  \begin{aligned}
  \mathbb{E}_D[|\operatorname{restr}(T, \rho)|_0]
  &\le p_{\mathrm{surv}} + \frac{1}{4}\, p_{\mathrm{na}}\, |R| \\
  &= \left(p_{\mathrm{surv}} + \frac{1}{2} p_{\mathrm{na}}\right) + \frac{1}{4}\, p_{\mathrm{na}}\, (|R| - 2) \\
  &\le \frac{3}{4} + \frac{1}{4}(|R| - 2) = \frac{1}{4}(|R| + 1) = \frac{1}{4}|T|.
  \end{aligned}
  $$
归纳完成。$\square$

#### 引理 4.2（$\mathrm{FULL}^n$ 上的精确 $2/9$ 收缩）
对任意 $n \ge 1$ 及任意规模 $|T| \ge 2$ 的局部极小公式 $T \in \mathcal{F}(\{0,\dots,n-1\} \times \{0,1,2\})$，恒有
$$
\mathbb{E}_{\rho \sim \mathrm{FULL}^n}\bigl[|\operatorname{restr}(T, \rho)|_0\bigr] \le \frac{2}{9}\, |T|, \qquad \text{等价地} \qquad 9\, S(\mathrm{FULL}^n, T) \le 2 \cdot 6^n \cdot |T|.
$$

**证明.** 仍对 $s = |T| \ge 2$ 作强归纳，写 $T = L \star R$。
- **情形 1（$|L| \ge 2$ 且 $|R| \ge 2$）**：由 (S1) 与本引理归纳假设立得 $\le \frac{2}{9}|L| + \frac{2}{9}|R| = \frac{2}{9}|T|$。
- **情形 2（$|L| = |R| = 1$）**：由局部极小性两叶子变量不同，直接应用命题 3.2(2) 得 $\le \frac{4}{9} = \frac{2}{9}\cdot 2 = \frac{2}{9}|T|$。
- **情形 3（$|L| = 1$ 且 $|R| \ge 2$，镜像情形对称）**：设 $L = (i, x, \sigma)$，$c_R(i, x) = 0$。在顶层配置 $D \equiv \mathrm{FULL}$ 处剥离叶子 $L$，由命题 3.1 有 $p_{\mathrm{surv}} = \frac{1}{3}$、$p_{\mathrm{na}} = \frac{2}{3}$，且条件配置 $D' = \mathrm{FULL}^n[i \mapsto \mathrm{COND}(x, c_{\mathrm{abs}})]$ 属于封闭族 $\mathcal{D}_5$，$R$ 为 $D'$-允许局部极小公式。此时不对 $R$ 使用本引理（因块 $i$ 已不再是 $\mathrm{FULL}$），而是调用**引理 4.1** 得 $\mathbb{E}_{D'}[|\operatorname{restr}(R, \rho)|_0] \le \frac{1}{4}|R|$！代入式 (3.1) 并利用 $|R| \ge 2$：
  $$
  \begin{aligned}
  \mathbb{E}_{\mathrm{FULL}^n}[|\operatorname{restr}(T, \rho)|_0]
  &\le \frac{1}{3} + \frac{2}{3} \cdot \frac{1}{4}|R|
  = \frac{1}{3} + \frac{1}{6}|R| \\
  &= \frac{2}{9}(|R| + 1) - \frac{1}{18}(|R| - 2)
  \le \frac{2}{9}(|R| + 1) = \frac{2}{9}|T|.
  \end{aligned}
  $$
（注意在 $|R| = 2$ 时该步恰好取等：$\frac{1}{3} + \frac{1}{6}\cdot 2 = \frac{2}{3} = \frac{2}{9}\cdot 3$，而这正是下节紧致构造 $A_i = u_i \vee (v_i \wedge w_i)$ 的结构起源！）归纳完成。$\square$

#### 定理 1.1 的证明
设 $f : \{0,1\}^n \to \{0,1\}$ 非常数（故 $n \ge 1$），显然 $f \diamond \mathrm{MAJ}_3$ 亦非常数。取计算 $f \diamond \mathrm{MAJ}_3$ 的最小规模德摩根公式 $T$，即 $|T| = L(f \diamond \mathrm{MAJ}_3)$。
1. 首先 $|T| \ge 2$：若 $|T| = 1$，则 $T$ 为单个文字 $(v, \sigma)$，翻转变量 $v$ 必翻转 $[T]$；但将 $v$ 所在三元块的另外两个变量均置为 $0$ 时，翻转 $v$ 不改变该块的 $\mathrm{MAJ}_3$ 值从而不改变 $f \diamond \mathrm{MAJ}_3$ 的值，矛盾。
2. 由引理 2.2，$T$ 局部极小。应用引理 4.2 得
   $$
   \mathbb{E}_{\rho \sim \mathrm{FULL}^n}\bigl[|\operatorname{restr}(T, \rho)|_0\bigr] \le \frac{2}{9}\, |T|.
   $$
3. 另一方面，对 $\mathrm{FULL}^n$ 的每一个实现 $\rho$，每个块 $i \in \{0, \dots, n-1\}$ 上 $\mathrm{MAJ}_3$ 均被精确投影到其唯一自由变量 $z_i$ 上的恒等函数。因此将 $\operatorname{restr}(T, \rho)$ 中的存活变量 $(i, z_i)$ 统一重命名为外层变量 $i$ 后，所计算的函数恰为 $f$。因 $f$ 非常数，$\operatorname{restr}(T, \rho)$ 永不坍缩为常数，且其叶子数必满足 $|\operatorname{restr}(T, \rho)|_0 \ge L(f)$。
4. 对所有 $6^n$ 个 $\rho \in O(\mathrm{FULL}^n)$ 取平均即得
   $$
   L(f) \le \mathbb{E}_{\rho \sim \mathrm{FULL}^n}\bigl[|\operatorname{restr}(T, \rho)|_0\bigr] \le \frac{2}{9}\, L(f \diamond \mathrm{MAJ}_3),
   $$
   整理即 $9\, L(f) \le 2\, L(f \diamond \mathrm{MAJ}_3)$。

当 $f$ 单调时，取计算 $f \diamond \mathrm{MAJ}_3$ 的最小规模单调公式 $T$（$|T| = L_m(f \diamond \mathrm{MAJ}_3)$）。由引理 2.2 仍有 $\mathrm{LocalMin}(T)$，且纯语法常数传播与变量重命名均保持单调性，故对每个 $\rho \in O(\mathrm{FULL}^n)$ 所得公式均是计算 $f$ 的单调公式，满足 $|\operatorname{restr}(T, \rho)|_0 \ge L_m(f)$。重复上述平均论证立得 $9\, L_m(f) \le 2\, L_m(f \diamond \mathrm{MAJ}_3)$。$\square$

## 5. 紧致性与多层收缩极限（定理 1.2 的证明）

定理 1.1 中出现的常数 $9/2$ 并非技术松弛的产物，而是单层平衡块限制 $\mathrm{FULL}^n$ 下纯语法收缩所能达到的精确天花板。

**定理 1.2 的证明.**
1. **单块 3 叶构件 $A_i = u_i \vee (v_i \wedge w_i)$ 与合取族 $T_k$**：直接逐一检验 $\mathrm{FULL}$ 的 6 个结果在 $A_i = (i,0) \vee ((i,1) \wedge (i,2))$ 上的限制：
   - $(*, 0, 1) \mapsto u_i$（规模 $1$）；
   - $(*, 1, 0) \mapsto u_i$（规模 $1$）；
   - $(0, *, 1) \mapsto v_i$（规模 $1$）；
   - $(0, 1, *) \mapsto w_i$（规模 $1$）；
   - $(1, *, 0) \mapsto 1$（常数 $1$，规模 $0$）；
   - $(1, 0, *) \mapsto 1$（常数 $1$，规模 $0$）。

   由此可见两条关键事实：（a）$\mathbb{E}_{\mathrm{FULL}}[|\operatorname{restr}(A_i, \rho)|_0] = 4/6 = 2/3$；（b）在 $\mathrm{FULL}$ 的全部 6 个结果下，$\operatorname{restr}(A_i, \rho)$ **永不坍缩为常数 $0$**（只产出单叶子或常数 $1$，而 $1$ 是合取门 $\wedge$ 的单位元！）。因此，在合取公式 $T_k = \bigwedge_{i=0}^{k-1} A_i$ 中，没有任何一个分支会在 $\mathrm{FULL}^k$ 的任何实现下触发顶层 $\wedge$ 门的吸收。从而对每个 $\rho \in O(\mathrm{FULL}^k)$ 均精确成立可加等式
   $$
   |\operatorname{restr}(T_k, \rho)|_0 = \sum_{i=0}^{k-1} |\operatorname{restr}(A_i, \rho)|_0.
   $$
   取期望即得 $\mathbb{E}_{\mathrm{FULL}^k}[|\operatorname{restr}(T_k, \rho)|_0] = \frac{2}{3}k = \frac{2}{9}(3k) = \frac{2}{9}|T_k|$。同时 $T_k$ 为单调只读一次公式，显然满足局部极小性。

2. **永不退化为常数的单调族 $M_k$**：在 $k + 1$ 个不相交块上令 $M_k := \mathrm{MAJ}_3(B_0) \wedge \bigwedge_{i=1}^k A_i$（$|M_k| = 5 + 3k$）。在 $\mathrm{FULL}^{k+1}$ 的任意实现下，左分支 $\mathrm{MAJ}_3(B_0)$ 恒精确化简为块 $0$ 的唯一自由变量（规模恒为 $1$，永不为常数），而右分支 $T_k$ 永不为 $0$（仅取单叶子合取或常数 $1$）。因此 $M_k$ 在全部 $6^{k+1}$ 个实现下永不坍缩为常数，且 $|\operatorname{restr}(M_k, \rho)|_0 = 1 + \sum_{i=1}^k |\operatorname{restr}(A_i, \rho)|_0$，期望为 $1 + \frac{2}{3}k$，与规模 $5 + 3k$ 之比随 $k \to \infty$ 严格逼近 $2/9$。

3. **多层迭代族 $A^{(h)}$ 与顶层嵌套限制 $\mathrm{FULL}^{\otimes h}_{\mathrm{top}}$**：归纳定义 $A^{(0)}(x) := x$，$A^{(h)} := A\bigl(A^{(h-1)}_0, A^{(h-1)}_1, A^{(h-1)}_2\bigr)$，显然 $A^{(h)}$ 为单调只读一次公式且 $|A^{(h)}| = 3^h$，同时满足 $A^{(h)}(0,\dots,0) = 0$ 与 $A^{(h)}(1,\dots,1) = 1$。定义将 $\mathrm{BRecMAJ}_3^h$ 一步投影到单个自由变量的**顶层嵌套平衡分布** $\mathrm{FULL}^{\otimes h}_{\mathrm{top}}$：在根部从 $O(\mathrm{FULL})$ 中均匀选定一个三元组 $o = (o_0, o_1, o_2)$，将取 $0$ 的子树所有 $3^{h-1}$ 个变量固定为 $0$，将取 $1$ 的子树所有 $3^{h-1}$ 个变量固定为 $1$，并对唯一取 $*$ 的子树递归施加 $\mathrm{FULL}^{\otimes (h-1)}_{\mathrm{top}}$。共 $6^h$ 个等概率实现，每个实现都将 $\mathrm{BRecMAJ}_3^h$ 精确投影为唯一自由变量。

   观察 $A^{(h)}$ 在顶层选择 $o \in O(\mathrm{FULL})$ 下的化简结果：固定全 $0$ 的子树坍缩为常数 $0$，固定全 $1$ 的子树坍缩为常数 $1$，而自由子树保持为 $A^{(h-1)}$。与 $h = 1$ 处同样的 6 项清点给出：
   - 恰有 $2$ 个结果（$o_0 = 1$）使 $A^{(h)}$ 坍缩为常数 $1$（规模 $0$）；
   - 恰有 $4$ 个结果使 $A^{(h)}$ 精确化简为唯一自由子树上的 $A^{(h-1)}$。

   因此对一切 $h \ge 1$ 成立递推等式
   $$
   \mathbb{E}_{\mathrm{FULL}^{\otimes h}_{\mathrm{top}}}\bigl[|\operatorname{restr}(A^{(h)}, \rho)|_0\bigr]
   = \frac{4}{6}\, \mathbb{E}_{\mathrm{FULL}^{\otimes (h-1)}_{\mathrm{top}}}\bigl[|\operatorname{restr}(A^{(h-1)}, \rho)|_0\bigr]
   = \left(\frac{2}{3}\right)^h
   = \left(\frac{2}{9}\right)^h |A^{(h)}|.
   $$
   这说明，任何仅依赖顶层嵌套平衡投影 $\mathrm{FULL}^{\otimes h}_{\mathrm{top}}$ 的纯语法收缩定理，其指数收缩因子都不可能优于 $(2/9)^h$（对应规模下界底数 $9/2$）。$\square$

**注记（顶层嵌套与自底向上序贯限制的对照）.** 值得注意的是，若将 $\mathrm{FULL}^{\otimes h}_{\mathrm{top}}$ 替换为**自底向上序贯**施加独立单层 $\mathrm{FULL}$（即先对 $h=2$ 的 3 个底层块独立施加 $\mathrm{FULL}^3$ 保留 3 个自由变量，再对这 3 个自由变量施加第二层 $\mathrm{FULL}$），经 `verify.py` 精确计算，$\mathbb{E}_{\mathrm{seq}}[|\operatorname{restr}(A^{(2)}, \rho)|_0] = 8/27 < 4/9$，甚至将底层优化为混合构造 $A(A^*, A, A)$（其中 $A^*(u,v,w) := u \wedge (v \vee w)$）后，序贯期望仍仅为 $32/81 < 36/81 = 4/9$。因此，能否对自底向上序贯限制或结合 $\mathrm{MAJ}_3$ 语义刚性打破 $(9/2)^h$ 迈向 $5^h$，是一个清晰而引人入胜的后续公开方向。

## 6. $\mathrm{BRecMAJ}_3^h$ 的指数超谱下界与 Ueno 方法审计

### 6.1 定理 1.3 的证明

1. **单层精确规模**：取 $h = 0$，显然 $L(\mathrm{BRecMAJ}_3^0) = L(\mathrm{id}) = 1$。由定理 1.1 立得 $9 \cdot 1 \le 2\, L(\mathrm{MAJ}_3)$，即 $L(\mathrm{MAJ}_3) \ge 5$。结合显式 5 叶单调公式 $(x_0 \wedge x_1) \vee (x_2 \wedge (x_0 \vee x_1))$ 即证 $L(\mathrm{MAJ}_3) = L_m(\mathrm{MAJ}_3) = 5$。
2. **无条件全高度下界与具体整值**：以 $L(\mathrm{BRecMAJ}_3^1) = 5$ 为基例，对 $h \ge 1$ 反复应用定理 1.1 的递推式 $9\, L(\mathrm{BRecMAJ}_3^h) \le 2\, L(\mathrm{BRecMAJ}_3^{h+1})$，归纳立得
   $$
   5 \cdot 9^{h-1} \le 2^{h-1}\, L(\mathrm{BRecMAJ}_3^h) \le 2^{h-1}\, L_m(\mathrm{BRecMAJ}_3^h),
   $$
   等价于 $10 \cdot 9^h \le 9 \cdot 2^h\, L(\mathrm{BRecMAJ}_3^h)$，即 $L(\mathrm{BRecMAJ}_3^h) \ge 5 \cdot (9/2)^{h-1} = \frac{10}{9} (9/2)^h$。利用整数向上取整，由 $L(\mathrm{BRecMAJ}_3^1) = 5$ 依次推出
   $$
   L(\mathrm{BRecMAJ}_3^2) \ge \left\lceil \frac{45}{2} \right\rceil = 23, \qquad L(\mathrm{BRecMAJ}_3^3) \ge \left\lceil \frac{207}{2} \right\rceil = 104.
   $$
   因为任意深度为 $d$ 的二元德摩根公式至多含 $2^d$ 个叶子，故 $2^{d(\mathrm{BRecMAJ}_3^3)} \ge 104 > 64 = 2^6$，从而无条件得到 $d(\mathrm{BRecMAJ}_3^3) \ge 7 > 6 = 2 \cdot 3$。结合 Karchmer–Wigderson 定理 [7] $d(f) = D^{\mathrm{KW}}(f)$，这同时确立了 $D^{\mathrm{KW}}(\mathrm{BRecMAJ}_3^3) \ge 7$。
3. **无条件指数发散与超线性深度分离**：注意到 $9^6 = 531441 > 524288 = 2 \cdot 8^6$，对一切 $r \in \mathbb{N}$ 归纳可得 $2^r \cdot 8^{6r} \le 9^{6r}$。对任意给定的 $K \in \mathbb{N}$，取 $m = 6(4K) = 24K$ 并令 $h = m + 1$。因 $4K < 2^{4K}$，有
   $$
   2^m \cdot (K \cdot 4^{m+1}) = (4K) \cdot 8^m < 2^{4K} \cdot 8^{6(4K)} \le 9^m \le 5 \cdot 9^m \le 2^m \cdot L(\mathrm{BRecMAJ}_3^{m+1}),
   $$
   消去 $2^m > 0$ 即得 $K \cdot 4^h < L(\mathrm{BRecMAJ}_3^h)$。同理，对任意 $C \in \mathbb{N}$，取 $K = 2^C$ 得到满足 $2^{2h+C} = 2^C \cdot 4^h < L(\mathrm{BRecMAJ}_3^h) \le 2^{d(\mathrm{BRecMAJ}_3^h)}$ 的 $h$，立得 $d(\mathrm{BRecMAJ}_3^h) > 2h + C$。
4. **结合 $L(\mathrm{BRecMAJ}_3^2) \ge 25$ 的强化界**：以 $h = 2$ 处的 25 为基例（该精确值已在配套仓库 `maj3-formula-size` 中零依赖形式化证毕），同样对 $h \ge 2$ 归纳应用 $9\, L(\mathrm{BRecMAJ}_3^h) \le 2\, L(\mathrm{BRecMAJ}_3^{h+1})$ 即得 $25 \cdot 9^{h-2} \le 2^{h-2}\, L(\mathrm{BRecMAJ}_3^h)$，等价于 $100 \cdot 9^h \le 81 \cdot 2^h\, L(\mathrm{BRecMAJ}_3^h)$。逐层向上取整立得
   $$
   L(\mathrm{BRecMAJ}_3^3) \ge \left\lceil \frac{225}{2} \right\rceil = 113, \qquad
   L(\mathrm{BRecMAJ}_3^4) \ge \left\lceil \frac{1017}{2} \right\rceil = 509, \qquad
   L(\mathrm{BRecMAJ}_3^5) \ge \left\lceil \frac{4581}{2} \right\rceil = 2291.
   $$
证毕。$\square$

下表汇总 $h = 1$ 至 $10$ 的精确上下界对比（全部数值已由 `verify.py` 交叉核验）：

| 高度 $h$ | 变量数 $N = 3^h$ | 量子对抗谱界 $4^h$ | 定理 1.3（无条件） | 定理 1.3（结合 $L_2 \ge 25$） | 平凡上界 $5^h$ | 深度下界 vs $2h$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $1$ | $3$ | $4$ | $5$ | $5$ | $5$ | $3$ vs $2$ |
| $2$ | $9$ | $16$ | $23$ | $25$ | $25$ | $5$ vs $4$ |
| $3$ | $27$ | $64$ | $104$ | $113$ | $125$ | $7$ vs $6$ |
| $4$ | $81$ | $256$ | $468$ | $509$ | $625$ | $9$ vs $8$ |
| $5$ | $243$ | $1024$ | $2106$ | $2291$ | $3125$ | $12$ vs $10$ |
| $6$ | $729$ | $4096$ | $9477$ | $10310$ | $15625$ | $14$ vs $12$ |
| $7$ | $2187$ | $16384$ | $42647$ | $46395$ | $78125$ | $16$ vs $14$ |
| $8$ | $6561$ | $65536$ | $191912$ | $208778$ | $390625$ | $18$ vs $16$ |
| $9$ | $19683$ | $262144$ | $863604$ | $939501$ | $1953125$ | $20$ vs $18$ |
| $10$ | $59049$ | $1048576$ | $3886218$ | $4227755$ | $9765625$ | $22$ vs $20$ |

### 6.2 对 Ueno（STACS 2009）通信子矩阵方法的精确审计

为了阐明为何单纯强化 Ueno [13] 的单调通信矩阵子块 $S_h^{\mathrm{mon}}$（由各层结构一致的 $3^h$ 个极小项与 $3^h$ 个极大项张成的 $3^h \times 3^h$ 子矩阵）无法产生如定理 1.3 一般的指数突破，我们给出两项经 `verify.py` 独立验证的结构发现：

1. **$S_2^{\mathrm{mon}}$ 的 24 叶协议上限障碍**：在 $h = 2$ 时，Ueno 选取的 $9 \times 9$ 单调子矩阵 $S_2^{\mathrm{mon}}$（[13, Fig. 3]）本身存在一个仅用 **24 片单色矩形叶子** 即可完成精确划分的合法 KW 协议树（完整 24 叶证书已内置在 `verify.py` 并验证覆盖全部 81 格）。因此 $\mathrm{KW}(S_2^{\mathrm{mon}}) = 24 < 25 = L_m(\mathrm{BRecMAJ}_3^2)$。也就是说，哪怕对 $S_2^{\mathrm{mon}}$ 使用任何线性规划、半定规划乃至精确整数规划，其给出的下界都永远被 $24$ 封死，无法达到真实的 $25$；这一缺口源于 $S_2^{\mathrm{mon}}$ 丢弃了各底块形态不一致的极小项与极大项（全极小项数与全极大项数各为 $3 \times 3^2 = 27$，而非 $9$）。

2. **Ueno（STACS 2009）定理 6.2 式 (6.2) 在 $h \ge 3$ 时的对偶可行性缺口**：在 STACS 2009 会议版 [13, 定理 6.2, p. 695] 中，Ueno 取原始 KKN 对偶权 $a = (2 \cdot 6^h - 4^h)/9^h$、$b = -4^h/9^h$，随后将每个二层 $S_2$ 子块内所有非单元素格的权从 $b$ 改为 $0$，并在每个 $S_2$ 子块内加入 12 条团约束（权 $c$）与 1 条由 18 对对径单元素格构成的子图秩约束 $g$（权 $d$），最终取 $c = d = 2b$ 声称得到 $4^h + \frac{13}{36}(8/3)^h$（此处审计针对 STACS 2009 会议版原文，未另行核对 TCS 2012 期刊版是否修正了该参数）。然而，考察某个二层 $S_2$ 子块内对应变量 1 的完整 $4 \times 4$ 单色矩形 $R_1$（含 4 个单元素格 $\{5, 15, 35, 45\}$ 与 12 个被清零的非单元素格）：经逐一核对 [13, pp. 693–694] 给出的 12 个团与子图 $g$，$R_1$ 恰命中 **4 条团约束**（$\{5,15\}, \{35,45\}, \{5,35\}, \{15,45\}$）与 **1 条秩约束** $g$（含对角对 $(5,45)$ 与 $(15,35)$），总补偿仅为 $4c + d = 10b$，而非被清零的 $12b$，从而少扣除了 $2|b|$ 的负权！推广至跨 $m$ 个独立 $S_2$ 子块各取满 $4 \times 4$ 块的单色矩形 $R_{h,m}$（含 $k = 4m$ 个单元素格，$1 \le m \le 2^{h-2}$），其对偶约束左端精确等于
   $$
   \mathrm{LHS}(R_{h,m}) = k a + (k^2 - k) b - 2m b = 1 + \left(\frac{4}{9}\right)^h \Bigl(2m - \bigl(4m - (3/2)^h\bigr)^2\Bigr).
   $$
   在 $h = 2$ 时 $m = 1$ 给出 $64/81 \le 1$ 仍可行；但在 $h = 3$ 时 $m = 1$ 即得 $832/729 > 1$，在 $h = 4$ 时 $m = 1$ 得 $6784/6561 > 1$，而对一切 $h \ge 5$ 取最接近 $(3/2)^h/4$ 的整数 $m \ge 2$ 均有 $2m > (4m - (3/2)^h)^2$，从而对**一切 $h \ge 3$**，式 (6.2) 在 $c = d = 2b$ 处均违反单色矩形对偶约束 $\le 1$。即便将 $c, d$ 修正调大（如取 $c = d = \frac{12}{5}b$）以恢复可行性，由于每个 $S_2$ 块带来的改变量仅为 $O((8/3)^h)$，该路线仍无法动摇渐近底数 $4$。相比之下，本文的封闭五类块限制收缩法不仅彻底避开了 $S_h^{\mathrm{mon}}$ 的子矩阵瓶颈，还同时适用于非单调德摩根公式并直接将指数底数从 $4$ 推进至 $9/2$。

## 7. Lean 4 机器形式化与独立验证对应

本项目的完整形式化工程位于 `rec-maj3-shrinkage/`，采用纯 Lean 4（`leanprover/lean4:v4.37.0-rc1`），零 Mathlib 及外部依赖，所有核心定理均采用纯自然数无分母不等式陈述并由内核完整核验（0 `sorry`，0 警告，`Audit.lean` 审计全部 27 条定理均仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`）：

| 本文内容 | Lean 4 定理名 | 所在文件 |
| :--- | :--- | :--- |
| 公式定义、纯语法限制、(S1)/(S2) | `Formula`, `restrict`, `restrSize_node_le`, `restrSize_peel_left/right` | `RecMaj3Shrinkage/Defs.lean` |
| 引理 2.2（局部极小性：非单调与单调） | `localMin_of_min_formula`, `localMin_of_min_mono_formula` | `RecMaj3Shrinkage/LocalMin.lean` |
| 封闭五类块族、命题 3.1 与命题 3.2（注：Lean 中零质量态 `EMPTY` 实现为允许集为空的 `dead`） | `BlockDist`, `peel_budget_quarter`, `peelBlock_sum_le`, `sameBlock_cherry_sum_le`, `diffBlock_cherry_sum_le` | `RecMaj3Shrinkage/BlockDist.lean` |
| 引理 4.1（$1/4$ 收缩）与引理 4.2（$2/9$ 收缩） | `sumRestrSize_le_quarter`, `sumRestrSize_full_le` | `RecMaj3Shrinkage/Shrinkage.lean` |
| 定理 1.1（非单调与单调 $9/2$ 复合下界） | `formulaSize_comp_maj3_ge`, `monoFormulaSize_comp_maj3_ge` | `RecMaj3Shrinkage/Shrinkage.lean` |
| 定理 1.2(1)（$T_k$ 精确紧致性） | `Tk_size`, `Tk_isMonotone`, `Tk_localMin`, `sharpness_Tk_exact` | `RecMaj3Shrinkage/Sharpness.lean` |
| 定理 1.3(1)（$\mathrm{MAJ}_3 = 5$、全高度界与 $d_3 \ge 7$） | `maj3_formulaSize`, `maj3_monoFormulaSize`, `brecMaj3_formulaSize_ge`, `brecMaj3_monoFormulaSize_ge`, `brecMaj3_formulaSize_ge_closed`, `brecMaj3_2_ge_23`, `brecMaj3_3_ge_104`, `brecMaj3_3_depth_ge_7` | `RecMaj3Shrinkage/BRecMaj3.lean` |
| 定理 1.3(2)（指数发散与超线性深度） | `brecMaj3_super_spectral`, `brecMaj3_depth_super_linear` | `RecMaj3Shrinkage/BRecMaj3.lean` |
| 定理 1.3(3)（结合 $L_2 \ge 25$ 的强化界） | `brecMaj3_formulaSize_ge_from2`, `brecMaj3_formulaSize_ge_from2_closed`, `brecMaj3_3_ge_113`, `brecMaj3_4_ge_509`, `brecMaj3_5_ge_2291` | `RecMaj3Shrinkage/BRecMaj3.lean` |

此外，独立无依赖验证脚本 `verify.py` 使用 Python 标准库精确有理数运算复核了全部 96 种转移、全部同块与跨块樱桃、$T_1$ 至 $T_4$、$M_1$ 至 $M_3$、$A^{(1)}$ 至 $A^{(3)}$（顶层嵌套与底层序贯对照）、Ueno 式 (6.2) 在 $h = 2$ 至 $10$ 处的对偶审计、$S_2^{\mathrm{mon}}$ 的 24 叶 KW 协议证书，以及 $h = 1$ 至 $10$ 的精确数值对照表。

## 参考文献

[1] I. Dinur and O. Meir. Toward the KRW composition conjecture: Cubic formula lower bounds via communication complexity. *Computational Complexity*, 27(3):375–462, 2018.

[2] D. Gavinsky, O. Meir, O. Weinstein, and A. Wigderson. Toward better formula lower bounds: The composition of a function and a universal relation. *SIAM Journal on Computing*, 46(1):114–131, 2017.

[3] J. Håstad. The shrinkage exponent of De Morgan formulas is 2. *SIAM Journal on Computing*, 27(1):48–64, 1998.

[4] J. Håstad, B. Rossman, R. A. Servedio, and L.-Y. Tan. An average-case depth hierarchy theorem for Boolean circuits. *Journal of the ACM*, 64(5):Article 35, 2017.

[5] P. Høyer, T. Lee, and R. Špalek. Negative weights make adversaries stronger. In *Proceedings of the 39th Annual ACM Symposium on Theory of Computing (STOC)*, pages 526–535, 2007.

[6] M. Karchmer, E. Kushilevitz, and N. Nisan. Fractional covers and communication complexity. *SIAM Journal on Discrete Mathematics*, 8(1):76–92, 1995.

[7] M. Karchmer and A. Wigderson. Monotone circuits for connectivity require super-logarithmic depth. *SIAM Journal on Discrete Mathematics*, 3(2):255–265, 1990.

[8] S. Laplante, T. Lee, and M. Szegedy. The quantum adversary method and classical formula size lower bounds. *Computational Complexity*, 15(2):163–196, 2006.

[9] O. Meir. Toward better depth lower bounds: Two results on the multiplexor relation. *Computational Complexity*, 29(1):Article 4, 2020.

[10] B. W. Reichardt. Reflections for quantum query algorithms. In *Proceedings of the 22nd Annual ACM-SIAM Symposium on Discrete Algorithms (SODA)*, pages 560–569, 2011.

[11] B. W. Reichardt and R. Špalek. Span-program-based quantum algorithm for evaluating formulas. *Theory of Computing*, 8(13):291–319, 2012 (preliminary version in *STOC 2008*, pages 103–112).

[12] B. A. Subbotovskaya. Realizations of linear functions by formulas using $\vee$, $\&$, $-$. *Doklady Akademii Nauk SSSR*, 136(3):553–555, 1961.

[13] K. Ueno. A Stronger LP Bound for Formula Size Lower Bounds via Clique Constraints. In *Proceedings of the 26th International Symposium on Theoretical Aspects of Computer Science (STACS 2009)*, pages 685–696, 2009; journal version in *Theoretical Computer Science*, 434:87–97, 2012.

[14] L. G. Valiant. Short monotone formulae for the majority function. *Journal of Algorithms*, 5(3):363–366, 1984.

[15] S. V. Yablonskii. Realization of a linear function in the class of $\Pi$-schemes. *Doklady Akademii Nauk SSSR*, 94(5):805–806, 1954.
