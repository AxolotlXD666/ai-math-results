# 周期加倍词的最小缺失词：长度集、计数与显式递推

本文完整给出周期加倍词最小缺失词（minimal absent words, MAW）的长度集、逐长度计数与显式递推的证明，并与英文论文 [paper.tex](paper.tex) 保持逐节对齐。

## 1 定义与主定理

**周期加倍词** $w = w(0)w(1)w(2)\cdots \in \{0,1\}^{\mathbb{N}}$ 由递推
$$w(2n) = 0, \qquad w(2n+1) = 1 - w(n) \qquad (n \ge 0)$$
唯一确定（其前缀为 $0100010101000100\cdots$，即态射 $\varphi: 0 \mapsto 01,\ 1 \mapsto 00$ 从 $0$ 出发的不动点，OEIS A096268；等价地，$w(n) = \nu_2(n+1) \bmod 2$）。

对有限二元词 $u = u_0 u_1 \cdots u_{L-1} \in \{0,1\}^L$（采用 $0$-下标）：
- 记 $\mathrm{Fact}(w)$ 为 $w$ 的全体有限连续因子（factor）的集合，$\mathrm{Fact}_L = \{v \in \mathrm{Fact}(w) : |v| = L\}$（约定 $\mathrm{Fact}_0 = \{\varepsilon\}$）。
- 记 $u[1..L-1] = u_1 \cdots u_{L-1}$ 为去首因子，$u[0..L-2] = u_0 \cdots u_{L-2}$ 为去尾因子。
- 称 $u$ 是 $w$ 的**缺失词**，若 $u \notin \mathrm{Fact}(w)$；称 $u$ 是**最小缺失词**（MAW），若 $L \ge 1$、$u \notin \mathrm{Fact}(w)$ 且 $u[1..L-1],\, u[0..L-2] \in \mathrm{Fact}(w)$（由此 $u$ 的一切真因子均属于 $\mathrm{Fact}(w)$）。由于 $0, 1 \in \mathrm{Fact}_1$，每个最小缺失词必满足 $L \ge 2$。
- 记 $\mathcal{M}_L = \{u \in \{0,1\}^L : u \text{ 是 } w \text{ 的 MAW}\}$，$\mathcal{M} = \bigcup_{L \ge 2} \mathcal{M}_L$。
- 定义偶位子词 $E(u) = u_0 u_2 u_4 \cdots$（长度 $\lceil L/2 \rceil$）与奇位子词 $O(u) = u_1 u_3 u_5 \cdots$（长度 $\lfloor L/2 \rfloor$）。
- 对词 $v$ 记 $\bar{v}$ 为逐位取补（$0 \leftrightarrow 1$），对集合 $S$ 记 $\overline{S} = \{\bar{v} : v \in S\}$；记 $\mathbf{0}^r$ 与 $\mathbf{1}^r$ 分别为长度 $r$ 的全零串与全一串。
- 对非空词 $x = x_0 x_1 \cdots x_{m-1}$，定义插零映射
$$\iota(x) = x_0 0 x_1 0 \cdots 0 x_{m-1} \in \{0,1\}^{2m-1},$$
并约定 $\iota(\varepsilon) = \varepsilon$。

**定理 1.1（主定理）.** 令 $L_k = 3 \cdot 2^{k-1} + 1$（$k \ge 1$），即 $L_1 = 4, L_2 = 7, L_3 = 13, L_4 = 25, \dots$。则：
1. **（长度集）** $\mathcal{M}_L \ne \varnothing \iff L \in \{2\} \cup \{L_k : k \ge 1\} = \{2, 4, 7, 13, 25, 49, 97, \dots\}$。
2. **（计数）** $|\mathcal{M}_2| = 1$，且对一切 $k \ge 1$ 有 $|\mathcal{M}_{L_k}| = 2$。因而对每个 $k \ge 1$，累计计数为 $\#\{u \in \mathcal{M} : |u| \le L_k\} = 2k + 1$。
3. **（显式递推）** $\mathcal{M}_2 = \{11\}$，$\mathcal{M}_4 = \{0000, 1001\}$，且对一切 $k \ge 2$ 有
$$\mathcal{M}_{L_k} = \iota\bigl(\overline{\mathcal{M}_{L_{k-1}}}\bigr).$$

**推论 1.2.** $|\mathcal{M}| = \infty$。（这与 Mignosi–Restivo–Sciortino 关于「无限词的最小缺失词集有限当且仅当该词最终周期」的经典定理一致；本文进一步给出了精确的长度集、逐长度计数与显式递推。）

## 2 因子结构与 $E/O$ 二分律

周期加倍词的核心结构在于偶下标恒为 $0$、奇下标为自身取补。这一性质给出有限因子成员关系的精确刻画。

**引理 2.1（$E/O$ 二分律）.** 对任意 $L \ge 1$ 与任意 $u \in \{0,1\}^L$，
$$u \in \mathrm{Fact}(w) \iff \Bigl[E(u) = \mathbf{0}^{\lceil L/2 \rceil} \;\wedge\; O(u) \in \overline{\mathrm{Fact}}_{\lfloor L/2 \rfloor}\Bigr] \;\vee\; \Bigl[O(u) = \mathbf{0}^{\lfloor L/2 \rfloor} \;\wedge\; E(u) \in \overline{\mathrm{Fact}}_{\lceil L/2 \rceil}\Bigr]. \tag{2.1}$$

*证明.* **（$\Rightarrow$）** 设 $u = w[i..i+L-1]$，即对 $0 \le t < L$ 有 $u_t = w(i+t)$。
- 若 $i = 2q$ 为偶：对每个偶下标 $t = 2r < L$，有 $u_{2r} = w(2(q+r)) = 0$，故 $E(u) = \mathbf{0}^{\lceil L/2 \rceil}$；对每个奇下标 $t = 2r+1 < L$，有 $u_{2r+1} = w(2(q+r)+1) = 1 - w(q+r)$，故 $O(u) = \overline{w[q..q+\lfloor L/2 \rfloor - 1]} \in \overline{\mathrm{Fact}}_{\lfloor L/2 \rfloor}$。这给出式 (2.1) 的第一支。
- 若 $i = 2q+1$ 为奇：对每个偶下标 $t = 2r < L$，有 $u_{2r} = w(2(q+r)+1) = 1 - w(q+r)$，故 $E(u) = \overline{w[q..q+\lceil L/2 \rceil - 1]} \in \overline{\mathrm{Fact}}_{\lceil L/2 \rceil}$；对每个奇下标 $t = 2r+1 < L$，有 $u_{2r+1} = w(2(q+r+1)) = 0$，故 $O(u) = \mathbf{0}^{\lfloor L/2 \rfloor}$。这给出式 (2.1) 的第二支。

**（$\Leftarrow$）** 若第一支成立，取 $q \ge 0$ 使 $\overline{w[q..q+\lfloor L/2 \rfloor - 1]} = O(u)$（当 $\lfloor L/2 \rfloor = 0$ 即 $L = 1$ 时任取 $q = 0$），令 $i = 2q$。则对偶 $t = 2r < L$ 有 $w(i+t) = w(2(q+r)) = 0 = u_{2r}$，对奇 $t = 2r+1 < L$ 有 $w(i+t) = 1 - w(q+r) = u_{2r+1}$，故 $u = w[i..i+L-1] \in \mathrm{Fact}(w)$。若第二支成立，取 $q \ge 0$ 使 $\overline{w[q..q+\lceil L/2 \rceil - 1]} = E(u)$，令 $i = 2q+1$，同理得 $u = w[i..i+L-1] \in \mathrm{Fact}(w)$。$\square$

由此立即得到 $w$ 中全零与全一游程的界。先确立 $11$ 缺失。

**命题 2.2.** $11 \notin \mathrm{Fact}(w)$，且 $\mathcal{M}_2 = \{11\}$。

*证明.* 若 $w(i) = w(i+1) = 1$，则 $i$ 与 $i+1$ 中必有一个为偶，与 $w(2n) = 0$ 矛盾。故 $11 \notin \mathrm{Fact}(w)$。另一方面，$w[0..3] = 0100$ 包含 $0, 1$ 及全部三个其余长度 $2$ 的词 $00, 01, 10$，故 $\mathcal{M}_2 = \{11\}$。$\square$

**引理 2.3（零游程恰为 $1, 2, 3$）.** 对正整数 $r \ge 1$，$\mathbf{0}^r \in \mathrm{Fact}(w) \iff 1 \le r \le 3$。

*证明.* 因为 $w[0..4] = 01000$，故 $\mathbf{0}^1, \mathbf{0}^2, \mathbf{0}^3 \in \mathrm{Fact}(w)$。反之，假设 $\mathbf{0}^4 \in \mathrm{Fact}(w)$，由引理 2.1（$L = 4$），其偶位与奇位子词均为 $00$，两支均要求 $00 \in \overline{\mathrm{Fact}}_2$，即 $11 \in \mathrm{Fact}_2$，与命题 2.2 矛盾。故 $\mathbf{0}^4 \notin \mathrm{Fact}(w)$，从而对一切 $r \ge 4$ 有 $\mathbf{0}^r \notin \mathrm{Fact}(w)$。$\square$

在单侧全零的情形下，式 (2.1) 简化如下。

**推论 2.4.** 设 $L \ge 1$，$u \in \{0,1\}^L$。
1. 若 $E(u) = \mathbf{0}^{\lceil L/2 \rceil}$，则 $u \in \mathrm{Fact}(w) \iff O(u) \in \overline{\mathrm{Fact}}_{\lfloor L/2 \rfloor}$。
2. 若 $O(u) = \mathbf{0}^{\lfloor L/2 \rfloor}$，且满足「$L$ 为偶」或「$E(u) \ne \mathbf{0}^{\lceil L/2 \rceil}$」之一（特别地，对一切 $L \ge 4$ 自动成立），则 $u \in \mathrm{Fact}(w) \iff E(u) \in \overline{\mathrm{Fact}}_{\lceil L/2 \rceil}$。

*证明.* (1) 若式 (2.1) 第二支成立，则 $O(u) = \mathbf{0}^{\lfloor L/2 \rfloor}$ 且 $\mathbf{0}^{\lceil L/2 \rceil} \in \overline{\mathrm{Fact}}_{\lceil L/2 \rceil}$。因 $\lceil L/2 \rceil \ge \lfloor L/2 \rfloor$ 且因子集对取子因子封闭，必有 $\mathbf{0}^{\lfloor L/2 \rfloor} \in \overline{\mathrm{Fact}}_{\lfloor L/2 \rfloor}$，即第一支亦成立。
(2) 若 $E(u) \ne \mathbf{0}^{\lceil L/2 \rceil}$，则式 (2.1) 第一支不成立；若 $L$ 为偶，则 $\lceil L/2 \rceil = \lfloor L/2 \rfloor$，当第一支成立时 $E(u) = O(u) = \mathbf{0}^{L/2} \in \overline{\mathrm{Fact}}_{L/2}$，故第二支亦成立。当 $L \ge 4$ 时 $\lfloor L/2 \rfloor \ge 2$，由命题 2.2 知 $\mathbf{0}^{\lfloor L/2 \rfloor} \notin \overline{\mathrm{Fact}}_{\lfloor L/2 \rfloor}$，第一支在 $E(u) = \mathbf{0}^{\lceil L/2 \rceil}$ 时同样不成立。$\square$

（注：当 $L = 3$ 且 $u = 000$ 时，$O(u) = 0$、$E(u) = 00 \notin \overline{\mathrm{Fact}}_2$，但 $000 \in \mathrm{Fact}_3$ 经由第一支成立；故 (2) 中的附加条件不可省略。）

## 3 分支分类

按 $E(u)$ 与 $O(u)$ 是否全零，可将最小缺失词分为四种情形。下面三条引理依次排除其余三类，证明当 $L \ge 5$ 时最小缺失词只能落在「$L$ 为奇、$E(u) \ne \mathbf{0}$ 且 $O(u) = \mathbf{0}$」这一单支上。

**引理 3.1（排除 $E = \mathbf{0},\, O \ne \mathbf{0}$）.** 不存在 $u \in \mathcal{M}_L$ 满足 $E(u) = \mathbf{0}^{\lceil L/2 \rceil}$ 且 $O(u) \ne \mathbf{0}^{\lfloor L/2 \rfloor}$。

*证明.* 反设存在这样的 $u \in \mathcal{M}_L$。因 $O(u) \ne \mathbf{0}$，必有 $L \ge 2$。若 $L = 2$，则 $u_0 = 0,\, u_1 = 1$，但 $01 \in \mathrm{Fact}_2$，与 $u$ 缺失矛盾。
故 $L \ge 3$。由最小性，去首因子 $P = u[1..L-1] \in \mathrm{Fact}(w)$。注意到 $P$ 的偶位子词恰好为 $E(P) = u_1 u_3 \cdots = O(u) \ne \mathbf{0}$，因此 $P$ 不能满足式 (2.1) 的第一支，必满足第二支，从而 $E(P) = O(u) \in \overline{\mathrm{Fact}}_{\lfloor L/2 \rfloor}$。结合 $E(u) = \mathbf{0}^{\lceil L/2 \rceil}$，由式 (2.1) 第一支得 $u \in \mathrm{Fact}(w)$，与 $u$ 缺失矛盾。$\square$

**引理 3.2（两侧皆非零仅 $L \le 4$）.** 若 $u \in \mathcal{M}_L$ 满足 $E(u) \ne \mathbf{0}^{\lceil L/2 \rceil}$ 且 $O(u) \ne \mathbf{0}^{\lfloor L/2 \rfloor}$，则 $L \le 4$；且 $L = 2$ 时 $u = 11$，$L = 4$ 时 $u = 1001$。

*证明.* 若 $L = 2$，由条件得 $u_0 = u_1 = 1$，即 $u = 11 \in \mathcal{M}_2$。现设 $L \ge 3$，记去首因子 $P = u[1..L-1] \in \mathrm{Fact}(w)$ 与去尾因子 $Q = u[0..L-2] \in \mathrm{Fact}(w)$。

- **情形 1：$L = 2m - 1$ 为奇（$m \ge 2$）。** 此时 $E(P) = u_1 u_3 \cdots u_{2m-3} = O(u) \ne \mathbf{0}$，故 $P$ 在式 (2.1) 中只能走第二支，得 $O(P) = u_2 u_4 \cdots u_{2m-2} = \mathbf{0}^{m-1}$。同时 $O(Q) = u_1 u_3 \cdots u_{2m-3} = O(u) \ne \mathbf{0}$，故 $Q$ 不能走第二支，必走第一支，得 $E(Q) = u_0 u_2 \cdots u_{2m-4} = \mathbf{0}^{m-1}$。两式合得 $E(u) = u_0 u_2 \cdots u_{2m-2} = \mathbf{0}^m$，与 $E(u) \ne \mathbf{0}^m$ 矛盾。故 $L$ 不能为奇数。
- **情形 2：$L = 2m$ 为偶（$m \ge 2$）。** 此时 $E(P) = u_1 u_3 \cdots u_{2m-1} = O(u) \ne \mathbf{0}$，故 $P$ 走第二支，得 $O(P) = u_2 u_4 \cdots u_{2m-2} = \mathbf{0}^{m-1}$。同时 $E(Q) = u_0 u_2 \cdots u_{2m-2} = E(u) \ne \mathbf{0}$，故 $Q$ 走第二支，得 $O(Q) = u_1 u_3 \cdots u_{2m-3} = \mathbf{0}^{m-1}$。两式合得 $u_1 = u_2 = \cdots = u_{2m-2} = 0$。再由 $E(u) \ne \mathbf{0}$ 得 $u_0 = 1$，由 $O(u) \ne \mathbf{0}$ 得 $u_{2m-1} = 1$，故 $u = 1\,\mathbf{0}^{2m-2}\,1$。于是 $P = \mathbf{0}^{2m-2} 1 \in \mathrm{Fact}(w)$ 包含因子 $\mathbf{0}^{2m-2}$；由引理 2.3 得 $2m - 2 \le 3$，即 $m \le 2$、$L \le 4$。当 $L = 4$ 时必有 $u = 1001$，因 $E(1001) = 10 \ne 00$ 且 $O(1001) = 01 \ne 00$，由引理 2.1 知 $1001 \notin \mathrm{Fact}(w)$，而 $w[0..5] = 010001$ 含去首 $001 = w[3..5]$ 与去尾 $100 = w[1..3]$，故 $1001 \in \mathcal{M}_4$。$\square$

**引理 3.3（两侧皆零仅 $L = 4$）.** 若 $u \in \mathcal{M}_L$ 满足 $E(u) = \mathbf{0}^{\lceil L/2 \rceil}$ 且 $O(u) = \mathbf{0}^{\lfloor L/2 \rfloor}$，则 $L = 4$ 且 $u = 0000$。

*证明.* 条件等价于 $u = \mathbf{0}^L$。由引理 2.3，$u \notin \mathrm{Fact}(w)$ 当且仅当 $L \ge 4$，而其去首与去尾均为 $\mathbf{0}^{L-1} \in \mathrm{Fact}(w)$ 当且仅当 $L - 1 \le 3$。故 $L = 4$ 且 $u = 0000 \in \mathcal{M}_4$。$\square$

**定理 3.4（分支分类）.** 设 $u \in \mathcal{M}_L$ 且 $L \ge 5$。则 $L$ 必为奇数，且 $E(u) \ne \mathbf{0}^{\lceil L/2 \rceil}$、$O(u) = \mathbf{0}^{\lfloor L/2 \rfloor}$；换言之，$L = 2m - 1$（$m \ge 3$）且 $u = \iota(x)$，其中 $x = E(u) \in \{0,1\}^m \setminus \{\mathbf{0}^m\}$。

*证明.* 由引理 3.1、3.2、3.3，当 $L \ge 5$ 时只能有 $E(u) \ne \mathbf{0}^{\lceil L/2 \rceil}$ 且 $O(u) = \mathbf{0}^{\lfloor L/2 \rfloor}$。若 $L = 2r$ 为偶，则 $Q = u[0..2r-2]$ 满足 $E(Q) = E(u) \ne \mathbf{0}^r$ 且 $O(Q) = \mathbf{0}^{r-1}$。因 $Q \in \mathrm{Fact}(w)$ 且 $E(Q) \ne \mathbf{0}^r$，由推论 2.4(2) 得 $E(u) = E(Q) \in \overline{\mathrm{Fact}}_r$。再对 $u$ 用推论 2.4(2)（此时 $O(u) = \mathbf{0}^r$ 且 $E(u) \ne \mathbf{0}^r$）即得 $u \in \mathrm{Fact}(w)$，矛盾。因此 $L = 2m - 1$ 为奇（$m \ge 3$），且 $O(u) = \mathbf{0}^{m-1}$ 等价于 $u = \iota(E(u))$。$\square$

## 4 归约定理

定理 3.4 将长度 $L \ge 5$ 的全部最小缺失词化归为形如 $\iota(x)$ 的奇长度词。下面证明 $\iota$ 在补集作用下将 $\mathcal{M}_m$ 双射到 $\mathcal{M}_{2m-1}$。

**定理 4.1（归约定理）.** 设 $m \ge 3$ 且 $x \in \{0,1\}^m$。则
$$\iota(x) \in \mathcal{M}_{2m-1} \iff \bar{x} \in \mathcal{M}_m \;\text{ 且 }\; x \ne \mathbf{0}^m.$$

*证明.* 记 $u = \iota(x) = x_0 0 x_1 0 \cdots 0 x_{m-1}$，则 $E(u) = x$，$O(u) = \mathbf{0}^{m-1}$。

若 $x = \mathbf{0}^m$，则 $u = \mathbf{0}^{2m-1}$；由于 $m \ge 3$，有 $2m - 2 \ge 4$，由引理 2.3 知去首因子 $u[1..2m-2] = \mathbf{0}^{2m-2} \notin \mathrm{Fact}(w)$，故 $u \notin \mathcal{M}_{2m-1}$。因此命题两侧均要求 $x \ne \mathbf{0}^m$。

下设 $x \ne \mathbf{0}^m$。分别检验缺失性与最小性：
1. **缺失性：** 因为 $O(u) = \mathbf{0}^{m-1}$ 且 $E(u) = x \ne \mathbf{0}^m$，推论 2.4(2) 给出
$$u \notin \mathrm{Fact}(w) \iff x \notin \overline{\mathrm{Fact}}_m \iff \bar{x} \notin \mathrm{Fact}_m.$$
2. **去首因子：** 令 $P = u[1..2m-2] = 0 x_1 0 x_2 \cdots 0 x_{m-1}$（长 $2m-2$），则 $E(P) = \mathbf{0}^{m-1}$，$O(P) = x[1..m-1]$。由推论 2.4(1) 得
$$P \in \mathrm{Fact}(w) \iff x[1..m-1] \in \overline{\mathrm{Fact}}_{m-1} \iff \bar{x}[1..m-1] \in \mathrm{Fact}_{m-1}.$$
3. **去尾因子：** 令 $Q = u[0..2m-3] = x_0 0 x_1 0 \cdots x_{m-2} 0$（长 $2m-2$），则 $E(Q) = x[0..m-2]$，$O(Q) = \mathbf{0}^{m-1}$。因 $2m - 2$ 为偶，由推论 2.4(2) 得
$$Q \in \mathrm{Fact}(w) \iff x[0..m-2] \in \overline{\mathrm{Fact}}_{m-1} \iff \bar{x}[0..m-2] \in \mathrm{Fact}_{m-1}.$$

合并上述三条等价式即得 $\iota(x) \in \mathcal{M}_{2m-1} \iff \bar{x} \in \mathcal{M}_m$。$\square$

## 5 基底计算与主定理证明

先由引理 2.1 逐层算出 $L \le 4$ 的因子集，从而确定 $\mathcal{M}_3$ 与 $\mathcal{M}_4$。

**命题 5.1.** $w$ 的短因子集为
$$\mathrm{Fact}_2 = \{00, 01, 10\}, \qquad \mathrm{Fact}_3 = \{000, 001, 010, 100, 101\},$$
$$\mathrm{Fact}_4 = \{0001, 0010, 0100, 0101, 1000, 1010\}.$$
因而 $\mathcal{M}_3 = \varnothing$ 且 $\mathcal{M}_4 = \{0000, 1001\}$。

*证明.* 由 $\mathrm{Fact}_1 = \overline{\mathrm{Fact}}_1 = \{0, 1\}$ 与引理 2.1 逐层生成：
- **$L = 2$：** 第一支（$E = 0,\, O \in \{0,1\}$）给出 $\{00, 01\}$，第二支（$O = 0,\, E \in \{0,1\}$）给出 $\{00, 10\}$，并集为 $\mathrm{Fact}_2 = \{00, 01, 10\}$，从而 $\overline{\mathrm{Fact}}_2 = \{01, 10, 11\}$。
- **$L = 3$：** 第一支（$E = 00,\, O \in \{0,1\}$）给出 $\{000, 010\}$，第二支（$O = 0,\, E \in \overline{\mathrm{Fact}}_2$）给出 $\{001, 100, 101\}$，并集为 $\mathrm{Fact}_3 = \{000, 001, 010, 100, 101\}$。其余三个长度 $3$ 的词 $011, 110, 111$ 均含 $11 \notin \mathrm{Fact}_2$，故皆非最小，得 $\mathcal{M}_3 = \varnothing$。
- **$L = 4$：** 第一支（$E = 00,\, O \in \overline{\mathrm{Fact}}_2$）给出 $\{0001, 0100, 0101\}$，第二支（$O = 00,\, E \in \overline{\mathrm{Fact}}_2$）给出 $\{0010, 1000, 1010\}$，并集为 $\mathrm{Fact}_4$（共 $6$ 个词）。其余 $16 - 6 = 10$ 个缺失词中，含 $11$ 的 $8$ 个词（$0011, 0110, 0111, 1011, 1100, 1101, 1110, 1111$）各自包含长度为 $3$ 且含 $11$ 的真因子，均不在 $\mathrm{Fact}_3$ 中；剩下的仅 $0000$ 与 $1001$，其长度 $3$ 的真因子分别为 $000, 000$ 与 $001, 100$，皆在 $\mathrm{Fact}_3$ 中。故 $\mathcal{M}_4 = \{0000, 1001\}$。$\square$

*定理 1.1 的证明.* 由命题 2.2 与命题 5.1，已确定 $\mathcal{M}_2 = \{11\}$、$\mathcal{M}_3 = \varnothing$、$\mathcal{M}_4 = \{0000, 1001\}$。

对 $L \ge 5$，由定理 3.4：若 $L$ 为偶，则 $\mathcal{M}_L = \varnothing$；若 $L = 2m - 1$（$m \ge 3$），则 $\mathcal{M}_{2m-1} \subseteq \iota(\{0,1\}^m \setminus \{\mathbf{0}^m\})$。又对任意 $m \ge 3$，全一词 $\mathbf{1}^m$ 包含因子 $11 \notin \mathrm{Fact}_2$，故 $\mathbf{1}^m \notin \mathcal{M}_m$；等价地，若 $\bar{x} \in \mathcal{M}_m$ 则自动满足 $x \ne \mathbf{0}^m$。因此定理 4.1 给出对一切 $m \ge 3$ 的集合等式
$$\mathcal{M}_{2m-1} = \iota\bigl(\overline{\mathcal{M}_m}\bigr). \tag{5.1}$$
因映射 $x \mapsto \iota(\bar{x})$ 为单射，故对一切 $m \ge 3$ 有 $|\mathcal{M}_{2m-1}| = |\mathcal{M}_m|$。

(1) **（长度集）** 对 $L \ge 2$ 用强归纳法证明 $\mathcal{M}_L \ne \varnothing \iff L \in \{2\} \cup \{L_k : k \ge 1\}$。对 $L \in \{2, 3, 4\}$ 已验证（$L_1 = 4$）。设 $L \ge 5$：若 $L$ 为偶，则 $\mathcal{M}_L = \varnothing$ 且 $L \notin \{2\} \cup \{L_k\}$；若 $L = 2m - 1$（$m \ge 3$），由式 (5.1) 与归纳假设，
$$\mathcal{M}_{2m-1} \ne \varnothing \iff \mathcal{M}_m \ne \varnothing \iff m \in \{L_k : k \ge 1\},$$
而 $2 L_k - 1 = 2(3 \cdot 2^{k-1} + 1) - 1 = 3 \cdot 2^k + 1 = L_{k+1}$，故归纳成立。

(2) **（计数）** $|\mathcal{M}_2| = 1$（命题 2.2），$|\mathcal{M}_{L_1}| = |\mathcal{M}_4| = 2$（命题 5.1）。由式 (5.1) 及单射性，对一切 $k \ge 2$ 有 $|\mathcal{M}_{L_k}| = |\mathcal{M}_{L_{k-1}}| = 2$。由于小于等于 $L_k$ 的非空长度恰为 $2, L_1, \dots, L_k$，累计计数为 $1 + 2k$。

(3) **（显式递推）** 在式 (5.1) 中取 $m = L_{k-1} \ge 4$（$k \ge 2$），即得 $\mathcal{M}_{L_k} = \iota(\overline{\mathcal{M}_{L_{k-1}}})$。$\square$

由式 (5.1) 可直接写出前几层的最小缺失词：
- $\mathcal{M}_2 = \{11\}$，
- $\mathcal{M}_4 = \{0000, 1001\}$，
- $\mathcal{M}_7 = \{0010100, 1010101\}$，
- $\mathcal{M}_{13} = \{0010001000100, 1010001000101\}$。

## 6 形式化与计算验证

上述主定理已在 `lean/Problems/P87.lean`（依托 `lean/Problems/P93.lean` 中广义周期加倍词 $k \ge 2$ 的形式化在 $k = 2$ 处的实例化）中以 Lean 4 / Mathlib 完整形式化，不含任何 `sorry` 或 `native_decide`。`lean/Audit.lean` 对核心导出定理 `P87.maw_length_set`、`P87.maw_card_two`、`P87.maw_card_Lk`、`P87.maw_recursion` 的公理审计表明，全部证明仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`。根目录的独立脚本 `verify.py` 对 $L \le 16$ 穷举检验了 $E/O$ 二分律，并在 $L \le 100$ 范围内独立复核了全部长度集、计数与递推关系。
