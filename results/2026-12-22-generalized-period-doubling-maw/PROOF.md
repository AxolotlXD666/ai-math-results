# 广义周期加倍词 $p_k$ 的最小缺失词：完整证明

本文给出广义周期加倍词 $p_k$（$k \ge 2$）的最小缺失词（minimal absent words，简称 MAW）的完整结构刻画与闭式计数证明。章节编号与英文论文 `paper.tex` 一一对应，全部主定理与核心引理均已在 Lean 4（`lean/Problems/P93.lean`）中完成形式化验证；根目录脚本 `verify.py` 仅作独立有限交叉检验，不参与任何数学推导。

## 1 记号与主定理

固定整数 $k \ge 2$。对正整数 $x \ge 1$，记 $\nu_k(x)$ 为 $k$ 整除 $x$ 的最高幂次（即 $k^{\nu_k(x)} \mid x$ 且 $k^{\nu_k(x)+1} \nmid x$）。**广义周期加倍词** $w = p_k = (w(n))_{n \ge 0} \in \{0,1\}^{\mathbb{N}}$ 定义为
$$w(n) = \nu_k(n+1) \bmod 2 \qquad (n \ge 0).$$
当 $k = 2$ 时，$p_2$ 即经典的周期加倍词（OEIS A096268）。

对 $0 \le a \le b$，记 $w[a..b) = w(a)w(a+1)\cdots w(b-1)$ 为 $w$ 的长 $b-a$ 因子。对长度 $L \ge 1$，记 $\mathrm{Fact}_L$ 为 $w$ 的全部长 $L$ 因子之集，并记 $\mathrm{Fact} = \bigcup_{L \ge 1} \mathrm{Fact}_L$。对有限词 $u \in \{0,1\}^L$（$L \ge 1$），以 $0, 1, \dots, L-1$ 下标索引其字母；当 $L \ge 2$ 时，记 $u[1..]$ 与 $u[..L-2]$ 分别为删去首字母与删去尾字母后得到的长 $L-1$ 词。若 $u \notin \mathrm{Fact}_L$，则称 $u$ **缺失**；若 $u$ 缺失且 $u[1..], u[..L-2] \in \mathrm{Fact}_{L-1}$，则称 $u$ 为 $p_k$ 的**最小缺失词（MAW）**。记 $\mathcal{M}_L$ 为 $p_k$ 的长 $L$ 最小缺失词之集。因为 $w(0) = 0$ 且 $w(k-1) = 1$，故 $0, 1 \in \mathrm{Fact}_1$，从而 $\mathcal{M}_1 = \varnothing$。

对词 $u \in \{0,1\}^L$ 与整数 $c \in [0, \min(k,L)-1]$，定义 $u$ 在剩余类 $c \pmod k$ 上的**列投影**为
$$\pi_c(u) = \bigl(u[c],\, u[c+k],\, u[c+2k],\, \dots\bigr),$$
取遍所有满足 $c + jk < L$ 的非负整数 $j$，其长度记为 $m_c(u) = \lfloor (L - 1 - c)/k \rfloor + 1 \ge 1$。对二元词 $v$，记 $\overline{v}$ 为逐位取补（$0 \leftrightarrow 1$）所得之词。对任意 $m \ge 1$ 与 $\beta \in \{0,1\}^m$，定义**提升映射** $\sigma_k(\beta) \in \{0,1\}^{1 + k(m-1)}$ 为
$$\sigma_k(\beta)[t] = \begin{cases} 1 - \beta[j], & \text{若 } t = jk \text{（}0 \le j < m\text{）}, \\ 0, & \text{若 } k \nmid t. \end{cases}$$
对正整数 $t \ge 1$，记 $\mathrm{core}_k(t) = t / k^{\nu_k(t)}$ 为 $t$ 去掉全部因子 $k$ 后的无 $k$ 核心；按定义恒有 $\mathrm{core}_k(t) \ge 1$ 且 $k \nmid \mathrm{core}_k(t)$。

**定理 1.1（结构定理）.** 设 $k \ge 2$，$L \ge 2$。则 $\mathcal{M}_L$ 由以下三族穷尽构成：
1. 若 $L = 2k$，则 $0^{2k} \in \mathcal{M}_{2k}$；
2. 若 $2 \le L \le 2k$ 且 $L \ne k+1$，则 $10^{L-2}1 \in \mathcal{M}_L$；
3. 若 $L \equiv 1 \pmod k$ 且 $L \ge k+1$，记 $q = (L-1)/k \ge 1$，则
   $$\mathcal{M}_L = \bigl\{\sigma_k(\beta) : \beta \in \mathcal{M}_{q+1},\ \beta \ne 1^{q+1}\bigr\};$$
4. 其余情形 $\mathcal{M}_L = \varnothing$。

此外，族 (1) 与族 (2) 仅在 $L = 2k$ 时同时出现，此时给出两个互异词 $0^{2k} \ne 10^{2k-2}1$；族 (3) 与族 (1)、(2) 均不相交。

**定理 1.2（闭式计数）.** 设 $k \ge 2$。则 $|\mathcal{M}_2| = 1$（$\mathcal{M}_2 = \{11\}$）；对一切 $L \ge 3$，
$$|\mathcal{M}_L| = \phi_k\bigl(\mathrm{core}_k(L-1)\bigr), \qquad
\phi_k(j) = \begin{cases}
2, & j = 2k - 1, \\
1, & 2 \le j \le 2k - 2, \\
0, & j = 1 \text{ 或 } j > 2k - 1.
\end{cases}$$
特别地，对 $L \ge 2$，$\mathcal{M}_L \ne \varnothing$ 当且仅当 $L = 2$ 或 $2 \le \mathrm{core}_k(L-1) \le 2k - 1$。

**推论 1.3（经典情形 $k = 2$）.** 当 $k = 2$ 时，$\mathrm{core}_2(t)$ 恒为奇数，而区间 $[2, 2k-2] = \{2\}$ 不含奇数，故 $\phi_2(\mathrm{core}_2(L-1)) \ne 0$ 当且仅当 $\mathrm{core}_2(L-1) = 3$，此时取值为 $2$。因此，对经典周期加倍词 $p_2$，有 $|\mathcal{M}_2| = 1$，对所有形如 $L = 3 \cdot 2^e + 1$（$e \ge 0$）的长度有 $|\mathcal{M}_L| = 2$，其余所有长度上 $\mathcal{M}_L = \varnothing$。

**注 1.4.** 因为 $\mathrm{core}_k(t)$ 按定义不被 $k$ 整除，所以 $j = k$ 永远不会作为 $\mathrm{core}_k(L-1)$ 的取值出现，从而在定理 1.2 的分段定义中无需对 $j = k$ 另作排除。唯一导致 $\mathcal{M}_L = \varnothing$ 的内部值为 $j = 1$（对应 $L - 1 = k^e$，$e \ge 1$），其组合根源在于 $L = k+1$ 时唯一的候选提升源 $1^2 \in \mathcal{M}_2$ 被族 (3) 的条件 $\beta \ne 1^{q+1}$ 排除。

## 2 块律与零游程结构

本节从 $\nu_k$ 的定义直接导出 $w = p_k$ 的块状递推规律、$1$ 的分布及极大零游程长度。

**引理 2.1（块律）.** 对一切 $n \ge 0$ 与 $0 \le r \le k-1$，
$$w(kn + r) = \begin{cases} 0, & 0 \le r \le k - 2, \\ 1 - w(n), & r = k - 1. \end{cases}$$

*证明.* 当 $0 \le r \le k-2$ 时，$kn + r + 1 \equiv r + 1 \not\equiv 0 \pmod k$，故 $\nu_k(kn + r + 1) = 0$，从而 $w(kn + r) = 0$。当 $r = k - 1$ 时，$kn + (k - 1) + 1 = k(n + 1)$，故 $\nu_k(k(n + 1)) = 1 + \nu_k(n + 1)$，模 $2$ 后奇偶性翻转，得 $w(kn + k - 1) = 1 - w(n)$。$\square$

**引理 2.2（$1$ 的位置、孤立性与间距）.** 记 $Z = \{n \ge 0 : w(n) = 0\}$。则：
1. $w(i) = 1$ 当且仅当 $i \equiv k - 1 \pmod k$ 且 $w((i - k + 1)/k) = 0$；特别地，$w^{-1}(1) = \{kn + k - 1 : n \in Z\}$。
2. 不存在 $i \ge 0$ 使 $w(i) = w(i+1) = 1$。
3. $w^{-1}(1)$ 中任意两个相邻元素（其间不含其他 $1$）的距离属于 $\{k, 2k\}$。

*证明.*
(1) 若 $i \not\equiv k - 1 \pmod k$，则由引理 2.1 得 $w(i) = 0$。若 $i \equiv k - 1 \pmod k$，写 $i = kn + k - 1$（$n \ge 0$），由引理 2.1 得 $w(i) = 1 - w(n)$，故 $w(i) = 1 \iff w(n) = 0$。

(2) 若 $w(i) = w(i+1) = 1$，则由 (1) 必有 $i \equiv k - 1 \pmod k$ 且 $i + 1 \equiv k - 1 \pmod k$，从而 $k \mid 1$，与 $k \ge 2$ 矛盾。

(3) 设 $i < j$ 为 $w^{-1}(1)$ 中相邻两元。由 (1) 可写 $i = kn_1 + k - 1$、$j = kn_2 + k - 1$，其中 $n_1 < n_2$ 为 $Z$ 中相邻两元。若 $n_2 - n_1 \ge 3$，则 $n_1 + 1 \notin Z$ 且 $n_1 + 2 \notin Z$，即 $w(n_1 + 1) = w(n_1 + 2) = 1$，与 (2) 矛盾。因此 $n_2 - n_1 \in \{1, 2\}$，从而 $j - i = k(n_2 - n_1) \in \{k, 2k\}$。$\square$

**引理 2.3（零游程与基本因子）.** 称 $w$ 中极大连续全零片段的长度为**零游程**。则：
1. $w$ 的零游程集合恰为 $\{k - 1, 2k - 1\}$，且两种长度均出现；
2. 对任意 $L \ge 1$，$0^L \in \mathrm{Fact}_L$ 当且仅当 $L \le 2k - 1$；
3. 对任意 $a \ge 0$，$10^a1 \in \mathrm{Fact}_{a+2}$ 当且仅当 $a + 1 \in \{k, 2k\}$；且 $0^a1, 10^a \in \mathrm{Fact}_{a+1}$ 当且仅当 $a \le 2k - 1$。

*证明.*
(1) 对一切 $m \ge 0$，因 $k \nmid (k^m + 1)$，有 $w(k^m) = 0$；而 $\nu_k(k^m) = m$，故 $m$ 为奇数时 $w(k^m - 1) = 1$。由此 $0$ 与 $1$ 均在 $w$ 中出现无穷多次，故每个极大零游程要么是前缀，要么夹在两个相邻的 $1$ 之间。
对前缀：因 $w(0) = \nu_k(1) \bmod 2 = 0$，引理 2.1（取 $n = 0$）给出 $w(0) = \dots = w(k-2) = 0$ 且 $w(k-1) = 1$，故前缀零游程长为 $k - 1$。
对夹在两个相邻 $1$ 之间的零游程：由引理 2.2(3)，其长度等于相邻 $1$ 的距离减 $1$，故属于 $\{k - 1, 2k - 1\}$。
下面验证两种长度均出现：
- 长度 $2k - 1$：因 $\nu_k(k - 1) = 0$、$\nu_k(k) = 1$、$\nu_k(k + 1) = 0$，有 $k - 2, k \in Z$ 而 $k - 1 \notin Z$（对 $k = 2$，$k - 2 = 0$ 亦满足 $\nu_2(1) = 0$），故 $w$ 在位置 $k^2 - k - 1$ 与 $k^2 + k - 1$ 处为相邻的两个 $1$，其间夹一段长 $2k - 1$ 的零游程。
- 长度 $k - 1$：因 $\nu_k(k^2 - 1) = 0$ 且 $\nu_k(k^2) = 2$，有 $k^2 - 2, k^2 - 1 \in Z$ 相邻，故其对应的两个 $1$ 之间夹一段长 $k - 1$ 的零游程。

(2) $0^L \in \mathrm{Fact}_L$ 当且仅当存在长度不小于 $L$ 的零游程，由 (1) 即等价于 $L \le \max\{k - 1, 2k - 1\} = 2k - 1$。

(3) $10^a1$ 作为因子出现，当且仅当存在相邻的两个 $1$ 相距 $a + 1$，由引理 2.2(3) 与 (1) 中两种间距均出现可知，这等价于 $a + 1 \in \{k, 2k\}$。对于 $0^a1$：若 $0^a1 \in \mathrm{Fact}_{a+1}$，则 $0^a \in \mathrm{Fact}_a$，由 (2) 得 $a \le 2k - 1$；反之若 $0 \le a \le 2k - 1$，由 (1) 存在一段夹在两个 $1$ 之间的长 $2k - 1$ 零游程，取其后缀 $0^a$ 连同右侧的 $1$ 即得 $0^a1 \in \mathrm{Fact}_{a+1}$。对 $10^a$ 取左侧的 $1$ 连同该游程前缀 $0^a$，完全对称。$\square$

## 3 列投影判据

本节建立刻画 $p_k$ 因子的核心工具——列投影判据。它将长 $L$ 词的因子判定归约到某一剩余类上的取补列投影。

**引理 3.1（列投影判据）.** 设 $L \ge 1$ 且 $u \in \{0,1\}^L$。则 $u \in \mathrm{Fact}_L$ 当且仅当存在 $c \in \{0, 1, \dots, \min(k, L) - 1\}$ 同时满足以下两条件：
- $(\mathrm{a})_c$：对所有满足 $0 \le t < L$ 且 $t \not\equiv c \pmod k$ 的下标 $t$，均有 $u[t] = 0$；
- $(\mathrm{b})_c$：$\overline{\pi_c(u)} \in \mathrm{Fact}_{m_c(u)}$。

*证明.*
**（$\Rightarrow$）** 设 $u = w[p..p+L)$，写 $p = kn_0 + c_0$，其中 $n_0 \ge 0$ 且 $0 \le c_0 \le k - 1$。分两种情形：

- *情形 1：$u = 0^L$。* 由引理 2.3(2) 有 $L \le 2k - 1$。若 $L \le k$，取 $c = 0$；若 $k < L \le 2k - 1$，取 $c = L - k \in [1, k-1]$。两种情形下均有 $0 \le c < \min(k, L)$ 且 $c + k \ge L$，故 $m_c(u) = 1$。条件 $(\mathrm{a})_c$ 自动成立，而 $\overline{\pi_c(u)} = 1 = w[k-1..k) \in \mathrm{Fact}_1$，故 $(\mathrm{b})_c$ 亦成立。
- *情形 2：$u$ 至少含一个 $1$。* 令 $c = k - 1 - c_0 \in \{0, \dots, k - 1\}$。因存在 $t_0 < L$ 使 $w(p + t_0) = u[t_0] = 1$，由引理 2.2(1) 得 $p + t_0 \equiv k - 1 \pmod k$，从而 $t_0 \equiv k - 1 - c_0 = c \pmod k$；因此 $c \le t_0 < L$，即 $c < \min(k, L)$。
  对任意 $t < L$ 且 $t \not\equiv c \pmod k$，有 $p + t \equiv c_0 + t \not\equiv c_0 + c = k - 1 \pmod k$，由引理 2.2(1) 得 $u[t] = w(p + t) = 0$，此即 $(\mathrm{a})_c$。
  对任意 $0 \le j < m_c(u)$，令 $t = c + jk < L$。因 $c_0 + c = k - 1$，有
  $$p + t = kn_0 + c_0 + c + jk = k(n_0 + j) + (k - 1).$$
  由引理 2.1 得 $u[c + jk] = w(p + t) = 1 - w(n_0 + j)$，故 $\overline{\pi_c(u)}[j] = w(n_0 + j)$。因此 $\overline{\pi_c(u)} = w[n_0..n_0 + m_c(u)) \in \mathrm{Fact}_{m_c(u)}$，此即 $(\mathrm{b})_c$。

**（$\Leftarrow$）** 设存在 $c \in [0, \min(k, L) - 1]$ 使 $(\mathrm{a})_c$ 与 $(\mathrm{b})_c$ 均成立。记 $m = m_c(u) \ge 1$，$\beta = \overline{\pi_c(u)} \in \mathrm{Fact}_m$，并取 $n \ge 0$ 使 $w[n..n+m) = \beta$。令
$$p = kn + (k - 1 - c) \ge 0.$$
对任意 $t < L$：
- 若 $t \not\equiv c \pmod k$，则 $p + t \equiv (k - 1 - c) + t \not\equiv k - 1 \pmod k$，由引理 2.2(1) 及 $(\mathrm{a})_c$ 得 $w(p + t) = 0 = u[t]$。
- 若 $t \equiv c \pmod k$，写 $t = c + jk$（$0 \le j < m$），则 $p + t = k(n + j) + (k - 1)$。由引理 2.1 得 $w(p + t) = 1 - w(n + j) = 1 - \beta[j] = u[t]$。

综上，$w[p..p+L) = u$，即 $u \in \mathrm{Fact}_L$。$\square$

**推论 3.2（含 $1$ 因子的见证列唯一性）.** 若 $v \in \mathrm{Fact}_L$ 且 $v$ 含至少一个 $1$，则 $v$ 中所有 $1$ 的下标均属于同一个模 $k$ 剩余类 $c \in \{0, \dots, k-1\}$，且该 $c$ 是唯一使 $(\mathrm{a})_c$ 成立的列索引。

*证明.* 由引理 3.1（$\Rightarrow$）的存在性得 $(\mathrm{a})_c$ 对某个 $c$ 成立，故所有 $1$ 的下标皆同余于 $c \pmod k$。若 $c' \in \{0, \dots, k-1\}$ 亦满足 $(\mathrm{a})_{c'}$，取任一满足 $v[t_0] = 1$ 的下标 $t_0$，则必有 $t_0 \equiv c \pmod k$ 且 $t_0 \equiv c' \pmod k$，故 $c = c'$。$\square$

## 4 最小缺失词的形状分类

本节固定 $L \ge 2$ 及 $u \in \mathcal{M}_L$，记 $P = \{0 \le i < L : u[i] = 1\}$ 为 $u$ 中字母 $1$ 的下标集合。根据 $P$ 的位置结构，我们把所有最小缺失词分成三类：全零（$P = \varnothing$）、仅两端含 $1$（$\varnothing \ne P \subseteq \{0, L-1\}$）、以及含内部 $1$（$P \not\subseteq \{0, L-1\}$）。

**引理 4.1（单列性）.** 若 $P \ne \varnothing$ 且 $P \not\subseteq \{0, L-1\}$，则存在 $c \in \{0, \dots, k-1\}$ 使得对一切 $i \in P$ 均有 $i \equiv c \pmod k$。

*证明.* 令 $P_1 = P \setminus \{0\}$、$P_2 = P \setminus \{L-1\}$。由 $P \not\subseteq \{0, L-1\}$ 可知 $P \setminus \{0, L-1\} \ne \varnothing$，特别地 $P_1 \ne \varnothing$ 且 $P_2 \ne \varnothing$。
词 $u[1..]$ 是因子，其 $1$ 的位置集合为 $\{s - 1 : s \in P_1\} \ne \varnothing$；由推论 3.2，这些位置模 $k$ 同余，故 $P_1$ 中所有元素模 $k$ 同余于某个剩余类 $c_+$。对称地，$u[..L-2]$ 是因子且其 $1$ 的位置集合为 $P_2 \ne \varnothing$，故 $P_2$ 中所有元素模 $k$ 同余于某个剩余类 $c_-$。
因为 $P_1 \cap P_2 = P \setminus \{0, L-1\} \ne \varnothing$，取 $s_0 \in P_1 \cap P_2$ 即得 $c_+ \equiv s_0 \equiv c_- \pmod k$，故 $c_+ = c_- =: c$。又 $P = P_1 \cup P_2$，因此 $P$ 中一切元素均同余于 $c \pmod k$。$\square$

**引理 4.2（单列族即提升族）.** 设 $u \in \mathcal{M}_L$ 且 $P \not\subseteq \{0, L-1\}$，并设 $c \in \{0, \dots, k-1\}$ 为引理 4.1 给出的剩余类。则 $c = 0$，$L \ge k + 1$，$k \mid (L - 1)$，记 $q = (L - 1)/k$ 及 $\beta = \overline{\pi_0(u)}$，有
$$\beta \in \mathcal{M}_{q+1}, \qquad \beta \ne 1^{q+1}, \qquad u = \sigma_k(\beta).$$

*证明.* 逐步验证如下：

- *步骤 1：$\overline{\pi_c(u)} \notin \mathrm{Fact}$。* 因 $P \ne \varnothing$，取 $s \in P$ 有 $c \le s < L$，故 $c < \min(k, L)$ 且 $(\mathrm{a})_c$ 成立。若 $\overline{\pi_c(u)} \in \mathrm{Fact}_{m_c(u)}$，则由引理 3.1（$\Leftarrow$）得 $u \in \mathrm{Fact}_L$，与 $u$ 缺失矛盾。
- *步骤 2：$c = 0$ 且 $L \ge k + 1$。* 反设 $c \ge 1$。则 $0 \notin P$，故 $u[1..]$ 中 $1$ 的下标集合为 $\{s - 1 : s \in P\} \ne \varnothing$，全部同余于 $c - 1 \in \{0, \dots, k - 2\}$。因 $u[1..] \in \mathrm{Fact}_{L-1}$，由推论 3.2 与引理 3.1（$\Rightarrow$），其唯一见证列为 $c - 1$，从而 $\overline{\pi_{c-1}(u[1..])} \in \mathrm{Fact}$。然而对一切 $j$ 有 $u[1..][c - 1 + jk] = u[c + jk]$，即 $\pi_{c-1}(u[1..]) = \pi_c(u)$，与步骤 1 矛盾。故 $c = 0$。
  由 $P \not\subseteq \{0, L-1\}$ 可取 $s \in P$ 满足 $1 \le s \le L - 2$。由 $s \equiv 0 \pmod k$ 得 $s \ge k$，从而 $L \ge s + 2 \ge k + 2 > k + 1$（特别地 $L \ge k + 1$）。
- *步骤 3：$u[..L-2]$ 与 $u[1..]$ 的见证列。* 因 $P \setminus \{L-1\} \ne \varnothing$，因子 $u[..L-2]$ 的 $1$ 全部在剩余类 $0$ 中，由推论 3.2 其唯一见证列为 $0$，从而 $\overline{\pi_0(u[..L-2])} \in \mathrm{Fact}$。同理，因 $P \setminus \{0\} \ne \varnothing$，因子 $u[1..]$ 的 $1$ 位于 $\{s - 1 : s \in P \setminus \{0\}\}$，全部同余于 $k - 1 \pmod k$，故其唯一见证列为 $k - 1$，从而 $\overline{\pi_{k-1}(u[1..])} \in \mathrm{Fact}$。
- *步骤 4：$k \mid (L - 1)$。* 写 $L - 1 = qk + r$，其中 $0 \le r < k$。若 $r \ne 0$，则 $qk < L - 1$，于是 $\pi_0(u)$ 与 $\pi_0(u[..L-2])$ 采样的是同一批下标 $0, k, \dots, qk$，故 $\overline{\pi_0(u)} = \overline{\pi_0(u[..L-2])} \in \mathrm{Fact}$，与步骤 1 矛盾。因此 $r = 0$，即 $L - 1 = qk$。
- *步骤 5：$\beta \in \mathcal{M}_{q+1}$、$\beta \ne 1^{q+1}$ 与 $u = \sigma_k(\beta)$。* 由 $L = 1 + qk$ 可知 $\pi_0(u)$ 采样下标 $0, k, \dots, qk$，故 $|\beta| = q + 1$。由步骤 1 得 $\beta \notin \mathrm{Fact}_{q+1}$。
  另一方面，$\pi_0(u[..L-2])$ 采样下标 $0, k, \dots, (q-1)k$，即 $\overline{\pi_0(u[..L-2])} = \beta[..q-1]$，由步骤 3 知 $\beta[..q-1] \in \mathrm{Fact}_q$。
  而 $\pi_{k-1}(u[1..])$ 的第 $j$ 项（$0 \le j \le q-1$）为 $u[1 + (k-1) + jk] = u[(j+1)k] = 1 - \beta[j+1]$，即 $\overline{\pi_{k-1}(u[1..])} = \beta[1..]$，由步骤 3 知 $\beta[1..] \in \mathrm{Fact}_q$。
  因此 $\beta \in \mathcal{M}_{q+1}$。因 $u$ 在非 $k$ 的倍数处全为 $0$ 且 $u[jk] = 1 - \beta[j]$，有 $u = \sigma_k(\beta)$；又 $P \ne \varnothing$ 表明存在 $j$ 使 $u[jk] = 1$，即 $\beta[j] = 0$，故 $\beta \ne 1^{q+1}$。$\square$

**引理 4.3（两端族）.** 设 $L \ge 2$。
1. 若 $u \in \mathcal{M}_L$ 满足 $\varnothing \ne P \subseteq \{0, L-1\}$，则 $P = \{0, L-1\}$，即 $u = 10^{L-2}1$。
2. $10^{L-2}1 \in \mathcal{M}_L$ 当且仅当 $2 \le L \le 2k$ 且 $L \ne k + 1$。

*证明.*
(1) 若 $P = \{0\}$，则 $u = 10^{L-1}$。因为 $u \in \mathcal{M}_L$，一方面 $u[1..] = 0^{L-1} \in \mathrm{Fact}_{L-1}$，由引理 2.3(2) 得 $L - 1 \le 2k - 1$；另一方面 $u = 10^{L-1} \notin \mathrm{Fact}_L$，由引理 2.3(3) 得 $L - 1 > 2k - 1$，矛盾。若 $P = \{L-1\}$，即 $u = 0^{L-1}1$，同理导出矛盾。因此 $P = \{0, L-1\}$。

(2) 令 $u = 10^{L-2}1$。由引理 2.3(3)：
- $u[1..] = 0^{L-2}1 \in \mathrm{Fact}_{L-1}$ 且 $u[..L-2] = 10^{L-2} \in \mathrm{Fact}_{L-1}$，当且仅当 $L - 2 \le 2k - 1$，即 $L \le 2k + 1$；
- $u = 10^{L-2}1 \notin \mathrm{Fact}_L$ 当且仅当 $(L - 2) + 1 \notin \{k, 2k\}$，即 $L \ne k + 1$ 且 $L \ne 2k + 1$。

两条件合取等价于 $2 \le L \le 2k$ 且 $L \ne k + 1$。$\square$

**引理 4.4（全零族）.** 对 $L \ge 2$，$0^L \in \mathcal{M}_L$ 当且仅当 $L = 2k$。

*证明.* $0^L \in \mathcal{M}_L$ 当且仅当 $0^L \notin \mathrm{Fact}_L$ 且 $0^{L-1} \in \mathrm{Fact}_{L-1}$。由引理 2.3(2)，这等价于 $L > 2k - 1$ 且 $L - 1 \le 2k - 1$，即 $L = 2k$。$\square$

## 5 结构定理与闭式计数的证明

本节综合前文引理证明定理 1.1、定理 1.2 及推论 1.3。

*定理 1.1 的证明.* 分三部分完成。

**必要性（每个 MAW 属于三族之一）.** 设 $u \in \mathcal{M}_L$（$L \ge 2$），记 $P = \{i : u[i] = 1\}$。
- 若 $P = \varnothing$，则 $u = 0^L$，由引理 4.4 得 $L = 2k$，属于族 (1)。
- 若 $\varnothing \ne P \subseteq \{0, L-1\}$，由引理 4.3 得 $u = 10^{L-2}1$ 且 $2 \le L \le 2k$、$L \ne k + 1$，属于族 (2)。
- 若 $P \not\subseteq \{0, L-1\}$，由引理 4.1 与引理 4.2 得 $k \mid (L - 1)$、$L \ge k + 1$ 且 $u = \sigma_k(\beta)$，其中 $\beta \in \mathcal{M}_{q+1}$、$\beta \ne 1^{q+1}$，$q = (L-1)/k$，属于族 (3)。

**充分性（三族成员均为 MAW）.**
- 族 (1)：由引理 4.4，$0^{2k} \in \mathcal{M}_{2k}$。
- 族 (2)：由引理 4.3(2)，当 $2 \le L \le 2k$ 且 $L \ne k + 1$ 时，$10^{L-2}1 \in \mathcal{M}_L$。
- 族 (3)：设 $L = 1 + kq$（$q \ge 1$），$\beta \in \mathcal{M}_{q+1}$ 且 $\beta \ne 1^{q+1}$，令 $u = \sigma_k(\beta)$。
  - *缺失性*：因 $\beta \ne 1^{q+1}$，存在 $j$ 使 $u[jk] = 1 - \beta[j] = 1$。若 $c \in \{0, \dots, k-1\}$ 满足 $(\mathrm{a})_c$，则必有 $c = 0$。但对 $c = 0$，有 $\overline{\pi_0(u)} = \beta \notin \mathrm{Fact}_{q+1}$，即 $(\mathrm{b})_0$ 不成立。由此对一切 $c < \min(k, L)$，条件 $(\mathrm{a})_c \wedge (\mathrm{b})_c$ 均不成立；由引理 3.1（$\Rightarrow$）的逆否命题得 $u \notin \mathrm{Fact}_L$。
  - *去尾因子*：对 $u[..L-2]$，取 $c = 0 < \min(k, L-1)$。其所有非零位均在 $0, k, \dots, (q-1)k$ 上，故 $(\mathrm{a})_0$ 成立；且 $\overline{\pi_0(u[..L-2])} = \beta[..q-1] \in \mathrm{Fact}_q$，故 $(\mathrm{b})_0$ 成立。由引理 3.1（$\Leftarrow$）得 $u[..L-2] \in \mathrm{Fact}_{L-1}$。
  - *去首因子*：对 $u[1..]$，因 $L - 1 = kq \ge k$，有 $c = k - 1 < \min(k, L-1)$。其非零位均在 $k-1, 2k-1, \dots, qk-1$ 上，故 $(\mathrm{a})_{k-1}$ 成立；且 $\overline{\pi_{k-1}(u[1..])} = \beta[1..] \in \mathrm{Fact}_q$，故 $(\mathrm{b})_{k-1}$ 成立。由引理 3.1（$\Leftarrow$）得 $u[1..] \in \mathrm{Fact}_{L-1}$。
  因此 $u \in \mathcal{M}_L$。

**不相交性.** 族 (1) 仅在 $L = 2k$ 出现；此时族 (2) 也出现（因 $k \ge 2$ 故 $2k \ne k + 1$），两词分别为 $0^{2k}$ 与 $10^{2k-2}1$，显然互异。族 (3) 要求 $L \equiv 1 \pmod k$ 且 $L \ge k + 1$：在 $L \le 2k$ 范围内，满足该条件的唯一长度是 $L = k + 1$，而 $L = k + 1$ 已被族 (2) 排除；且 $2k \equiv 0 \not\equiv 1 \pmod k$，故族 (3) 与族 (1)、(2) 在所有长度上均不相交。$\square$

为由定理 1.1 推出闭式计数，只需判定全 $1$ 词何时是 MAW。

**引理 5.1.** 对 $m \ge 2$，$1^m \in \mathcal{M}_m$ 当且仅当 $m = 2$。

*证明.* 由引理 2.2(2)，$11 \notin \mathrm{Fact}_2$，故对一切 $m \ge 2$ 均有 $1^m \notin \mathrm{Fact}_m$。另一方面，$1^{m-1} \in \mathrm{Fact}_{m-1}$ 当且仅当 $m - 1 = 1$（因 $1 \in \mathrm{Fact}_1$ 而 $11 \notin \mathrm{Fact}_2$）。因此 $1^m \in \mathcal{M}_m \iff m = 2$。$\square$

*定理 1.2 的证明.* 首先，对 $L = 2$，因 $k \ge 2$ 有 $2 < k + 1 < 2k$，仅族 (2) 适用，故 $\mathcal{M}_2 = \{11\}$，$|\mathcal{M}_2| = 1$。
其次，映射 $\sigma_k : \{0,1\}^{q+1} \to \{0,1\}^{1+kq}$ 是单射（其左逆为 $u \mapsto \overline{\pi_0(u)}$）。由定理 1.1(3) 与引理 5.1，对一切满足 $L \equiv 1 \pmod k$ 且 $L \ge k + 1$ 的长度（记 $q = (L - 1)/k \ge 1$），有
$$|\mathcal{M}_L| = |\mathcal{M}_{q+1}| - \mathbf{1}_{1^{q+1} \in \mathcal{M}_{q+1}} = |\mathcal{M}_{q+1}| - \mathbf{1}_{q = 1}.$$
下面对 $L \ge 3$ 用强归纳法证明 $|\mathcal{M}_L| = \phi_k(\mathrm{core}_k(L - 1))$。

**基例 $3 \le L \le 2k$：**
- 若 $L = k + 1$，则 $q = 1$，上式给出 $|\mathcal{M}_{k+1}| = |\mathcal{M}_2| - 1 = 0$。同时 $\mathrm{core}_k(k) = 1$，故 $\phi_k(1) = 0$，相符。
- 若 $L = 2k$，则 $\mathcal{M}_{2k} = \{0^{2k}, 10^{2k-2}1\}$，故 $|\mathcal{M}_{2k}| = 2$。因 $k \nmid (2k - 1)$，有 $\mathrm{core}_k(2k - 1) = 2k - 1$，故 $\phi_k(2k - 1) = 2$，相符。
- 若 $3 \le L \le 2k$ 且 $L \notin \{k+1, 2k\}$，则仅族 (2) 适用，故 $|\mathcal{M}_L| = 1$。此时 $L - 1 \in [2, 2k - 2] \setminus \{k\}$，故 $k \nmid (L - 1)$，从而 $\mathrm{core}_k(L - 1) = L - 1 \in [2, 2k - 2]$，$\phi_k(L - 1) = 1$，相符。

**归纳步 $L > 2k$：**
- 若 $L \equiv 1 \pmod k$，记 $q = (L - 1)/k$。因 $L - 1 \ge 2k$，有 $q \ge 2$，故 $3 \le q + 1 < L$ 且 $\mathbf{1}_{q = 1} = 0$。由归纳假设及 $\mathrm{core}_k(kq) = \mathrm{core}_k(q)$，得
  $$|\mathcal{M}_L| = |\mathcal{M}_{q+1}| = \phi_k\bigl(\mathrm{core}_k(q)\bigr) = \phi_k\bigl(\mathrm{core}_k(L - 1)\bigr).$$
- 若 $L \not\equiv 1 \pmod k$，则三族条件皆不满足，故 $|\mathcal{M}_L| = 0$。同时 $k \nmid (L - 1)$，故 $\mathrm{core}_k(L - 1) = L - 1 > 2k - 1$，从而 $\phi_k(\mathrm{core}_k(L - 1)) = 0$，相符。

归纳完成。$\square$

*推论 1.3 的证明.* 取 $k = 2$。对一切 $t \ge 1$，$\mathrm{core}_2(t)$ 为奇数，而满足 $2 \le j \le 2k - 1 = 3$ 的唯一奇数是 $j = 3$，且 $\phi_2(3) = 2$。由定理 1.2，对 $L \ge 3$ 有 $|\mathcal{M}_L| = 2$ 当且仅当 $\mathrm{core}_2(L - 1) = 3$（即 $L = 3 \cdot 2^e + 1$，$e \ge 0$），其余 $L \ge 3$ 均有 $|\mathcal{M}_L| = 0$；连同 $|\mathcal{M}_2| = 1$ 即得所求。$\square$

## 6 形式化验证与数值交叉检验

全部主定理与支撑引理均已在 Lean 4（`leanprover/lean4:v4.37.0-rc1`，Mathlib）中完成形式化，文件位于 `lean/Problems/P93.lean`（无 `sorry`，无 `native_decide`）：

- `P93.col_criterion_iff`：列投影判据（引理 3.1，双向）；
- `P93.maw_three_families`：三族结构定理（定理 1.1，双向）；
- `P93.mawset_lift_iff` 与 `P93.mawset_ncard_lift`：提升双射与基数递推；
- `P93.closed_form_general`：一般 $k \ge 2$ 的闭式计数定理（定理 1.2）。

公理审计文件 `lean/Audit.lean` 确认上述导出定理仅依赖 Lean 标准三公理 `[propext, Classical.choice, Quot.sound]`。

独立脚本 `verify.py`（纯 Python 3 标准库，无外部依赖）在有限范围内对所有模块（块律、$1$ 的位置与零游程、全枚举列投影判据、三族刻画、窗口饱和与大长度抽查）执行独立交叉检验，全部通过。
