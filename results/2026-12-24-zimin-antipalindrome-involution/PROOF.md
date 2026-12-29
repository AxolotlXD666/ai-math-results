# Zimin 词在任意字母对合下的反回文因子谱

本文给出 Zimin 词 $Z_k$ 在任意字母对合 $\tau$ 下的严格 $\tau$-反回文因子集合的完整刻画，各节结构与英文论文 `paper.tex` 一一对应。

## 1 设定与主结果

对整数 $k \ge 1$，设字母表为 $A_k = \{c_1, c_2, \dots, c_k\}$，并按习惯记 $a = c_1$，在 $k \ge 2$ 时记 $b = c_2$。第 $k$ 个 Zimin 词 $Z_k \in A_k^+$ 递归定义为
$$
  Z_1 = c_1, \qquad Z_k = Z_{k-1} c_k Z_{k-1} \quad (k \ge 2).
$$
显然 $|Z_k| = 2^k - 1$。我们采用 $1$-起始下标，记 $Z_k$ 第 $j$ 个位置的字母为 $(Z_k)_j$（$1 \le j \le 2^k - 1$）。对任意正整数 $n$，记 $\nu_2(n)$ 为 $n$ 的 $2$-进赋值，即满足 $2^e \mid n$ 的最大非负整数 $e$。

设 $\tau : A_k \to A_k$ 为字母表上的对合，即满足 $\tau(\tau(x)) = x$ 对一切 $x \in A_k$ 成立。记被 $\tau$ 移动的字母集合为
$$
  M_\tau = \{x \in A_k : \tau(x) \ne x\}.
$$
**定义 1.1（严格 $\tau$-反回文）.** 称非空有限词 $u = u_1 u_2 \cdots u_\ell \in A_k^+$ 为严格 $\tau$-反回文（下文简称 $\tau$-反回文），若同时满足：
1. 对一切 $1 \le t \le \ell$，有 $\tau(u_t) \ne u_t$（即 $u \in M_\tau^+$，不包含 $\tau$ 的不动点字母）；
2. 对一切 $1 \le t \le \ell$，有 $u_t = \tau(u_{\ell + 1 - t})$。

记 $\operatorname{AP}_\tau(Z_k)$ 为 $Z_k$ 中所有作为连续因子出现的 $\tau$-反回文组成的集合。等价地，$\tau$ 在 $M_\tau$ 上限制为一个无不动点对合，而 $\operatorname{AP}_\tau(Z_k)$ 恰好是 $Z_k$ 中落入 $M_\tau^+$ 且在 $\tau|_{M_\tau}$ 的反同态扩张下保持不变的非空因子集合。

**定理 1.2（任意对合的反回文因子谱分类）.** 对任意整数 $k \ge 2$ 以及 $A_k$ 上的任意对合 $\tau$，有
$$
  \operatorname{AP}_\tau(Z_k) =
  \begin{cases}
    \{a\,\tau(a),\ \tau(a)\,a\}, & \tau(a) \ne a,\\
    \varnothing, & \tau(a) = a.
  \end{cases}
$$

**推论 1.3（$a, b$ 对换情形）.** 对任意整数 $k \ge 2$，取 $\tau : A_k \to A_k$ 为交换 $a = c_1$ 与 $b = c_2$ 且固定其余全部字母 $c_3, \dots, c_k$ 的对合。则
$$
  \operatorname{AP}_\tau(Z_k) = \{ab, ba\}, \qquad |\operatorname{AP}_\tau(Z_k)| = 2.
$$

**注记 1.4.** 当 $k = 1$ 时，$A_1 = \{a\}$ 上唯一的对合是恒等映射 $\tau(a) = a$，此时 $M_\tau = \varnothing$，故 $\operatorname{AP}_\tau(Z_1) = \varnothing$，同样符合定理 1.2 的不动点分支。

## 2 Zimin 词的 2-进赋值刻画与局部障碍

本节建立 $Z_k$ 的字母位置与 $2$-进赋值之间的经典对应（ruler 恒等式），并由此导出相邻位置奇偶交替以及偶位置相距 $2$ 必取不同字母这两条局部障碍。

**引理 2.1（Ruler 恒等式）.** 对任意整数 $k \ge 1$ 与任意 $1 \le j \le 2^k - 1$，有
$$
  (Z_k)_j = c_{1 + \nu_2(j)}.
$$

**证明.** 对 $k$ 施归纳。当 $k = 1$ 时，仅有 $j = 1$，而 $1 + \nu_2(1) = 1$，故 $(Z_1)_1 = c_1$ 成立。

设结论对 $k - 1$ 成立（$k \ge 2$）。由定义 $Z_k = Z_{k-1} c_k Z_{k-1}$，其中左段长度 $|Z_{k-1}| = 2^{k-1} - 1$。对 $1 \le j \le 2^k - 1$ 分三种情形讨论：
- 若 $1 \le j \le 2^{k-1} - 1$，则 $(Z_k)_j = (Z_{k-1})_j = c_{1 + \nu_2(j)}$（由归纳假设）。
- 若 $j = 2^{k-1}$，则 $(Z_k)_j = c_k$；另一方面 $\nu_2(2^{k-1}) = k - 1$，故 $c_{1 + \nu_2(j)} = c_k$。
- 若 $2^{k-1} < j \le 2^k - 1$，记 $r = j - 2^{k-1}$，则 $1 \le r \le 2^{k-1} - 1$。因为 $r < 2^{k-1}$，所以 $2^{k-1} \nmid r$，从而 $\nu_2(r) < k - 1 = \nu_2(2^{k-1})$。由此立得 $\nu_2(2^{k-1} + r) = \nu_2(r)$。结合归纳假设，有
$$
  (Z_k)_j = (Z_{k-1})_r = c_{1 + \nu_2(r)} = c_{1 + \nu_2(j)}.
$$
归纳完成。$\square$

由引理 2.1 立即得到 $a = c_1$ 出现的精确位置，进而确定所有长度 $2$ 因子的形式。

**引理 2.2（奇偶交替与长度 2 因子）.** 对任意 $k \ge 1$ 及 $1 \le j \le 2^k - 1$，有 $(Z_k)_j = a$ 当且仅当 $j$ 为奇数。特别地，当 $k \ge 2$ 时，任意相邻两位置 $j, j+1$ 恰有一奇一偶，故 $Z_k$ 的每个长度 $2$ 因子必形如 $a c_r$ 或 $c_r a$（$2 \le r \le k$）。

**证明.** 由引理 2.1，$(Z_k)_j = c_1 = a$ 等价于 $\nu_2(j) = 0$，即 $2 \nmid j$（$j$ 为奇数）。因此任意相邻整数 $j$ 与 $j + 1$ 中恰有一个奇数位置（字母为 $a$）和一个偶数位置（字母为某个 $c_r$，$r \ge 2$）。$\square$

接下来证明 $Z_k$ 在相距 $2$ 的偶数位置上不可能出现相同字母。这是排除所有长度 $\ge 4$ 的 $\tau$-反回文因子的核心算术障碍。

**引理 2.3（偶位置距离 2 互异）.** 设 $k \ge 2$，且 $j$ 为满足 $2 \le j \le 2^k - 3$ 的偶数。则 $(Z_k)_j \ne (Z_k)_{j+2}$。特别地，对任意 $b = c_r$（$2 \le r \le k$），$Z_k$ 中均不含因子 $abab$ 或 $baba$。

**证明.** 写 $j = 2m$（$m \ge 1$），则 $j + 2 = 2(m + 1)$。于是
$$
  \nu_2(j) = 1 + \nu_2(m), \qquad \nu_2(j + 2) = 1 + \nu_2(m + 1).
$$
相邻正整数 $m$ 与 $m + 1$ 恰有一奇一偶，故 $\nu_2(m)$ 与 $\nu_2(m + 1)$ 中恰有一个为 $0$、另一个至少为 $1$，从而 $\nu_2(m) \ne \nu_2(m + 1)$，即 $\nu_2(j) \ne \nu_2(j + 2)$。由引理 2.1 得 $(Z_k)_j \ne (Z_k)_{j+2}$。

若 $abab$ 或 $baba$ 作为因子出现在 $Z_k$ 中，由引理 2.2，$b$ 只能落在偶数位置上；但在这两个词中两个 $b$ 的位置相距 $2$，与 $(Z_k)_j \ne (Z_k)_{j+2}$ 矛盾。$\square$

## 3 长度上界与反回文因子谱分类

本节首先利用引理 2.2 和引理 2.3 证明任意 $\tau$-反回文因子的长度必等于 $2$，随后完成定理 1.2 与推论 1.3 的证明。

**引理 3.1（长度上界）.** 设 $k \ge 2$，$\tau$ 为 $A_k$ 上的对合，$u \in \operatorname{AP}_\tau(Z_k)$。则 $|u| = 2$。

**证明.** 记 $\ell = |u| \ge 1$，并设 $u$ 在 $Z_k$ 中从位置 $i$ 开始出现，即对所有 $1 \le t \le \ell$ 有 $u_t = (Z_k)_{i + t - 1}$（其中 $1 \le i$ 且 $i + \ell - 1 \le 2^k - 1$）。

首先，$\ell$ 必为偶数：若 $\ell$ 为奇数，取中心下标 $m = (\ell + 1)/2$，则反回文条件给出 $u_m = \tau(u_{\ell + 1 - m}) = \tau(u_m)$，与 $u_m \in M_\tau$ 矛盾。

其次，反证 $\ell \ge 4$ 不可能。假设 $\ell$ 为偶数且 $\ell \ge 4$。对任意 $1 \le t \le \ell$，其对应的绝对位置 $p = i + t - 1$ 与镜像位置 $q = i + (\ell + 1 - t) - 1 = i + \ell - t$ 满足
$$
  p + q = 2i + \ell - 1,
$$
该和为奇数，因此 $p$ 与 $q$ 奇偶性相反。特别地，只要 $p$ 为偶数，$q$ 必为奇数，于是由引理 2.2 得 $(Z_k)_q = a$，再由反回文条件得
$$
  (Z_k)_p = u_t = \tau(u_{\ell + 1 - t}) = \tau((Z_k)_q) = \tau(a).
$$
现在按起点 $i$ 的奇偶性分两种情形：
- 若 $i$ 为偶数，因 $\ell \ge 4$，位置 $i$ 与 $i + 2$ 均为 $u$ 覆盖范围内的偶数位置，故 $(Z_k)_i = \tau(a) = (Z_k)_{i+2}$，与引理 2.3 矛盾。
- 若 $i$ 为奇数，因 $\ell \ge 4$，位置 $i + 1$ 与 $i + 3$ 均为 $u$ 覆盖范围内的偶数位置，故 $(Z_k)_{i+1} = \tau(a) = (Z_k)_{i+3}$，同样与引理 2.3 矛盾。

综上，$\ell$ 为不大于 $2$ 的正偶数，故 $\ell = 2$。$\square$

现在可以完成主定理与推论的证明。

**定理 1.2 的证明.** 设 $u \in \operatorname{AP}_\tau(Z_k)$。由引理 3.1 得 $|u| = 2$，由引理 2.2 得 $u$ 的两个字母中恰有一个是 $a$，另一个是某个 $c_r$（$2 \le r \le k$）。再由反回文条件，这两个字母互为 $\tau$-像，因而另一个字母只能是 $\tau(a)$，且 $a$ 必须被 $\tau$ 移动。

分两种情形讨论：
- 情形 1：$\tau(a) = a$。此时 $a \notin M_\tau$，任何含 $a$ 的词都不是严格 $\tau$-反回文，而每个长度 $2$ 因子都含 $a$，故 $\operatorname{AP}_\tau(Z_k) = \varnothing$。
- 情形 2：$\tau(a) \ne a$。记 $b = \tau(a) = c_r$，其中 $2 \le r \le k$。前述必要性已表明 $\operatorname{AP}_\tau(Z_k) \subseteq \{ab, ba\}$。为证反向包含，取位置
$$
  j = 2^{r-1}.
$$
由 $2 \le r \le k$ 得 $2 \le j \le 2^{k-1} \le 2^k - 2$，故 $j - 1 \ge 1$ 且 $j + 1 \le 2^k - 1$ 均为 $Z_k$ 的合法位置。由引理 2.1，$(Z_k)_j = c_{1 + \nu_2(2^{r-1})} = c_r = b$。又因 $j$ 为偶数，$j - 1$ 与 $j + 1$ 均为奇数，由引理 2.2 得 $(Z_k)_{j-1} = (Z_k)_{j+1} = a$。因此 $Z_k$ 在位置 $(j-1, j)$ 处含因子 $ab$，在位置 $(j, j+1)$ 处含因子 $ba$。由于 $\tau(a) = b \ne a$ 且 $\tau(b) = \tau(\tau(a)) = a \ne b$，字母 $a, b$ 均属于 $M_\tau$，且 $ab$ 与 $ba$ 均满足严格 $\tau$-反回文定义。故 $\{ab, ba\} \subseteq \operatorname{AP}_\tau(Z_k)$，从而 $\operatorname{AP}_\tau(Z_k) = \{ab, ba\}$。$\square$

**推论 1.3 的证明.** 该对合满足 $\tau(a) = b \ne a$，直接应用定理 1.2 即得 $\operatorname{AP}_\tau(Z_k) = \{ab, ba\}$，且因 $a \ne b$，两词互异，故 $|\operatorname{AP}_\tau(Z_k)| = 2$。$\square$

## 4 形式化与计算验证

上述全部证明已在 Lean 4（`leanprover/lean4:v4.37.0-rc1`，依赖 Mathlib）中完成机器形式化，位于 `lean/Problems/P95.lean`，并由 `lean/Audit.lean` 执行公理审计：
- 零 `sorry`、零 `admit`、零 `native_decide`，仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`。
- `zimin_getElem?` 形式化引理 2.1（ruler 恒等式），`entry_adj_alt` 形式化引理 2.2，`entry_dist2_ne` 形式化引理 2.3，`APAt_len_le_two` 与 `APAt_classify` 形式化引理 3.1。
- `main_classification` 与集合形式 `main_set` 完整形式化定理 1.2（对一切 $k \ge 2$ 及 $\{1, \dots, k\}$ 上的任意对合 $\tau$ 成立）。
- `corollary_ab` 与 `corollary_ab_exists` 在 $k = 2$ 处实例化对换 $1 \leftrightarrow 2$（一般 $k \ge 2$ 情形亦为 `main_set` 的直接特例）。

根目录下的零依赖脚本 `verify.py` 独立验证了 $k = 1$ 到 $10$ 的 ruler 恒等式、奇偶交替、偶位置距离 $2$ 互异、显式见证位置 $j = 2^{r-1}$ 与对换推论，并对 $k = 2$ 到 $7$ 穷举了全部 $350$ 个字母对合，零违例通过。
