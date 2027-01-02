# 补集无互补杂务（Complement-Free Chores）3 人 $\alpha$-EFX 不可近似性新下界

## 1. 我们在解决什么问题？

有 $n = 3$ 个人分 $m$ 件**杂务（chores）**（大家都不想干的活）。每个人对杂务子集 $S \subseteq M$ 有一个非负单调代价函数 $c_i(S)$（$c_i(\emptyset) = 0$，干得越多代价越高）。

一个完整分配 $X = (X_0, X_1, X_2)$ 称为 **$\alpha$-EFX**（$\alpha \ge 1$），如果对任意两个人 $i, j$ 以及 $i$ 手里的任意一件杂务 $e \in X_i$，都有：

$$c_i(X_i \setminus \{e\}) \le \alpha \cdot c_i(X_j)$$

直觉上就是：哪怕你从自己手头随便删掉一件活，剩下的工作量依然不超过别人工作量的 $\alpha$ 倍；如果超过 $\alpha$ 倍，你就嫉妒别人。

- **上界**：Afshinmehr 等（2024）证明，对 $3$ 个人、任意单调次可加（subadditive）杂务，$2$-EFX 总是存在的。
- **此前世界纪录**（Christoforidis，arXiv:2605.21448，2026）：
  - $3$ 人单调**次可加（subadditive）**杂务：不存在 $\alpha < 2^{1/3} \approx 1.25992$ 的 $\alpha$-EFX（$6$ 件杂务）。
  - $3$ 人单调**次模 / 加权覆盖（submodular / weighted-coverage）**杂务：不存在 $\alpha < 20/19 \approx 1.05263$ 的 $\alpha$-EFX（$6$ 件杂务，$6$ 个覆盖原子）。

## 2. 我们的三个新构造（精确二次无理数阈值）

所有三个反例都采用统一的 $S_3$ 循环对称骨架：将 $6$ 件轻杂务分为三对 $T_0 = \{A_1, A_2\}$、$T_1 = \{B_1, B_2\}$、$T_2 = \{C_1, C_2\}$（对主体 $i$ 记 $U_i = T_{(i+1)\bmod 3}, V_i = T_{(i+2)\bmod 3}$），再加入 $1$ 到 $3$ 件共享重杂务。

### 定理 1：单调次可加杂务（$m = 8$，仅 $3$ 个非零值，$\alpha < \sqrt{2} \approx 1.41421$）

杂务集 $M_8 = \{A_1, A_2, B_1, B_2, C_1, C_2, x, y\}$。定义 $c_i(\emptyset) = 0$，对非空 $S$：
- 若 $S = \{x\}$ 或 $S = \{y\}$，则 $c_i(S) = \sqrt{2}$；
- 若 $S$ 包含 $x$ 或 $y$ 且 $|S| \ge 2$，则 $c_i(S) = 2$；
- 若 $S$ 只含轻杂务，记 $n_T = |S \cap T_i|, n_U = |S \cap U_i|, n_V = |S \cap V_i|$：当 $(n_U = 2 \land n_V = 2)$ 或 $(n_T = 2 \land n_U \ge 1 \land n_V \ge 1)$ 时 $c_i(S) = 2$，否则 $c_i(S) = 1$。

**为什么是次可加的？** 任意两个非空集合的代价都至少为 $1$，而任意集合的代价至多为 $2$，因此 $c_i(S \cup T) \le 2 \le 1 + 1 \le c_i(S) + c_i(T)$ 显然成立。

**为什么不存在 $\alpha < \sqrt{2}$ 的 $\alpha$-EFX？** 所有非零值仅为 $\{1, \sqrt{2}, 2\}$，相邻两档的比值恰好都是 $\sqrt{2}$。遍历全部 $3^8 = 6561$ 种完整分配，每一种都必然存在 $(i, j, e \in X_i)$ 使 $c_i(X_i \setminus \{e\}) > 0$ 且 $c_i(X_i \setminus \{e\}) \ge \sqrt{2} \cdot c_i(X_j)$（允许 $X_j = \emptyset$）。`verify.py` 另外确认在阈值 $\alpha = \sqrt{2}$ 处恰好有 $468$ 种可行分配（例如 $X_0 = \{x,y\}, X_1 = \{B_2,C_1,C_2\}, X_2 = \{A_1,A_2,B_1\}$）。相比 $2^{1/3}$，间隙 $\alpha - 1$ 提升 **+59.4%**。

### 定理 2：$6$ 原子加权覆盖 / 次模杂务（$m = 9$，$\alpha < \frac{1+\sqrt{37}}{6} \approx 1.18046$）

杂务集 $M_9 = \{A_1, A_2, B_1, B_2, C_1, C_2, x_1, x_2, y\}$，取两个正权：

$$w_1 = \sqrt{37} - 5 \approx 1.08276 > 0, \qquad w_2 = 31 - 5\sqrt{37} \approx 0.58619 > 0 \quad (5w_1 + w_2 = 6)$$

对每个主体 $i \in \{0, 1, 2\}$，定义 $6$ 原子加权覆盖函数（天然归一化、单调、次模）：

$$c_i(S) = w_1\bigl(\chi_{\{y\}}(S) + \chi_{\{x_1\}}(S) + \chi_{\{x_2\}}(S) + \chi_{U_i \cup \{x_1, x_2\}}(S) + \chi_{V_i \cup \{x_1, x_2\}}(S)\bigr) + w_2 \chi_{T_i \cup \{y\}}(S)$$

将 $c_i(S)$ 按 $(k_1, k_2)$ 映射到形式整数秩 $r = 2k_1 + k_2 \in \{0,\dots,11\}$（其中 $r=10$ 不可达，实际可达秩为 $\{0,\dots,9,11\}$，在扩大秩集上验证充分条件合法）。在 $\alpha^* = \frac{1+\sqrt{37}}{6}$ 处，$r \le 6$ 时跃升 $1$ 档即达比值 $\ge \alpha^*$，$r \in \{7,8,9\}$ 时跃升 $2$ 档即达比值 $\ge \alpha^*$。全部 $3^9 = 19683$ 种分配均被反驳（`verify.py` 确认阈值处恰好有 $2028$ 种可行分配）。相比 $20/19$，间隙 $\alpha - 1$ 提升 **3.43 倍**。

### 定理 3：紧凑 $4$ 原子加权覆盖 / 次模构造（$m = 7$，$\alpha < \frac{2}{\sqrt{3}} \approx 1.15470$）

杂务集 $M_7 = \{A_1, A_2, B_1, B_2, C_1, C_2, x\}$，取正权 $w_1 = 2 - \sqrt{3} > 0, w_2 = \sqrt{3} - 1 > 0$：

$$c_i(S) = w_1\bigl(\chi_{U_i \cup \{x\}}(S) + \chi_{V_i \cup \{x\}}(S)\bigr) + w_2\bigl(\chi_{T_i \cup U_i}(S) + \chi_{T_i \cup V_i}(S)\bigr)$$

所有可达取值恰好排成 $7$ 档：

$$0 < 4 - 2\sqrt{3} < 1 < 3 - \sqrt{3} < 2\sqrt{3} - 2 < \sqrt{3} < 2$$

任意相邻两档非零值的比值均 $\ge \frac{2}{\sqrt{3}}$。全部 $3^7 = 2187$ 种分配均被反驳（`verify.py` 确认阈值处恰好有 $276$ 种可行分配）。在受限于 $7$ 件杂务、每人仅 $4$ 个覆盖原子的紧凑结构下，其间隙 $\alpha - 1$ 已达到前人 $6$ 原子下界（$20/19$）的 **2.94 倍**。

### 定理 4：严格单调微扰与 $\mathrm{EFX}_0 = \mathrm{EFX}_+$

对任意 $\varepsilon > 0$，令 $c_i^\varepsilon(S) = c_i(S) + \varepsilon |S|$，因为 $|S|$ 是模函数（既次模又次可加且严格单调），所以保留归一化、次模性与次可加性，同时将单调性升级为严格单调性（注意加 $\varepsilon|S|$ 会引入单元素覆盖原子，故不再保持原有的 $4$ 或 $6$ 原子数上限）。由于有限分配只有 $3^m$ 种，对任意**固定** $\alpha < \alpha^*$，存在 $\varepsilon_0(\alpha) > 0$ 使对所有 $0 < \varepsilon < \varepsilon_0(\alpha)$，全部反驳严格不等式依然保持成立，因此不存在 $\alpha$-$\mathrm{EFX}$ 与 $\alpha$-$\mathrm{EFX}_+$ 分配（注意不存在单一固定 $\varepsilon > 0$ 同时保持整个半开区间 $[1, \alpha^*)$）。

## 3. 机器验证与独立核验

- **Lean 4 端到端形式化**：`lean/ChoresEfxInapprox.lean`（Lean `v4.37.0-rc1` + Mathlib）完整证明了上述全部四条主定理（含严格单调微扰的结构保持与有限分配 $\varepsilon_0$ 传递），**零 `sorry`、零 `native_decide`**（所有穷举检查全部经由纯自然数秩约化由 Lean 4 内核 `decide` 完成）。运行 `lean/Audit.lean` 确认全部 6 个审计定理仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`。
- **独立精确代数脚本**：`verify.py` 仅使用 Python 标准库 `fractions`，在精确二次域 $\mathbb{Q}(\sqrt{2}), \mathbb{Q}(\sqrt{37}), \mathbb{Q}(\sqrt{3})$ 中零浮点复验全部单调性、次可加性、次模性及全部 $3^7, 3^8, 3^9$ 种分配（运行时间约 $1.6$ 秒）。
