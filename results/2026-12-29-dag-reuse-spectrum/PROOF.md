# 一般扇出有向无环布尔电路复杂度与线分裂重用谱：完整证明手稿

## 0. 文档范围与验证状态说明

本文给出从树状公式（$R = 0$，$\mathrm{NC}^1$）到无限制扇出有向无环布尔电路（$R = \infty$，$\mathrm{P/poly}$）的**线分裂重用预算谱（Wire-Split Reuse Spectrum）**五大核心定理的完整、零枚举、自包含数学证明。为保证学术诚信与证据边界清晰，明确区分三类结果：

1. **Lean 4 机械化形式验证（零外部依赖、零 `sorry`、仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`）**：
   - `DagReuseSpectrum/CircuitDefs.lean`：四基 $\{B_m, DM_0, U_2, B_2\}$ 统一有向无环电路模型、死门消除存在性 `Circuit.exists_deadFree`、以及**定理 2(a)** 欧拉线分裂恒等式 `Circuit.euler_wire_split`。
   - `DagReuseSpectrum/CircuitSimplify.lean`：有向无环图部分赋值与化简势函数单调性、1/2/3 门消除降阶引理 `Circuit.restrict_drop_1/2/3`、以及**定理 2(b)** 通用 $R$-重用投影提升定理 `universal_reuse_lifting_circuit` 与 `universal_reuse_lifting`。
   - 以上共 7 条顶层定理已在 `Audit.lean` 中通过公理审计。
2. **纯组合零枚举数学证明（本手稿完整给出，尚未迁入 Lean 4）**：
   - **定理 1**：只读 $\{\mathrm{MAJ}_3, \mathrm{XOR}_2, \mathrm{AND}_2, \mathrm{OR}_2\}$-树在 $U_2$ 基下的精确无限制电路规模 $C_{U_2}(T) = 4m + 3x_\oplus + a$ 及其无穷族推论。
   - **定理 3**：$G_{m_1, m_2} = h_{m_1}(X) \oplus h_{m_2}(Y)$ 在 $DM_0$ 与 $U_2$ 上的全谱精确值及渐近 $2$ 倍分离。
   - **定理 4**：$\mathrm{MAJ}_3 \diamond \mathrm{XOR}_2$ 的 $R = 1$ 樱桃三角形刚性定理，以及 $H_{6m} = (\mathrm{MAJ}_3 \diamond \mathrm{XOR}_2) \diamond h_m$ 在 $U_2$ 与 $DM_0$ 下的全谱精确值。
   - **定理 5（命题 5.1 与 Schnorr 夹逼）**：本质依赖全部 $k$ 个变量的布尔函数 $f$ 在 $B_2$ 基下的右复合精确可加性，以及 $\mathrm{MAJ}_3^{\diamond h}$ 的 $1$ 门夹逼界。
3. **有限规模精确计算验证（非全称定理）**：
   - 独立零依赖脚本 `verify.py` 对小规模构造真值表、$2$ 倍分离、双相谱与提升下界表进行可执行核验；
   - 离线 C++20 精确综合器对 $n \le 6$ 具体函数（如 $C_{B_2}(K_5) = 8$、$C_{B_2}(S_4) = 6$、$C_{B_2}(a \oplus K_5) = 7$、$C_{B_2}(z_1 \oplus K_5) = 8$、$C_{B_2}(\mathrm{XOR}_2 \diamond \mathrm{MAJ}_3) \in \{8, 9\}$ 及 $Q_{2,3}^4$ 的穷举分类）给出有限范围真值证书。

---

## 1. 预备定义与统一口径（与 `CircuitDefs.lean` 一致）

设 $V$ 为有限布尔变量集（$|V| = n$）。单输出扇入为 $2$ 的有向无环电路（DAG circuit）$C$ 建立在四种标准二元基 $\mathcal{B} \in \{B_m, DM_0, U_2, B_2\}$ 之一上，由拓扑排序的 $s = s(C) \ge 0$ 个内部二元门 $g_0, \dots, g_{s-1}$ 以及一条输出线 $\mathrm{out}(C)$ 组成：

- 每个门 $g_i$ 接收两条输入信号 $l_i, r_i$，每条信号或是主输入文字 $(v, \sigma) \in V \times \{\mathrm{true}, \mathrm{false}\}$（$\mathrm{true}$ 表示 $x_v$，$\mathrm{false}$ 表示 $\neg x_v$），或是索引严格小于 $i$ 的内部门输出 $g_k$（$k < i$）。
- 输出线 $\mathrm{out}(C)$ 或是主输入文字 $(v, \sigma)$（特别地，当 $s = 0$ 时必为此情形），或是某个内部门带极性输出 $(g_k, \sigma)$（$k < s$）。
- 四种基的允许门与极性约束满足包含链 $B_m \subseteq DM_0 \subseteq U_2 \subseteq B_2$：
  - $B_m$：仅允许正主输入文字、正输出极性，内部门为 $\{\wedge, \vee\}$。
  - $DM_0$：允许正负主输入文字，内部门为 $\{\wedge, \vee\}$，内部门输出线为正极性（否定仅出现在主输入端）。
  - $U_2$：允许正负主输入文字、任意输出极性，内部门为全部 8 种 AND/OR 型二元门 $(u \oplus a) \wedge (v \oplus b)$ 与 $(u \oplus a) \vee (v \oplus b)$（等价于带免费线取反的 $\{\wedge, \vee\}$）。
  - $B_2$：在 $U_2$ 基础上加入 $\mathrm{XOR}$ / $\mathrm{XNOR}$ 门（等价于全部 16 种二元门）。

为在 $s = 0$ 与 $s \ge 1$ 上保持完全统一的计数口径（与 `CircuitDefs.lean` 中的 `Circuit.W_in`、`Circuit.outDeg`、`Circuit.reuse` 严格一致），对任意电路 $C$ 定义：

- **单变量主输入线数 $c_C(v)$**：所有内部门输入引脚中携带变量 $v$（不区分正负极性）的数量，加上输出线 $\mathrm{out}(C)$ 若为主输入文字 $(v, \sigma)$ 时贡献的 $1$。
- **总主输入线数 $W_{\mathrm{in}}(C)$**：
  $$W_{\mathrm{in}}(C) := \sum_{v \in V} c_C(v) = \sum_{i=0}^{s-1} \bigl(\mathbf{1}[l_i \text{ 为主输入}] + \mathbf{1}[r_i \text{ 为主输入}]\bigr) + \mathbf{1}[\mathrm{out}(C) \text{ 为主输入}].$$
  当 $s = 0$ 时，$W_{\mathrm{in}}(C) = 1$；当 $s \ge 1$ 且 $\mathrm{out}(C)$ 指向内部门时，$W_{\mathrm{in}}(C)$ 即为所有门引脚中连接主输入文字的总数。
- **内部门出度 $\mathrm{out}_C(g_k)$**：所有内部门输入引脚中指向 $g_k$ 的数量，加上输出线 $\mathrm{out}(C)$ 若指向 $g_k$ 时贡献的 $1$。
- **无死门（dead-free）**：若对每个 $0 \le k < s$ 均有 $\mathrm{out}_C(g_k) \ge 1$，则称 $C$ 无死门。当 $s = 0$ 时空真成立。
- **内部线分裂重用预算 $R(C)$**：
  $$R(C) := \sum_{k=0}^{s-1} \max(\mathrm{out}_C(g_k) - 1, 0).$$
- **重用受限电路复杂度**：对任意布尔函数 $f : \{0,1\}^n \to \{0,1\}$ 与整数预算 $R \ge 0$，定义
  $$C_{\mathcal{B}, R}(f) := \min \{ s(C) : C \text{ 在基 } \mathcal{B} \text{ 上计算 } f \text{ 且 } R(C) \le R \}, \qquad C_{\mathcal{B}}(f) := C_{\mathcal{B}, \infty}(f).$$

删除任何死门（$\mathrm{out}_C(g_k) = 0$）严格减小 $s(C)$ 且不增加 $R(C)$（已在 `Circuit.exists_deadFree` 中形式化）。因此，计算 $f$ 的极小规模电路必无死门。在 $R = 0$ 时，每个内部门出度恰为 $1$，电路退化为有根二叉树；对任意非常数函数 $f$，由 De Morgan 推泡规则有 $C_{DM_0, 0}(f) = C_{U_2, 0}(f) = L(f) - 1$，其中 $L(f)$ 为 $f$ 的 De Morgan 公式叶数。

对 $f : \{0,1\}^n \to \{0,1\}$ 与 $g : \{0,1\}^m \to \{0,1\}$，记不相交块复合为 $(f \diamond g)(X_1, \dots, X_n) := f(g(X_1), \dots, g(X_n))$。若存在对 $V \setminus \{v\}$ 的赋值使 $f$ 对 $v$ 严格递增与严格递减，则称变量 $v$ 在 $f$ 中是**双单调（binetic）**的；若至少存在一种赋值使 $f$ 随 $v$ 翻转，则称 $f$ **本质依赖** $v$。

---

## 2. 定理 1（只读树的 $U_2$ 精确无限制电路规模主定理）

**定理 1.** 设 $\mathcal{T}$ 为由如下规则归纳生成的只读树类：
1. 叶节点 $\ell = (v, \sigma) \in V \times \{0,1\}$（表示文字 $v$ 或 $\neg v$）；
2. 变量集两两不相交的内部节点 $\mathrm{AND}_2(L, R)$、$\mathrm{OR}_2(L, R)$、$\mathrm{XOR}_2(L, R)$；
3. 变量集两两不相交的内部节点 $\mathrm{MAJ}_3(A, B, C)$。

记 $m(T)$、$x_\oplus(T)$、$a(T)$ 分别为 $T$ 中 $\mathrm{MAJ}_3$、$\mathrm{XOR}_2$ 与 $\{\mathrm{AND}_2, \mathrm{OR}_2\}$ 节点的个数（总变量数 $n(T) = 2m(T) + x_\oplus(T) + a(T) + 1$）。则对任意 $T \in \mathcal{T}$，其无限制 $U_2$-电路规模精确为
$$C_{U_2}(T) = 4\,m(T) + 3\,x_\oplus(T) + a(T).$$

### 证明

**上界.** 对 $T$ 的结构作归纳：单叶需 $0$ 门；$\mathrm{AND}_2$ 或 $\mathrm{OR}_2$ 需 $1$ 个 $U_2$ 门；$\mathrm{XOR}_2(L, R) = \neg(\neg(L \wedge R) \wedge \neg(\neg L \wedge \neg R))$ 需 $3$ 个 $U_2$ 门；$\mathrm{MAJ}_3(A, B, C) = (A \wedge B) \vee (C \wedge (A \vee B))$ 需 $4$ 个 $U_2$ 门。故 $C_{U_2}(T) \le 4m(T) + 3x_\oplus(T) + a(T)$。

**$\mathcal{T}$ 的封闭性与路径传播.**
1. *取反封闭性*：利用 $\neg(L \wedge R) = \neg L \vee \neg R$、$\neg(L \vee R) = \neg L \wedge \neg R$、$\neg \mathrm{MAJ}_3(A,B,C) = \mathrm{MAJ}_3(\neg A, \neg B, \neg C)$ 与 $\neg(L \oplus R) = (\neg L) \oplus R$ 自顶向下推否定，可将任意 $T \in \mathcal{T}$ 映射为 $\neg T \in \mathcal{T}$，且三元组 $(m, x_\oplus, a)$ 保持不变。
2. *非常数性与路径传播*：归纳可知每棵 $T \in \mathcal{T}$ 均非常数（可取 $0$ 亦可取 $1$）。由此，对 $T$ 的任意内部节点 $u$，沿根到 $u$ 的路径令 $\mathrm{AND}_2$ 的兄弟子树取 $1$、$\mathrm{OR}_2$ 的兄弟子树取 $0$、$\mathrm{XOR}_2$ 的兄弟子树取 $0$、$\mathrm{MAJ}_3$ 的两棵兄弟子树分别取 $0$ 与 $1$，即可得到对 $V \setminus \mathrm{vars}(u)$ 的部分赋值，使 $[T]$ 限制为 $[u]$ 或 $\neg [u]$。

**引理 1.1（$U_2$ 无重入引理）.** 在任意极小规模 $U_2$-电路 $C$ 中，不存在出度 $\mathrm{out}_C(g_1) = 1$ 的门 $g_1$ 馈入另一个门 $g_2$，而 $g_2$ 的另一输入恰好是 $g_1$ 的某个输入信号 $x$。

*证明.* 设 $g_1 = (x \oplus a_1) \wedge (w \oplus b_1)$ 且 $g_2 = (x \oplus a_2) \wedge (g_1 \oplus b_2)$（$U_2$ 门经免费取反均可化为带输入极性的合取门）。穷举 $(a_1 \oplus a_2, b_2)$ 的四种情形：
- $a_2 = a_1, b_2 = 0 \implies g_2 = (x \oplus a_1) \wedge (w \oplus b_1)$（关于 $x, w$ 的单个 $U_2$ 门）；
- $a_2 = a_1, b_2 = 1 \implies g_2 = (x \oplus a_1) \wedge (w \oplus \bar{b}_1)$（关于 $x, w$ 的单个 $U_2$ 门）；
- $a_2 = \bar{a}_1, b_2 = 0 \implies g_2 \equiv 0$（常数）；
- $a_2 = \bar{a}_1, b_2 = 1 \implies g_2 = x \oplus \bar{a}_1$（仅依赖 $x$ 的一元信号）。

在每种情形下，直接用至多 $1$ 个门替换 $g_2$ 并删去 $g_1$（因 $\mathrm{out}_C(g_1) = 1$，无其他消费者），电路规模严格减小至少 $1$，与 $C$ 的极小性矛盾。$\square$

**引理 1.2（$U_2$ 三门消除引理）.** 设 $C$ 是计算 $f$ 的极小规模 $U_2$-电路。若变量 $x$ 满足 $c_C(x) \ge 2$，且 $f|_{x=0}$ 与 $f|_{x=1}$ 均非常数，则存在 $\varepsilon \in \{0, 1\}$ 使 $C_{U_2}(f|_{x=\varepsilon}) \le s(C) - 3$。

*证明.* 由极小性，无门同时以 $x$ 为左右两输入，故 $x$ 至少馈入 $c_C(x)$ 个互异内部门。分两种情形：
- 若 $c_C(x) \ge 3$，则 $x$ 至少馈入 $3$ 个互异门 $g_1, g_2, g_3$；取任意 $\varepsilon \in \{0, 1\}$，在 $x := \varepsilon$ 下 $g_1, g_2, g_3$ 均收到常数输入而被消除，故 $C_{U_2}(f|_{x=\varepsilon}) \le s(C) - 3$。
- 若 $c_C(x) = 2$，设 $x$ 馈入两个互异门 $g_1, g_2$，且 $g_1$ 拓扑序在 $g_2$ 之前。取 $\varepsilon \in \{0, 1\}$ 为 $x$ 对 $g_1$ 的阻塞值（使 $g_1|_{x=\varepsilon}$ 为常数）。因 $f|_{x=\varepsilon}$ 非常数，$g_1$ 不可能是电路输出门，故 $g_1$ 至少馈入一个内部门（所有出边均指向内部门，无外部输出边，且由极小性不会对同一门馈入两次）。
  - 若 $\mathrm{out}_C(g_1) = 1$，由引理 1.1 其唯一消费者 $h$ 不可能同时取 $x$ 为输入，故 $h \neq g_2$；
  - 若 $\mathrm{out}_C(g_1) \ge 2$，则 $g_1$ 至少馈入两个互异内部门，故必存在消费者 $h \neq g_2$。
  于是 $g_1, g_2, h$ 为三个互异门。在限制 $x := \varepsilon$ 下，前向常量/一元传播在 $g_1, g_2, h$ 三处各输出 $0$ 个门，其余门各输出至多 $1$ 个门（免费取反吸收一切极性翻转），从而 $C_{U_2}(f|_{x=\varepsilon}) \le s(C) - 3$。$\square$

**下界（对 $n(T) = 2m(T) + x_\oplus(T) + a(T) + 1$ 归纳）.**
- *基础情形*：$n(T) = 1$ 时 $m = x_\oplus = a = 0$，显然 $C_{U_2}(T) = 0$。
- *归纳步*：设 $n(T) \ge 2$，$C$ 为计算 $[T]$ 的极小规模 $U_2$-电路。因 $T$ 本质依赖至少 $2$ 个变量，必有 $s(C) \ge 1$。取 $C$ 中拓扑最前的门 $g_0$，其输入必为两个互异主输入变量 $x, y \in V$。

**情形 A：$c_C(x) = c_C(y) = 1$。**
此时 $[T]$ 仅通过单个 $U_2$ 门 $g_0(x, y) = (x \oplus \alpha) \wedge (y \oplus \beta)$ 依赖 $(x, y)$。故在 $V \setminus \{x, y\}$ 上的四个余因子 $T_{00}, T_{01}, T_{10}, T_{11}$ 中，恰有三个恒等、与第四个（对应 $(\bar{\alpha}, \bar{\beta})$）不同（3 对 1 划分）。设 $v := \mathrm{LCA}_T(x, y)$，其包含 $x$ 与 $y$ 的两个不同子节点为 $c_1, c_2$：
1. $v$ 不能为 $\mathrm{XOR}_2$：将 $[v]$ 传播至根，将 $x \oplus \sigma_x$ 传播至 $c_1$、$y \oplus \sigma_y$ 传播至 $c_2$，得到 $x \oplus y \oplus \sigma$，其四个取值呈 2 对 2 划分，与 $U_2$ 门的 3 对 1 划分矛盾。
2. $v$ 不能为 $\mathrm{MAJ}_3$：同理限制到 $v$ 的第三子节点 $c_3$，取 $c_3 = 0$ 与 $c_3 = 1$ 分别得到 $(x \oplus \sigma_x) \wedge (y \oplus \sigma_y)$ 与 $(x \oplus \sigma_x) \vee (y \oplus \sigma_y)$，给出 $(x, y)$ 的至少 $3$ 个两两不同的余因子，不可能通过单比特门 $g_0(x, y)$ 分解。
3. 故 $v \in \{\mathrm{AND}_2, \mathrm{OR}_2\}$；由对偶性不妨设 $v = \mathrm{AND}_2$。假设从 $v$ 到 $x$ 的真内部路径上存在非 $\mathrm{AND}_2$ 节点，取最靠近 $v$ 的此种节点 $u_r \in \{\mathrm{OR}_2, \mathrm{MAJ}_3, \mathrm{XOR}_2\}$。将 $[v]$ 传播至根，令 $v$ 与 $u_r$ 之间所有 $\mathrm{AND}_2$ 兄弟子树取 $1$，将 $y \oplus \sigma_y$ 传播至 $c_2$，将 $x \oplus \sigma_x$ 传播至 $u_r$ 包含 $x$ 的子节点 $u_{r+1}$。此时 $[T]$ 限制为 $[u_r] \wedge (y \oplus \sigma_y)$。变化 $u_r$ 的其余兄弟子树 $B$：
   - 若 $u_r = \mathrm{OR}_2(u_{r+1}, B)$：$B = 0$ 与 $B = 1$ 分别给出 $(x \oplus \sigma_x) \wedge (y \oplus \sigma_y)$ 与 $y \oplus \sigma_y$，在 $(x, y)$ 的三组赋值 $(\bar{\sigma}_x, \bar{\sigma}_y)$、$(\sigma_x, \bar{\sigma}_y)$、$(\sigma_x, \sigma_y)$ 上产生三对两两不同的输出 $(1,1)$、$(0,1)$、$(0,0)$；
   - 若 $u_r = \mathrm{MAJ}_3(u_{r+1}, B_1, B_2)$：$(B_1, B_2) = (0, 1)$ 与 $(1, 1)$ 产生完全相同的三对不同输出 $(1,1)$、$(0,1)$、$(0,0)$；
   - 若 $u_r = \mathrm{XOR}_2(u_{r+1}, B)$：$B = 0$ 与 $B = 1$ 分别给出 $(x \oplus \sigma_x) \wedge (y \oplus \sigma_y)$ 与 $\neg(x \oplus \sigma_x) \wedge (y \oplus \sigma_y)$，产生三对不同输出 $(1,0)$、$(0,1)$、$(0,0)$。
   三者均与 $g_0(x, y)$ 至多取 $2$ 个值矛盾。对称地，$v$ 到 $y$ 的真内部路径上所有节点亦为 $\mathrm{AND}_2$。
4. 因此，叶 $\ell_x, \ell_y$ 位于 $v$ 处同一个极大连通 $\mathrm{AND}_2$-簇中，该簇计算 $\ell_x \wedge \ell_y \wedge \bigwedge_{i=3}^k S_i$。上述 3 对 1 余因子划分唯一确定 $g_0(x, y) \in \{\ell_x \wedge \ell_y, \neg(\ell_x \wedge \ell_y)\}$。在 $C$ 中用新主输入变量 $t$ 替换门 $g_0$（若有取反则由下游 $U_2$ 门或输出极性免费吸收），得到规模 $s(C) - 1$ 的 $U_2$-电路 $C'$，计算将该簇中的 $\ell_x \wedge \ell_y$ 替换为正叶 $t$ 后的只读树 $T' \in \mathcal{T}$。此时 $(m(T'), x_\oplus(T'), a(T')) = (m(T), x_\oplus(T), a(T) - 1)$，由归纳假设有 $s(C) - 1 \ge 4m + 3x_\oplus + (a - 1)$，即 $s(C) \ge 4m + 3x_\oplus + a$。

**情形 B：$c_C(x) \ge 2$（或对称地 $c_C(y) \ge 2$）。**
设 $p$ 为叶 $\ell_x = (x, \sigma)$ 在 $T$ 中的父节点：
- *子情形 B1（$p = \mathrm{MAJ}_3(\ell_x, B, C)$）*：对任意 $\varepsilon \in \{0, 1\}$，$T|_{x=\varepsilon} \in \mathcal{T}$ 将 $p$ 替换为 $B \wedge C$ 或 $B \vee C$，非常数，参数变为 $(m - 1, x_\oplus, a + 1)$，目标值下降 $4 - 1 = 3$。由引理 1.2，存在 $\varepsilon$ 使 $C_{U_2}(T|_{x=\varepsilon}) \le s(C) - 3$，由归纳假设得 $s(C) \ge 3 + (4m + 3x_\oplus + a - 3) = 4m + 3x_\oplus + a$。
- *子情形 B2（$p = \mathrm{XOR}_2(\ell_x, B)$）*：对任意 $\varepsilon \in \{0, 1\}$，$T|_{x=\varepsilon}$ 将 $p$ 替换为 $B$ 或 $\neg B$，由取反封闭性属于 $\mathcal{T}$ 且非常数，参数变为 $(m, x_\oplus - 1, a)$，目标值下降 $3$。由引理 1.2 与归纳假设得 $s(C) \ge 3 + (4m + 3x_\oplus + a - 3) = 4m + 3x_\oplus + a$。
- *子情形 B3（$p = \mathrm{AND}_2(\ell_x, B)$ 或 $\mathrm{OR}_2(\ell_x, B)$）*：取 $\varepsilon$ 使 $\ell_x(\varepsilon)$ 为 $p$ 的单位元（$\mathrm{AND}_2$ 取 $1$，$\mathrm{OR}_2$ 取 $0$）。此时 $T|_{x=\varepsilon} \in \mathcal{T}$ 将 $p$ 替换为 $B$，参数变为 $(m, x_\oplus, a - 1)$，目标值下降 $1$。而在 $C$ 中，$x$ 馈入的全部 $c_C(x) \ge 2$ 个互异门均收到常数输入而被消除，故 $s(C) \ge 2 + (4m + 3x_\oplus + a - 1) = 4m + 3x_\oplus + a + 1 > 4m + 3x_\oplus + a$。$\blacksquare$

### 推论（精确无穷族）
- **迭代三元多数函数（$h \ge 1$）**：$\mathrm{MAJ}_3^{\diamond h}$ 具 $m = (3^h - 1)/2, x_\oplus = a = 0$ 且单调，故 $C_m(\mathrm{MAJ}_3^{\diamond h}) = C_{DM_0}(\mathrm{MAJ}_3^{\diamond h}) = C_{U_2}(\mathrm{MAJ}_3^{\diamond h}) = 2(3^h - 1)$。
- **$\mathrm{MAJ}_3^{\diamond h} \diamond \mathrm{XOR}_2$**：$m = (3^h - 1)/2, x_\oplus = 3^h, a = 0 \implies C_{U_2} = 5 \cdot 3^h - 2$；因外层单调，底层每个 $\mathrm{XOR}_2$ 仅需正输出，故 $C_{DM_0} = C_{U_2} = 5 \cdot 3^h - 2$。
- **$\mathrm{MAJ}_3^{\diamond h} \diamond \mathrm{IP}_4$**：$m = (3^h - 1)/2, x_\oplus = 3^h, a = 2 \cdot 3^h \implies C_{U_2} = 7 \cdot 3^h - 2$。
- **$\mathrm{XOR}_2 \diamond \mathrm{MAJ}_3^{\diamond h}$**：$m = 3^h - 1, x_\oplus = 1, a = 0 \implies C_{U_2} = 4 \cdot 3^h - 1$。
- **纯奇偶函数 $\mathrm{XOR}_n$**：$m = a = 0, x_\oplus = n - 1 \implies C_{U_2}(\mathrm{XOR}_n) = 3(n - 1)$，作为特例回收 Red'kin (1973) 与 Schnorr (1974) 经典结论。

---

## 3. 定理 2（欧拉线分裂恒等式与通用 $R$-重用投影提升定理）

本节两项主定理均已在 Lean 4（`CircuitDefs.lean` 与 `CircuitSimplify.lean`）中零 `sorry` 形式化验证。

**定理 2(a)（欧拉线分裂恒等式，`Circuit.euler_wire_split`）.** 对任意无死门单输出扇入为 $2$ 的有向无环电路 $C$（涵盖 $s(C) = 0$ 与 $s(C) \ge 1$ 全部情形），恒有
$$s(C) + 1 = W_{\mathrm{in}}(C) + R(C), \qquad \text{等价地} \qquad s(C) = W_{\mathrm{in}}(C) + R(C) - 1.$$

*证明.* 每个内部门有 $2$ 条输入引脚，电路整体有 $1$ 条输出线，共 $2s + 1$ 个信号接收端；每个接收端恰好要么连接一条主输入文字线，要么连接某个内部门 $g_k$ 的输出。因此对任意电路 $C$ 均有总平衡等式（`Circuit.wire_balance`）：
$$\sum_{k=0}^{s-1} \mathrm{out}_C(g_k) + W_{\mathrm{in}}(C) = 2s + 1.$$
当 $C$ 无死门时，对所有 $0 \le k < s$ 有 $\mathrm{out}_C(g_k) \ge 1$，故 $\sum_{k=0}^{s-1} \mathrm{out}_C(g_k) = s + \sum_{k=0}^{s-1}(\mathrm{out}_C(g_k) - 1) = s + R(C)$。代入总平衡等式即得 $s + R(C) + W_{\mathrm{in}}(C) = 2s + 1$，移项得 $s + 1 = W_{\mathrm{in}}(C) + R(C)$。当 $s = 0$ 时，$W_{\mathrm{in}}(C) = 1$ 且 $R(C) = 0$，等式同样精确成立。$\square$

**定理 2(b)（通用 $R$-重用投影提升定理，`universal_reuse_lifting`）.** 设 $\mathcal{B} \in \{DM_0, U_2, B_2\}$（或当 $g$ 单调时允许 $\mathcal{B} = B_m$），$f : \{0,1\}^n \to \{0,1\}$ 非常数，$g : \{0,1\}^m \to \{0,1\}$（$m \ge 1$）本质依赖全部 $m$ 个变量，且 $R \ge 0$ 为整数。则
$$C_{\mathcal{B}, R}(f \diamond g) \ge \min_{0 \le r \le R} \Bigl( m \cdot C_{\mathcal{B}, r}(f) - (m - 1)(r - 1) \Bigr).$$

*证明.* 设 $C$ 为计算 $f \diamond g$ 的无死门 $\mathcal{B}$-电路，规模为 $s = s(C)$，重用预算为 $r = R(C) \le R$。由定理 2(a) 有 $W_{\mathrm{in}}(C) = s + 1 - r$。在每个块 $i \in \{1, \dots, n\}$ 中选取使 $c_C(x_{i, j_i})$ 最小的变量 $x_{i, j_i}$，令 $U := \{x_{1, j_1}, \dots, x_{n, j_n}\}$。由鸽巢平均原理，
$$W_U(C) := \sum_{i=1}^n c_C(x_{i, j_i}) \le \frac{1}{m} W_{\mathrm{in}}(C) = \frac{s + 1 - r}{m}.$$
因 $g$ 本质依赖全部 $m$ 个变量，对每个块 $i$ 存在块内其余 $m - 1$ 个变量的赋值 $\rho_i$ 使 $g|_{\rho_i}(x_{i, j_i}) = x_{i, j_i} \oplus \sigma_i$（若 $g$ 单调则必有 $\sigma_i = 0$）。令 $\rho = \bigcup_{i=1}^n \rho_i$，则 $(f \diamond g)|_\rho = f^\sigma$ 与 $f$ 仅差输入取反（故对任意 $r'$ 有 $C_{\mathcal{B}, r'}(f^\sigma) = C_{\mathcal{B}, r'}(f)$）。

将 $\rho$ 代入 $C$，把 $U$ 之外的主输入文字化为常数 $\{0,1\}$，并逐步化简有向无环图直至无死门、无常数输入门、无重复输入门。对任意中间有向无环图 $D$ 定义**线重用势函数**
$$\Phi(D) := W_U(D) + R(D), \qquad R(D) := \sum_{g \in G(D)} \max(\mathrm{out}_D(g) - 1, 0),$$
其中 $W_U(D)$ 含输出线若直接为 $U$ 中文字时的 $+1$。初始势 $\Phi(D_0) = W_U(C) + r \le \frac{s + 1 - r}{m} + r$。逐项验证四类化简步均满足 $\Delta R \le 0$ 且 $\Delta \Phi \le 0$：
1. *删死门（$\mathrm{out}(g) = 0$）*：删去 $g$ 及其 $2$ 条入边，$\Delta W_U \le 0$，$\Delta R \le 0$，故 $\Delta \Phi \le 0$。
2. *塌缩常数门（$g \equiv c$）*：将 $g$ 的所有输出端替换为常数 $c$ 并删去 $g$ 及其 $2$ 条入边，$\Delta W_U \le 0$，$\Delta R \le 0$，故 $\Delta \Phi \le 0$。
3. *旁路一元门（$g \equiv u$ 或 $\neg u$，$\mathrm{out}(g) \ge 1$，来自一常数输入与信号 $u$）*：（在 $DM_0, B_m$ 中内部门为 $\wedge, \vee$，不会产生 $\neg u$；在 $U_2, B_2$ 中取反由下游门或输出线极性吸收。）将 $g$ 的 $\mathrm{out}(g)$ 条出边改接至 $u$ 并删去 $g$ 及边 $(u \to g)$：
   - 若 $u \in U$：$\Delta W_U = \mathrm{out}(g) - 1$，$\Delta R = -(\mathrm{out}(g) - 1) \le 0$，故 $\Delta \Phi = 0$；
   - 若 $u \in G$：$\mathrm{out}(u) \ge 1$ 变为 $\mathrm{out}(u) - 1 + \mathrm{out}(g) \ge 1$，其对 $R$ 的增量 $+(\mathrm{out}(g) - 1)$ 与删去 $g$ 带来的 $-(\mathrm{out}(g) - 1)$ 精确抵消，$\Delta W_U = 0$，$\Delta R = 0$，故 $\Delta \Phi = 0$。
4. *塌缩同输入门（$g(u, u) \equiv u$ 或 $\neg u$，$\mathrm{out}(g) \ge 1$）*：删去自 $u$ 至 $g$ 的 $2$ 条入边并将 $\mathrm{out}(g)$ 条出边改接至 $u$。若 $u \in U$，则 $\Delta W_U = \mathrm{out}(g) - 2$、$\Delta R = -(\mathrm{out}(g) - 1) \le 0$、$\Delta \Phi = -1$；若 $u \in G$，则 $\mathrm{out}(u) \ge 2$ 变为 $\mathrm{out}(u) - 2 + \mathrm{out}(g) \ge 1$，故 $\Delta R = (\mathrm{out}(g) - 2) - (\mathrm{out}(g) - 1) = -1$ 且 $\Delta \Phi = -1$。

终止所得无死门 $\mathcal{B}$-电路 $C'$ 计算 $f^\sigma$，且 $r' = R(C') \le r \le R$。由定理 2(a)（$s(C') = 0$ 与 $s(C') \ge 1$ 均适用）：
$$C_{\mathcal{B}, r}(f) + 1 \le C_{\mathcal{B}, r'}(f) + 1 \le s(C') + 1 = W_U(C') + R(C') = \Phi(C') \le \Phi(D_0) \le \frac{s + 1 - r}{m} + r.$$
两边乘以 $m$ 并整理即得 $s \ge m \cdot C_{\mathcal{B}, r}(f) - (m - 1)(r - 1)$。对 $0 \le r \le R$ 取最小值即证毕。$\blacksquare$

*注记.* 取 $R = 0$ 即回收公式规模乘法下界 $L(f \diamond g) \ge m L(f)$；取 $R = 1$ 得到精确单重用乘法下界 $C_{\mathcal{B}, 1}(f \diamond g) \ge m \cdot C_{\mathcal{B}, 1}(f)$。

---

## 4. 定理 3（$DM_0$ 与 $U_2$ 的渐近 $2$ 倍分离及 $G_{m_1, m_2}$ 全谱）

**定理 3.** 设 $h_{m_1}(X)$ 与 $h_{m_2}(Y)$ 为不相交变量集 $X, Y$（$|X| = m_1 \ge 1, |Y| = m_2 \ge 1$）上的只读 De Morgan 公式，令 $G_{m_1, m_2}(X, Y) := h_{m_1}(X) \oplus h_{m_2}(Y)$。则：
1. 对一切 $R \in \{0, 1, 2, \dots, \infty\}$，在 $DM_0$ 下扇出重用零收益：
   $$C_{DM_0, R}(G_{m_1, m_2}) = C_{DM_0}(G_{m_1, m_2}) = 2(m_1 + m_2) - 1.$$
2. 对一切 $R \in \{0, 1, 2, \dots, \infty\}$，在 $U_2$ 下的完整精确谱为
   $$C_{U_2, R}(G_{m_1, m_2}) = \begin{cases} 2(m_1 + m_2) - 1, & R = 0, \\ m_1 + m_2 + \min(m_1, m_2), & R = 1, \\ m_1 + m_2 + 1, & R \ge 2. \end{cases}$$

特别地，取 $m_1 = m_2 = m$ 与 $G_m := G_{m, m}$ 时，$C_{DM_0}(G_m) / C_{U_2}(G_m) = (4m - 1)/(2m + 1) \to 2$，渐近贴合双轨上界 $C_{DM_0}(f) \le 2 C_{U_2}(f)$。

### 证明

**第 (1) 部分（$DM_0$）.** $G_{m_1, m_2}$ 的每个变量 $v \in X \cup Y$ 均为双单调变量（将另一块分别赋值为 $0$ 与 $1$ 可得关于 $v$ 严格递增与严格递减的一维限制）。因 $DM_0$ 的内部门全为单调门 $\{\wedge, \vee\}$，主输入文字 $+v$ 与 $\neg v$ 均须出现，故 $c_C(v) \ge 2$，从而 $W_{\mathrm{in}}(C) \ge 2(m_1 + m_2)$。对任意无死门 $DM_0$-电路 $C$，由定理 2(a) 得
$$s(C) = W_{\mathrm{in}}(C) + R(C) - 1 \ge 2(m_1 + m_2) - 1 + R(C) \ge 2(m_1 + m_2) - 1.$$
树状公式 $(h_{m_1}(X) \vee h_{m_2}(Y)) \wedge (\neg h_{m_1}(X) \vee \neg h_{m_2}(Y))$ 在 $R = 0$ 时即达到 $2(m_1 + m_2) - 1$ 门。

**第 (2) 部分（$U_2$）.**
- *$R = 0$*：由所有变量双单调得 $L(G_{m_1, m_2}) \ge 2(m_1 + m_2)$，与上述公式匹配，故 $C_{U_2, 0}(G_{m_1, m_2}) = 2(m_1 + m_2) - 1$。
- *$R \ge 2$*：由定理 1（$m = 0, x_\oplus = 1, a = (m_1 - 1) + (m_2 - 1)$）得 $C_{U_2}(G_{m_1, m_2}) = m_1 + m_2 + 1$，且在 $R = 2$ 时通过共享 $h_{m_1}(X)$ 与 $h_{m_2}(Y)$ 的输出即可实现。
- *$R = 1$*：上界由在树状公式中共享较大一块（$h_{m_1}$ 或 $h_{m_2}$）给出，节省 $\max(m_1, m_2) - 1$ 门，得 $m_1 + m_2 + \min(m_1, m_2)$。下界方面，设 $C$ 为计算 $G_{m_1, m_2}$ 的无死门 $U_2$-电路且 $R(C) \le 1$。若 $R(C) = 0$，结论显然；若 $R(C) = 1$，则存在唯一分支门 $g^*$ 满足 $\mathrm{out}_C(g^*) = 2$，从而 $C$ 唯一分解为两棵 De Morgan 树 $(T_0, T_{\mathrm{out}})$，其中 $T_0$ 计算中间信号 $t = [g^*]$，$T_{\mathrm{out}}$ 恰含 $2$ 个 $t$-叶，且由定理 2(a) 有 $s(C) = W_{\mathrm{in}}(C) = \sum_v c_C(v)$。记 $S_1 := \{v \in X \cup Y : c_C(v) = 1\}$：
  1. 对每个 $v \in S_1$ 必有 $c_{T_0}(v) = 1$ 且 $c_{T_{\mathrm{out}}}(v) = 0$：否则将 $t$ 展开为 $T_0$ 所得树公式 $T_{\mathrm{unroll}}$ 中 $v$ 仍仅出现一次，与 $v$ 双单调矛盾。
  2. $S_1$ 不可能同时含某 $x^* \in X$ 与某 $y^* \in Y$：否则将 $X \setminus \{x^*\}$ 赋值为使 $h_{m_1}(X) = x^* \oplus \sigma_x$、将 $Y \setminus \{y^*\}$ 赋值为使 $h_{m_2}(Y) = y^* \oplus \sigma_y$，则 $G_{m_1, m_2}$ 限制为 $x^* \oplus y^* \oplus \sigma$；但此时 $C$ 仅通过 $T_0$ 在 $\{x^*, y^*\}$ 上的只读限制（必为单调/反单调的 AND/OR 型 3 对 1 划分，不可能等于 $x^* \oplus y^*$）依赖 $(x^*, y^*)$，矛盾。
  3. 故必有 $S_1 \subseteq X$（此时所有 $y \in Y$ 满足 $c_C(y) \ge 2$，得 $W_{\mathrm{in}}(C) \ge m_1 + 2m_2$）或 $S_1 \subseteq Y$（得 $W_{\mathrm{in}}(C) \ge 2m_1 + m_2$）。两种情形均有 $s(C) = W_{\mathrm{in}}(C) \ge m_1 + m_2 + \min(m_1, m_2)$。$\blacksquare$

---

## 5. 定理 4（$\mathrm{MAJ}_3 \diamond \mathrm{XOR}_2$ 的 $R = 1$ 樱桃三角形刚性与 $H_{6m}$ 双相谱）

**定理 4(a).** 对 $M_\oplus := \mathrm{MAJ}_3 \diamond \mathrm{XOR}_2 = \mathrm{MAJ}_3(x_1 \oplus x_2, y_1 \oplus y_2, z_1 \oplus z_2)$，
$$C_{U_2, 1}(M_\oplus) = C_{DM_0, 1}(M_\oplus) = 16.$$

### 证明

**上界.** 在 $\mathrm{MAJ}_3$ 的 $5$-叶公式中共享一个底层 $\mathrm{XOR}_2$（$3$ 门、$4$ 叶），即得 $R = 1$ 的 $DM_0$-电路，规模为 $16$。

**引理 4.1（$7$ 门 $R = 1$ 电路的度 $1$ 异或排除引理）.** 设 $f(a, b, y, z)$ 为 $Q_\tau(a, b, y, z) = \mathrm{MAJ}_3(a, b \oplus \tau, y \oplus z)$ 或 $P_\star(a, b, y, z) = (a \oplus b) \star (y \oplus z)$（$\star \in \{\wedge, \vee\}$）。则不存在规模 $s(C) = 7$、重用 $R(C) = 1$ 的无死门 $U_2$-电路 $C = (T_0, T_{\mathrm{out}})$ 计算 $f$ 且满足 $c_C(y) \le 1$。

*证明.* 反设存在此种电路，则必有 $c_C(y) = 1$。因 $y$ 在 $Q_\tau$ 与 $P_\star$ 中均双单调，故 $c_{T_0}(y) = 1$ 且 $c_{T_{\mathrm{out}}}(y) = 0$。进一步，与定理 3 中相同的 $S_1$-不相容论证给出对每个 $w \in \{a, b, z\}$ 均有 $c_C(w) \ge 2$（对 $w = z$，固定 $(a, b)$ 使 $f = y \oplus z$ 会使 $T_0$ 在 $\{y, z\}$ 上只读；对 $w \in \{a, b\}$，$(y, w)$ 诱导至少 $3$ 个互异余因子，不可能经单比特 $t = [T_0]$ 分解）。由 $W_{\mathrm{in}}(C) = s(C) = 7$，四变量度数必为 $(c(a), c(b), c(z), c(y)) = (2, 2, 2, 1)$。

对 De Morgan 树 $T_0$ 中唯一的 $y$-叶作单叶祖先链分解：沿该叶至 $T_0$ 根的路径，所有 $\wedge$-兄弟子树构成合取 $\alpha(a, b, z)$，所有 $\vee$-兄弟子树构成析取 $\beta(a, b, z)$，且叶数 $|T_0| = 1 + |\alpha| + |\beta|$。令 $D$ 为使 $f$ 化简为 $y \oplus z$（或 $\neg(y \oplus z)$）的四组 $(a, b, z)$ 赋值集合（对 $Q_0$ 为 $a \neq b, z \in \{0,1\}$；对 $P_\wedge$ 为 $a \neq b, z \in \{0,1\}$；其余对偶）。在 $D$ 的全部 $4$ 组赋值上 $f$ 均依赖 $y$，故 $T_0$ 必依赖 $y$，从而在 $D$ 上 $\alpha \equiv 1$ 且 $\beta \equiv 0$。由于任意单个文字在 $D$ 上既取 $0$ 又取 $1$，非空的 $\alpha$ 或 $\beta$ 的叶数必至少为 $2$。又因 $|T_0| \ge 2$，两者至少其一非空：
- *子情形 1（$\beta$ 空，$|\alpha| \ge 2$）*：则 $|T_0| \ge 3$，$P_{\mathrm{out}} := 7 - |T_0| \le 4$。令 $y$ 取 $\wedge$ 吸收值使 $T_0 \equiv 0$，则 $T_{\mathrm{out}}|_{t=0}$ 为叶数 $\le 4$ 的树公式，计算 $f|_{y=\varepsilon}$（对 $Q_\tau$ 为 $\mathrm{MAJ}_3$，对 $P_\star$ 为 $z \star (a \oplus b)$，两者均需 $L = 5$ 叶），矛盾。
- *子情形 2（$\alpha$ 空，$|\beta| \ge 2$）*：对偶（令 $y$ 取 $\vee$ 吸收值使 $T_0 \equiv 1$），同样导出叶数 $\le 4$ 的公式计算需 $5$ 叶的函数，矛盾。
- *子情形 3（$|\alpha| \ge 2$ 且 $|\beta| \ge 2$）*：则 $|T_0| \ge 5$，$P_{\mathrm{out}} \le 2$。因 $\{a, b, z\}$ 共 $3$ 个变量而 $T_{\mathrm{out}}$ 仅有至多 $2$ 个主叶，必存在 $w \in \{a, b, z\}$ 使 $c_{T_{\mathrm{out}}}(w) = 0$，从而 $f$ 仅通过 $t = [T_0]$ 依赖 $(y, w)$。若 $w = z$，固定 $(a, b)$ 使 $f = y \oplus z$，则 $T_0$ 须计算 $y \oplus z$ 或其否定，与 $c_{T_0}(y) = 1$ 矛盾；若 $w \in \{a, b\}$，则 $(y, w)$ 诱导至少 $3$ 个互异余因子，与单比特 $t$ 矛盾。$\square$

**主下界（$C_{U_2, 1}(M_\oplus) \ge 16$）.**
反设存在极小规模无死门 $U_2$-电路 $C$ 计算 $M_\oplus$，满足 $R(C) \le 1$ 且 $s(C) \le 15$。因 $L(M_\oplus) = 20$（从而 $C_{U_2, 0}(M_\oplus) = 19 > 15$），必有 $R(C) = 1$，记 $C = (T_0, T_{\mathrm{out}})$，其中 $s(C) = |T_0| + P_{\mathrm{out}} = W_{\mathrm{in}}(C) \le 15$。由定理 1 有 $s(C) \ge C_{U_2}(M_\oplus) = 13$；展开 $t$ 得树公式叶数 $s(C) + |T_0| \ge L(M_\oplus) = 20$，故 $|T_0| \ge 5$ 且 $P_{\mathrm{out}} \le 10$。

由 $C$ 的极小性，Subbotovskaya 兄弟不相交引理分别在 $T_0$ 与 $T_{\mathrm{out}}$ 中成立（任意树内若存在同变量两叶互为兄弟或其祖先出现重复冗余，替换后不增 $R$ 且严格减 $s(C)$）。

**步骤 1（$C$ 上的限制二分）.** 任取度数 $d = c_C(v) \ge 2$ 的变量 $v$，取 $\varepsilon_v \in \{0, 1\}$ 为其在 $\mathcal{L}_{T_0}(v) \sqcup \mathcal{L}_{T_{\mathrm{out}}}(v)$ 中的多数吸收值，吸收叶数 $k = k_0 + k_{\mathrm{out}} \ge \lceil d/2 \rceil$。注意 $M_\oplus|_{v=\varepsilon_v} \cong M_5 = \mathrm{MAJ}_3(a, u \oplus v', y \oplus z)$，满足 $L(M_5) = 14$ 与 $C_{U_2}(M_5) = 10$（定理 1）。检验 $v := \varepsilon_v$ 下的三种塌缩情形：
- *塌缩 A（$T_0|_{v=\varepsilon_v}$ 为常数）*：得 $M_5$ 的树公式，叶数 $\le P_{\mathrm{out}} \le 10 < 14$，矛盾。
- *塌缩 B（$T_0|_{v=\varepsilon_v}$ 为单文字）*：代入至多 $2$ 个 $t$-叶，得 $M_5$ 的树公式，叶数 $\le P_{\mathrm{out}} + 2 \le 12 < 14$，矛盾。
- *塌缩 C（$|T_0|_{v=\varepsilon_v}| \ge 2$ 且 $T_{\mathrm{out}}$ 中至少 $1$ 个 $t$-叶被吸收）*：若两 $t$-叶皆消，叶数 $\le P_{\mathrm{out}} \le 10 < 14$；若恰消 $1$ 个 $t$-叶，展开剩余的 $1$ 个 $t$-叶得树公式叶数 $\le s(C) + 1 - d - k \le 16 - 2 - 1 = 13 < 14$，矛盾。

因此对每个 $d \ge 2$ 的变量 $v$ 均**不发生塌缩**：$C' := C|_{v=\varepsilon_v}$ 为计算 $M_5$ 的合法 $R = 1$ $U_2$-电路，满足
$$10 \le s(C') \le s(C) - d - \sum_{p \in A_v(\varepsilon_v)} |S(p)| \le s(C) - d - k.$$
因 $\sum_{v} c_C(v) = s(C) \ge 13$，六变量中必有 $d \ge 3$（从而 $k \ge 2$）者。这立即迫使 $s(C) \ge 10 + 3 + 2 = 15$（故 $s(C) = 15$）且对全部 $6$ 个变量有 $c_C(v) \le 3$（若 $d \ge 4$ 则 $k \ge 2$，$15 - 4 - 2 = 9 < 10$）。并且对每个 $c_C(v) = 3$ 的变量，其吸收分配必为 $(2, 1)$，在 $\varepsilon_v$ 下被吸收的 $2$ 个 $v$-叶均须处于**樱桃门**（cherry gate，兄弟子树叶数 $|S(p)| = 1$ 且非 $t$-叶）中，且 $s(C') = 10$ 紧取等。

**步骤 2（$M_5$ 的 $10$ 门 $R = 1$ 电路精确度刚性）.** 设 $C' = (T_0', T_{\mathrm{out}}')$ 为计算 $M_5(a, u \oplus v', y \oplus z)$ 的任意 $10$ 门 $R = 1$ $U_2$-电路。**关键补注（全局极小性）**：由定理 1，$C_{U_2}(M_5) = 10$，故任意 $10$ 门 $R = 1$ 电路 $C'$ 自动在全体 $U_2$-电路中达到全局极小规模（从而更在 $R \le 1$ 电路中极小），因此 Subbotovskaya 兄弟不相交引理无条件适用于 $T_0'$ 与 $T_{\mathrm{out}}'$，保证下文同一变量 $w$ 的全部叶及其被吸收兄弟互不相交。

展开得 $|T_0'| \ge L(M_5) - 10 = 4$ 且 $P_{\mathrm{out}}' \le 6$。反设某变量 $w \in \{a, u, v', y, z\}$ 满足 $d' = c_{C'}(w) \ge 3$（多数吸收值 $\varepsilon_w$ 处吸收 $k' \ge 2$ 叶）。限制 $w := \varepsilon_w$ 得 $Q_\tau$（$w \neq a$）或 $P_\star$（$w = a$），两者均满足 $L = 8$ 与 $C_{U_2} = 7$（定理 1）。检验各塌缩情形：
- *塌缩 A*：树公式叶数 $\le P_{\mathrm{out}}' \le 6 < 8$，矛盾。
- *塌缩 B*：若 $c_{T_{\mathrm{out}}'}(w) \ge 1$，则剩余树公式叶数 $\le (P_{\mathrm{out}}' - 1) + 2 \le 7 < 8$；若 $c_{T_{\mathrm{out}}'}(w) = 0$，则 $w$ 的全部 $d' \ge 3$ 个叶及其互异的 $k' \ge 2$ 个被吸收兄弟再加 $1$ 个留存文字全在 $T_0'$ 内，故 $|T_0'| \ge 1 + 3 + 2 = 6 \implies P_{\mathrm{out}}' \le 4$，代入后树公式叶数 $\le 4 + 2 = 6 < 8$，矛盾。
- *塌缩 C*：树公式叶数 $\le 10 + 1 - 3 - 2 = 6 < 8$，矛盾。
- *非塌缩*：$7 \le s(C'') \le 10 - 3 - 2 = 5 < 7$，矛盾。

故对 $M_5$ 的全部 $5$ 个变量有 $c_{C'}(w) \le 2$；由 $\sum_w c_{C'}(w) = 10$ 得**每个变量在 $C'$ 中度数恰为 $2$**。

**步骤 3（樱桃三角形矛盾）.** 回到 $15$ 门电路 $C$：若存在 $c_C(v_1) = 1$ 的变量，任取 $c_C(v) = 3$ 的变量限制 $v := \varepsilon_v$ 将得 $c_{C'}(v_1) \le 1 < 2$，与步骤 2 矛盾。故 $C$ 的度序列必为 $(3, 3, 3, 2, 2, 2)$。记三个 $3$ 度变量为 $\{A, B, C^*\}$。对每个 $X \in \{A, B, C^*\}$，限制 $X := \varepsilon_X$ 消去 $X$ 的 $2$ 个樱桃兄弟且须使余下 $5$ 个变量度数全降至 $2$，故 $X$ 的两个樱桃兄弟必恰好是 $\{A, B, C^*\} \setminus \{X\}$。于是 $C$ 包含**三个互异樱桃门** $\{A, B\}$、$\{A, C^*\}$、$\{B, C^*\}$。

限制 $A := \varepsilon_A$：樱桃门 $\{B, C^*\}$ 完整保留至计算 $M_5$ 的 $10$ 门 $R = 1$ 电路 $C'$ 中，且 $c_{C'}(B) = c_{C'}(C^*) = 2$。在块对称性下，$\{A, B, C^*\}$ 仅有两种分布：
- *构型 1（$A \in B_1, B \in B_2, C^* \in B_3$）*：令 $B := \varepsilon_{C'}(B)$（$B$ 在樱桃 $\{B, C^*\}$ 中的吸收值），得 $C''$ 计算 $Q_\tau(A', B', C^*, C^{*\prime})$，其中 $C^*$ 为双单调异或变量。
- *构型 2（$A, B \in B_1, C^* \in B_2$）*：此时 $B$ 即 $M_5$ 的单槽变量，令 $B := \varepsilon_{C'}(B)$ 得 $C''$ 计算 $P_\star(C^*, C^{*\prime}, z_1, z_2)$，其中 $C^*$ 仍为双单调异或变量。

两种构型中，限制 $B := \varepsilon_{C'}(B)$ 均消去 $B$ 的 $2$ 叶与樱桃 $\{B, C^*\}$ 中的 $1$ 个 $C^*$-叶，使 $c(C^*) \le 1$。检验 $C''$ 的塌缩情形：
- *塌缩 A*：树公式叶数 $\le P_{\mathrm{out}}' \le 6 < 8$，矛盾。
- *塌缩 B（$T_0'|_{B=\varepsilon}$ 化为单文字 $(u, \tau)$）*：若 $u \neq C^*$，代入后树公式中 $c(C^*) \le 1$，与 $C^*$ 双单调矛盾。若 $u = C^*$：
  - 若 $T_{\mathrm{out}}'$ 在 $B := \varepsilon$ 下损失至少 $1$ 个主叶，则代入后树公式叶数 $\le (P_{\mathrm{out}}' - 1) + 2 \le 7 < 8$，矛盾；
  - 否则 $c_{T_{\mathrm{out}}'}(B) = 0$，且樱桃 $\{B, C^*\}$ 与留存 $C^*$-叶全在 $T_0'$ 中，从而 $c_{T_{\mathrm{out}}'}(B) = c_{T_{\mathrm{out}}'}(C^*) = 0$。若 $|T_0'| \ge 5$，则 $P_{\mathrm{out}}' \le 5$，代入后叶数 $\le 5 + 2 = 7 < 8$，矛盾；若 $|T_0'| = 4$，则 $T_0'$ 仅含变量 $\{B, C^*\}$，于是 $M_5$ 仅通过单比特函数 $[T_0'](B, C^*)$ 依赖 $(B, C^*)$，但在构型 1 与构型 2 中 $(B, C^*)$ 均诱导至少 $3$ 个互异余因子，矛盾。
- *塌缩 C（$T_{\mathrm{out}}'$ 中有 $t$-叶被吸收）*：则 $B$ 同时吸收了樱桃 $\{B, C^*\}$ 与 $T_{\mathrm{out}}'$ 中某 $t$-叶兄弟（$k' = 2$），展开得树公式叶数 $\le 10 + 1 - 2 - 2 = 7 < 8$，矛盾。
- *非塌缩*：$C''$ 为计算 $Q_\tau$ 或 $P_\star$ 的 $7$ 门 $R = 1$ $U_2$-电路且 $c_{C''}(C^*) \le 1$，与**引理 4.1**矛盾。$\blacksquare$

**定理 4(b)（$H_{6m} = (\mathrm{MAJ}_3 \diamond \mathrm{XOR}_2) \diamond h_m$ 的精确双相谱）.** 设 $h_m$ 为任意 $m \ge 1$ 元只读 De Morgan 函数。则对一切整数 $R \ge 0$：
1. 在 $U_2$ 下：
   $$C_{U_2, R}(H_{6m}) = \begin{cases} 20m - 1, & R = 0, \\ 16m, & R = 1, \\ (14 - R)m + (R - 1), & 2 \le R \le 8, \\ 6m + 7, & R \ge 8. \end{cases}$$
2. 在 $DM_0$ 下（第二相完全消失）：
   $$C_{DM_0, R}(H_{6m}) = \begin{cases} 20m - 1, & R = 0, \\ 16m, & R = 1, \\ 12m + 1, & R \ge 2. \end{cases}$$

*证明.*
(1) $R = 0$ 由 $L(H_{6m}) = 20m$ 得 $20m - 1$。$R = 1$ 时下界由定理 2(b) 与定理 4(a) 得 $m \cdot C_{U_2, 1}(M_\oplus) = 16m$，上界由在外层 $\mathrm{MAJ}_3$ 中共享一个 $G_m$ 树（$4m - 1$ 门）给出。对 $2 \le R \le 8$，记 $\Psi(r) := m \cdot C_{U_2, r}(M_\oplus) - (m - 1)(r - 1)$：有 $\Psi(0) = 20m - 1 \ge \Psi(1) = 16m \ge \Psi(2) = 12m + 1$，且对 $r \ge 2$ 由 $C_{U_2, r}(M_\oplus) = 13$ 得 $\Psi(r) = (14 - r)m + (r - 1)$ 单调递减，故定理 2(b) 给出下界 $(14 - R)m + (R - 1)$；上界从 $R = 2$ 的 $12m + 1$ 门电路出发，每增加 $1$ 次线分裂即在三个底层 $G_m$ 之一内部共享一个 $h_m$ 输出（共 $6$ 个可共享，每次省 $m - 1$ 门），精确匹配下界。$R \ge 8$ 时由定理 1 得 $C_{U_2}(H_{6m}) = 4(1) + 3(3) + 6(m - 1) = 6m + 7$。
(2) $R = 0, 1$ 上界本即为 $DM_0$-电路。对 $R \ge 2$，上界 $4 + 3(4m - 1) = 12m + 1$ 在 $R = 2$ 实现；下界方面，若 $R(C) \le 1$ 则 $s(C) \ge 16m > 12m + 1$，若 $R(C) \ge 2$ 则因 $H_{6m}$ 全部 $6m$ 个变量双单调有 $W_{\mathrm{in}}(C) \ge 12m$，由定理 2(a) 立即得 $s(C) = W_{\mathrm{in}}(C) + R(C) - 1 \ge 12m + 2 - 1 = 12m + 1$。$\blacksquare$

同理，结合定理 2(b)、定理 1 与 $R = 0$ 公式规模，可得 $\mathrm{MAJ}_3 \diamond h_m$、$M_5 \diamond h_m$、$K_7 \diamond h_m$ 与 $\mathrm{XOR}_3 \diamond h_m$ 的全谱精确公式（见 `verify.py` 核验表）。

---

## 6. 定理 5（$B_2$ 右复合精确可加性与 $\mathrm{MAJ}_3^{\diamond h}$ 的 $1$ 门夹逼）

**命题 5.1（$B_2$ 逐步限制精确可加性，修复哑元前提 `DependsOnAll f`）.** 设 $f : \{0,1\}^k \to \{0,1\}$ **本质依赖全部 $k$ 个变量**，且 $g_1, \dots, g_k$ 为定义在不相交变量块（块大小分别为 $r_1, \dots, r_k \ge 1$）上的布尔函数，满足每个 $g_i$ 均存在一列 $r_i - 1$ 次单变量常数限制将其化为单文字，且在每次限制前 $g_i$ 仍非常数并本质依赖该次所限制的变量（例如 $\mathrm{XOR}_r$、任意只读公式 $h_r$、以及经 $x_1 := 1, x_3 := 1, x_4 := 0$ 化简的 $\mathrm{IP}_4$）。则
$$C_{B_2}\bigl(f \diamond (g_1, \dots, g_k)\bigr) \ge C_{B_2}(f) + \sum_{i=1}^k (r_i - 1).$$
若进一步每个 $g_i$ 满足 $C_{B_2}(g_i) = r_i - 1$（对 $\mathrm{XOR}_r$、只读公式 $h_r$ 与 $\mathrm{IP}_4$ 均成立），则等号精确成立：
$$C_{B_2}\bigl(f \diamond (g_1, \dots, g_k)\bigr) = C_{B_2}(f) + \sum_{i=1}^k (r_i - 1).$$

*证明.* 对 $D := \sum_{i=1}^k (r_i - 1)$ 作归纳。$D = 0$ 时每个 $g_i$ 为单文字，$f \diamond (g_1, \dots, g_k)$ 与 $f$ 仅差输入极性，在 $B_2$ 下规模相等。设 $D \ge 1$，取某块 $i$ 满足 $r_i \ge 2$，设其限制序列第一步为 $x := \varepsilon$，且令 $F := f \diamond (g_1, \dots, g_k)$。
因 $f$ 本质依赖第 $i$ 个变量，存在其余 $k - 1$ 个坐标的赋值使 $f$ 随第 $i$ 坐标翻转；因其余各块 $g_j$（$j \neq i$）均非常数，可在各块 $j \neq i$ 上实现该赋值；又因 $g_i$ 本质依赖 $x$，翻转 $x$ 翻转 $g_i$ 进而翻转 $F$。故 $F$ 本质依赖 $x$。再因 $r_i \ge 2$ 且 $g_i|_{x=\varepsilon}$ 仍非常数，$F$ 至少本质依赖块 $i$ 中的 $2$ 个变量，故计算 $F$ 的极小 $B_2$-电路 $C$ 必满足 $s(C) \ge 1$ 且 $x$ 至少馈入 $1$ 个内部门。令 $x := \varepsilon$ 消除该门（`Circuit.restrict_drop_1`），得 $C_{B_2}(F|_{x=\varepsilon}) \le C_{B_2}(F) - 1$。由于 $g_i|_{x=\varepsilon}$ 满足少一步的归纳前提，由归纳假设得 $C_{B_2}(F) \ge 1 + C_{B_2}(f) + (D - 1) = C_{B_2}(f) + D$。当 $C_{B_2}(g_i) = r_i - 1$ 时，直接将各 $g_i$ 的极小 $B_2$-电路接入 $f$ 的极小 $B_2$-电路即得匹配上界。$\square$

*注记（为何 `DependsOnAll f` 不可或缺）.* 若 $f$ 仅要求非常数而允许哑元（例如 $f(x_1, x_2) = x_1$），则 $f(g_1, g_2) = g_1$ 的 $B_2$ 规模与 $r_2$ 无关，可加性失效。故必须要求 $f$ 本质依赖全部 $k$ 个变量。

**推论.** 因 $\mathrm{MAJ}_3$ 本质依赖全部 $3$ 个变量且 $C_{B_2}(\mathrm{MAJ}_3) = 4$，有 $C_{B_2}(\mathrm{MAJ}_3 \diamond \mathrm{XOR}_2) = 7$、$C_{B_2}(\mathrm{MAJ}_3 \diamond \mathrm{AND}_2) = 7$、$C_{B_2}(\mathrm{MAJ}_3 \diamond \mathrm{IP}_4) = 13$。

**$\mathrm{MAJ}_3^{\diamond h}$ 的 $B_2$ 精确 $1$ 门夹逼与公开问题.**
对任意 $h \ge 1$，$\mathrm{MAJ}_3^{\diamond h}$ 中任意两变量均诱导至少 $3$ 个互异余因子（即属于 Schnorr 类 $Q_{2,3}^{3^h}$），由 Schnorr $2n - 3$ 下界与上界 $2(3^h - 1)$ 得
$$2 \cdot 3^h - 3 \le C_{B_2}(\mathrm{MAJ}_3^{\diamond h}) \le 2(3^h - 1).$$
将定理 1 证明移至 $B_2$ 时，情形 A（单调性排除 $\mathrm{XOR}$ 首门）、子情形 B3（单位元消除 $\ge 2$ 门）、以及子情形 B1 中馈入非异或门或出度 $\ge 3$ 的情形均成立；唯一剩余障碍是全体高扇出变量父节点皆为 $\mathrm{MAJ}_3$、出度恰为 $2$ 且两条出边均为 $\mathrm{XOR}$ 门。离线有限范围精确搜索已证 $C_{B_2}(K_5) = 8 = 2(5) - 2$、$C_{B_2}(S_4) = 6 = 2(4) - 2$、$C_{B_2}(a \oplus K_5) = 7$、$C_{B_2}(z_1 \oplus K_5) = 8$，并给出 $Q_{2,3}^4$ 中非单调自对偶函数可达 $2n - 3 = 5$（$32/160$）而单调自对偶函数无一可达 $5$ 的精确分类；确定 $h \ge 2$ 时 $C_{B_2}(\mathrm{MAJ}_3^{\diamond h})$ 究竟取 $2 \cdot 3^h - 3$ 还是 $2 \cdot 3^h - 2$（以及 $C_{B_2}(\mathrm{XOR}_2 \diamond \mathrm{MAJ}_3) \in \{8, 9\}$）仍为简洁明确的公开问题。
