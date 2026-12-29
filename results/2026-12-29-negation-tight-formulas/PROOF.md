# 反相门阈值处的精确单调分解、双下影连通性与奇偶公式三次方膨胀：完整数学证明

本文档给出 `negation-tight-formulas` 工程中全部四组核心定理的完整中文严谨证明，并与纯 Lean 4（`v4.37.0-rc1`，零外部依赖）形式化模块逐条对应。所有顶层定理均已通过 `Audit.lean` 的公理审计（0 `sorry`、0 警告、仅依赖标准内核公理 `propext`、`Classical.choice`、`Quot.sound`）。

---

## 1. 预备知识与记号

设 $n \ge 1$，记 $n$ 维布尔超立方体为 $Q_n = \{0,1\}^n$，将每个顶点 $x \in Q_n$ 与其支撑集 $\{i \in [n] : x_i = 1\}$ 等同，记其 Hamming 权重为 $|x|$。记 $0^n$ 为全零顶点，$1^n$ 为全一顶点。按分量偏序记 $u \le v$；若 $u \le v$ 且 $|v| = |u| + 1$，称 $(u,v)$ 为一条有向覆盖边，记作 $u \lessdot v$。若 $d_H(u,v) := |u \triangle v| = 1$，称 $u, v$ 在无向超立方体 $Q_n$ 中相邻，记作 $u \sim v$（本文仅在此处作为无向邻接关系记号使用，不与范围号混用）。

### 1.1 上集与下影

子集 $A \subseteq Q_n$ 称为**上集**（upset），如果 $u \in A$ 且 $u \le v$ 推出 $v \in A$。布尔函数 $g : Q_n \to \{0,1\}$ 称为**单调函数**，当且仅当 $g^{-1}(1)$ 为上集。记 $\overline{B} := Q_n \setminus B$。对上集 $B \subseteq Q_n$，定义其**自反一下影**与**自反双下影**分别为
$$\partial^- B := \{x \in Q_n : \exists b \in B,\ x \le b \text{ 且 } |b| - |x| \le 1\},$$
$$\partial_2^- B := \{x \in Q_n : \exists b \in B,\ x \le b \text{ 且 } |b| - |x| \le 2\}.$$
对于单调函数 $g, h : Q_n \to \{0,1\}$，简记 $\partial^- g \le h$ 表示 $\partial^-(g^{-1}(1)) \subseteq h^{-1}(1)$，即每当 $g(b) = 1$ 且 $x \le b, |b|-|x| \le 1$ 时必有 $h(x) = 1$。

### 1.2 限反相门布尔公式模型

基 $\{\land, \lor, \neg\}$ 上的**布尔公式** $F$ 是有限有根树：叶节点标有正文字 $x_1, \dots, x_n$（叶规模计 $1$）或布尔常量 $0, 1$（叶规模计 $0$），内部节点为二元门 $\land, \lor$ 或一元反相门 $\neg$。记 $L(F)$ 为 $F$ 中变量叶节点总数，$\operatorname{neg}(F)$ 为 $F$ 中 $\neg$ 门总数，$\operatorname{eval}(F) : Q_n \to \{0,1\}$ 为其求值函数。对整数 $t \ge 0$ 与布尔函数 $f : Q_n \to \{0,1\}$，定义
$$L^{(t)}(f) := \min\{L(F) : \operatorname{eval}(F) = f,\ \operatorname{neg}(F) \le t\}, \qquad L(f) := \min_t L^{(t)}(f).$$
对单调函数 $g$，记单调公式规模为 $L_m(g) := L^{(0)}(g)$；为统一处理常量，令 $L_m^*(g) := 0$（若 $g \equiv 0$ 或 $g \equiv 1$），否则 $L_m^*(g) := L_m(g)$。由常量传播（`Formulas.lean` 中的 `exists_constFree_of_nonconst`）可知，对任意非常量函数 $f$，允许常量叶 $0, 1$ 不改变 $L^{(t)}(f)$ 的取值。

### 1.3 限反相门有向无环电路模型（[P3-R1] 精确规模约定）

基 $\{\land, \lor, \neg\}$ 上的**有向无环电路**（DAG circuit）$\mathcal{C}$ 是一条由若干门依次组成的直线程序（straight-line program），输入线为常量 $0, 1$ 与变量 $x_1, \dots, x_n$，每个门为二元门 $\land, \lor$ 或一元门 $\neg$，并指定一条输出线（双输出电路指定两条输出线）。

**重要规模约定**：本文及 Lean 形式化模块 `NegationTightFormulas/OneNegCircuit.lean`（定义 `GateSeq.binSize` 与 `Circuit.binSize`）中，**电路规模一律计 $\{\land, \lor\}$ 二元门的总数，不计 $\neg$ 门个数**。记 $\operatorname{binSize}(\mathcal{C})$ 为电路 $\mathcal{C}$ 中二元门 $\land, \lor$ 的数量，$\operatorname{neg}(\mathcal{C})$ 为 $\mathcal{C}$ 中 $\neg$ 门的数量。对预算 $t \ge 0$，定义
$$C^{(t)}(f) := \min\{\operatorname{binSize}(\mathcal{C}) : \operatorname{eval}(\mathcal{C}) = f,\ \operatorname{neg}(\mathcal{C}) \le t\}.$$
特别地，$C_m(g) := C^{(0)}(g)$ 为单调函数 $g$ 的最小单调电路二元门数；对一对单调函数 $(g_1, g_2)$，记 $C_m(g_1, g_2)$ 为同时计算 $(g_1, g_2)$ 的双输出单调电路的最小二元门数。记 $C_{U_2}(f)$ 为 $U_2$ 基（全体二元布尔函数除去 $\oplus, \equiv$，等价于允许任意输入取反的 $\{\land, \lor\}$ 门，同样不计 $\neg$ 门）下的最小二元门电路规模。此约定与电路复杂度经典文献（如 Schnorr、Red'kin、Morizumi）及 `OneNegCircuit.lean` 完全一致。

### 1.4 极大链、下降数与链紧函数

对 $Q_n$ 中任意单调路径 $P : x^{(0)} \lessdot x^{(1)} \lessdot \dots \lessdot x^{(m)}$ 与 $f : Q_n \to \{0,1\}$，定义其**下降数**与**上升数**分别为
$$\operatorname{drops}_P(f) := \bigl|\{r \in \{1,\dots,m\} : f(x^{(r-1)}) = 1 \text{ 且 } f(x^{(r)}) = 0\}\bigr|,$$
$$\operatorname{rises}_P(f) := \bigl|\{r \in \{1,\dots,m\} : f(x^{(r-1)}) = 0 \text{ 且 } f(x^{(r)}) = 1\}\bigr|.$$
沿路径逐项相消即得精确恒等式
$$\operatorname{rises}_P(f) - \operatorname{drops}_P(f) = f(x^{(m)}) - f(x^{(0)}).$$
记 $d(f) := \max_C \operatorname{drops}_C(f)$，其中 $C$ 取遍 $0^n$ 到 $1^n$ 的全部 $n!$ 条极大单调链。Morizumi（2008/2009）证明任意布尔公式计算 $f$ 至少需要 $d(f)$ 个 $\neg$ 门（公式反演复杂度 $I_F(f) = d(f)$），而 Markov（1958）证明 DAG 电路反演复杂度为 $I_C(f) = \lceil \log_2(d(f)+1) \rceil$。

**定义 1.1（链紧函数）**：若对 $0^n$ 到 $1^n$ 的**每一条**极大单调链 $C$ 均有 $\operatorname{drops}_C(f) = d(f)$，则称 $f$ 为**链紧函数**（chain-tight Boolean function）。

全体对称布尔函数、全体单调函数（$d=0$）、全体反单调函数与下边界函数 $(\partial^- M) \land \neg M$（$d=1$）以及链紧函数与非平凡单调函数的块复合均属于链紧函数类。

---

## 2. 定理 1：超立方体双下影连通性定理

本节证明纯组合引理，它是后续分析公式或门与与门在等势层上势分解的核心工具。对应 Lean 4 模块 `NegationTightFormulas/DoubleShadow.lean`（定理 `geodesic_shadow_to_maximal`、`double_shadow_diameter_le_two_n`、`double_shadow_connected`）。

**定理 1（双下影连通性）**：设 $A, B \subseteq Q_n$ 为上集，满足 $B \ne \varnothing$，$0^n \notin B$，且 $\partial_2^- B \subseteq A$。则诱导子图 $Q_n[A \setminus B]$ 连通，且直径不超过 $2n$。

**证明**：令 $S := A \setminus B$。由于 $B$ 是非空上集且 $0^n \notin B$，必有 $1^n \in B$，且 $\overline{B} = Q_n \setminus B$ 非空；此外 $\overline{B}$ 的每个极大元 $m$ 均满足 $m \ne 1^n$，从而对任意 $p \notin m$ 均有 $m \cup \{p\} \in B$，故 $m \in \partial^- B \setminus B \subseteq \partial_2^- B \setminus B \subseteq S$。

**第一步（归约到 $\overline{B}$ 的极大元）**：任取 $u, v \in S$。因为 $u, v \in \overline{B}$ 且 $Q_n$ 有限，存在 $\overline{B}$ 的极大元 $u^*, v^*$ 使得 $u \le u^*$ 且 $v \le v^*$。沿 $u$ 到 $u^*$ 的任意单调链，每个顶点 $w$ 满足 $u \le w \le u^*$。由 $A$ 是上集且 $u \in A$ 得 $w \in A$；由 $B$ 是上集且 $u^* \notin B$ 得 $w \notin B$。于是整条长为 $|u^*| - |u|$ 的链完全落在 $S$ 内。同理，$v$ 在 $S$ 内经长为 $|v^*| - |v|$ 的路径连向 $v^*$。

**第二步（$\partial^- B \setminus B$ 到 $v^*$ 的测地路径）**：我们对距离 $d_H(x, v^*)$ 作强归纳，证明每个 $x \in \partial^- B \setminus B$ 在 $S$ 内存在连向 $v^*$ 且长度**恰好等于** $d_H(x, v^*)$ 的路径。

- 归纳基础：$d_H(x, v^*) = 0$ 时 $x = v^*$，平凡路径长度为 $0$。
- 归纳步：设 $x \in \partial^- B \setminus B$ 且 $x \ne v^*$。
  - **情形 1**：存在 $i \in v^* \setminus x$ 使得 $x' := x \cup \{i\} \notin B$。因为 $x \in \partial^- B$ 且 $\partial^- B$ 显然也是上集，故 $x' \in \partial^- B \setminus B \subseteq S$。边 $x \sim x'$ 落在 $S$ 中，且 $d_H(x', v^*) = d_H(x, v^*) - 1$，由归纳假设即得。
  - **情形 2**：对一切 $i \in v^* \setminus x$ 均有 $x \cup \{i\} \in B$。
    首先，$v^* \setminus x \ne \varnothing$：否则 $v^* \le x \in \overline{B}$，由 $v^*$ 在 $\overline{B}$ 中的极大性必有 $x = v^*$，矛盾。
    其次，$x \setminus v^* \ne \varnothing$：否则 $x \subsetneq v^*$，任取 $i \in v^* \setminus x$ 有 $x \cup \{i\} \le v^* \in \overline{B}$，与 $x \cup \{i\} \in B$ 矛盾。
    任取 $i \in v^* \setminus x$ 与 $j \in x \setminus v^*$（从而 $i \ne j$），令 $b := x \cup \{i\} \in B$，$y := x \setminus \{j\}$，$z := (x \setminus \{j\}) \cup \{i\}$。
    注意 $y \le b$ 且 $|b| - |y| = 2$，故 $y \in \partial_2^- B \subseteq A$；又 $y \le x \notin B$，故 $y \notin B$，因此 $y \in S$。分两个子情形：
    - **子情形 2a（$z \notin B$）**：由于 $z = b \setminus \{j\} \le b \in B$ 且 $|b| - |z| = 1$，故 $z \in \partial^- B \setminus B \subseteq S$。两步路径 $x \sim y \sim z$ 完全落在 $S$ 内，且 $d_H(z, v^*) = d_H(x, v^*) - 2$，由归纳假设得长 $d_H(x, v^*)$ 的测地路径。
    - **子情形 2b（$z \in B$）**：由于 $y = z \setminus \{i\} \le z \in B$ 且 $|z| - |y| = 1$ 且 $y \notin B$，故 $y \in \partial^- B \setminus B \subseteq S$。一步路径 $x \sim y$ 落在 $S$ 内，且 $d_H(y, v^*) = d_H(x, v^*) - 1$，由归纳假设即得。

**第三步（直径上界）**：因为 $u^* \in \partial^- B \setminus B$，将 $u \to u^* \to v^* \to v$ 拼接得 $S$ 内路径，其长度为
$$(|u^*| - |u|) + d_H(u^*, v^*) + (|v^*| - |v|) = 2|u^* \cup v^*| - |u| - |v| \le 2n.$$
故 $Q_n[A \setminus B]$ 连通且直径不超过 $2n$。$\blacksquare$

**注记（距离 2 的紧性）**：条件 $\partial_2^- B \subseteq A$ 不能减弱为单下影 $\partial^- B \subseteq A$。在 $Q_4$ 全部 $168 \times 168$ 对上集中，满足 $\partial^- B \subseteq A$ 的 822 对有效上集中有 225 对导致 $Q_4[A \setminus B]$ 不连通；而满足 $\partial_2^- B \subseteq A$ 的 201 对有效上集 100% 连通（`verify.py` 复验）。

---

## 3. 定理 2：链紧函数的规范单调链双射与最小反相公式精确规模

本节证明全文主定理，对应 Lean 4 模块 `NegationTightFormulas/Formulas.lean` 与 `NegationTightFormulas/ChainTight.lean`。

**定理 2（链紧函数精确分解）**：设 $f : Q_n \to \{0,1\}$，$k = d(f)$。
1. **（结构双射）** $f$ 是满足 $d(f) = k$ 的链紧函数，当且仅当存在单调函数链
   $$1 \ge \rho_0 \ge \delta_1 \ge \rho_1 \ge \dots \ge \delta_k \ge \rho_k \ge 0$$
   其中每个 $\delta_i$（$1 \le i \le k$）非常量，满足严格下影条件 $\partial^- \delta_i \le \rho_{i-1}$ 与 $\partial^- \rho_i \le \delta_i$（$1 \le i \le k$），且
   $$f = \bigvee_{j=0}^{k-1} (\rho_j \land \neg \delta_{j+1}) \lor \rho_k.$$
   进一步，该单调链 $(\rho_0(f), \delta_1(f), \dots, \delta_k(f), \rho_k(f))$ 由 $f$ 唯一确定。
2. **（最小反相公式精确规模恒等式）** 对任意链紧函数 $f : Q_n \to \{0,1\}$（$k = d(f)$），无论公式内部反相门嵌套深度与树拓扑如何，均有
   $$L^{(d(f))}(f) = \sum_{j=0}^{k} L_m^*(\rho_j(f)) + \sum_{i=1}^{k} L_m^*(\delta_i(f)).$$
   等号可由反相嵌套深度为 $1$（平行反相）的公式取到。

### 证明

**引理 2.1（下降数上界与链紧遗传性，对应 `drops_le_negCount`）**：对任意公式 $H$ 及 $0^n$ 到 $1^n$ 的任意极大链 $C$，均有 $\operatorname{drops}_C(H) \le \operatorname{neg}(H)$。

*证明*：对 $H$ 的结构归纳。若 $H$ 为变量叶 $x_i$ 或常量，则 $\operatorname{drops}_C(H) = 0 = \operatorname{neg}(H)$。若 $H = H_1 \lor H_2$ 或 $H_1 \land H_2$，则 $H$ 在边 $u \lessdot v$ 上发生 $1 \to 0$ 下降时，$H_1$ 或 $H_2$ 至少有一个在 $u \lessdot v$ 上发生 $1 \to 0$ 下降，从而 $\operatorname{drops}_C(H) \le \operatorname{drops}_C(H_1) + \operatorname{drops}_C(H_2) \le \operatorname{neg}(H_1) + \operatorname{neg}(H_2) = \operatorname{neg}(H)$。若 $H = \neg G$，则由伸缩恒等式
$$\operatorname{drops}_C(\neg G) = \operatorname{rises}_C(G) = \operatorname{drops}_C(G) + G(1^n) - G(0^n) \le \operatorname{drops}_C(G) + 1 \le \operatorname{neg}(G) + 1 = \operatorname{neg}(H). \quad \square$$

由引理 2.1 立即推得：若公式 $F$ 计算链紧函数 $f$ 且 $\operatorname{neg}(F) = d(f)$，则 $F$ 的**每一个**子公式 $H$ 均为链紧函数且对所有极大链 $C$ 满足 $\operatorname{drops}_C(H) = \operatorname{neg}(H)$；在每个二元门 $H = H_1 \operatorname{op} H_2$ 处必有 $\operatorname{drops}_C(H) = \operatorname{drops}_C(H_1) + \operatorname{drops}_C(H_2)$（两子公式的下降边不相交）；在每个反相门 $H = \neg G$ 处必有 $G(0^n) = 0$ 且 $G(1^n) = 1$。

**第 (1) 部分证明（势函数与双射，对应 `strict_shadow_delta_rho`、`strict_shadow_rho_delta`、`chainTight_eval_eq_canonAlt`、`strictShadowChain_chainTight`）**：

*必要性与唯一性*：设 $f$ 链紧且 $d(f) = k$。对任意顶点 $v \in Q_n$，任取 $0^n$ 到 $v$ 的两条单调路径 $P_1, P_2$ 以及 $v$ 到 $1^n$ 的一条单调路径 $Q$。由于 $P_1 + Q$ 与 $P_2 + Q$ 均为极大链，
$$\operatorname{drops}_{P_1}(f) + \operatorname{drops}_Q(f) = k = \operatorname{drops}_{P_2}(f) + \operatorname{drops}_Q(f) \implies \operatorname{drops}_{P_1}(f) = \operatorname{drops}_{P_2}(f).$$
因此**下降势函数** $\varphi_f(v) := \operatorname{drops}_P(f) \in \{0, \dots, k\}$ 良定义，满足 $\varphi_f(0^n) = 0$，$\varphi_f(1^n) = k$，且对每条边 $u \lessdot v$ 有 $\varphi_f(v) - \varphi_f(u) = \mathbf{1}[f(u) = 1 \land f(v) = 0]$。

令 $\delta_i(f)(x) := \mathbf{1}[\varphi_f(x) \ge i]$（$1 \le i \le k$）以及
$$\rho_j(f)(x) := \mathbf{1}[\varphi_f(x) > j \lor (\varphi_f(x) = j \land f(x) = 1)] \qquad (0 \le j \le k).$$
- **单调性与链序**：因 $\varphi_f$ 沿边单调不减，故 $\delta_i(f)$ 单调。若 $u \lessdot v$ 且 $\varphi_f(u) = \varphi_f(v) = j$，则 $f$ 在 $u \lessdot v$ 上不下降，故 $f(u) \le f(v)$，由此 $\rho_j(f)$ 单调。显然 $1 \ge \rho_0(f) \ge \delta_1(f) \ge \dots \ge \delta_k(f) \ge \rho_k(f) \ge 0$。因 $\varphi_f(0^n) = 0 < i \le k = \varphi_f(1^n)$，每个 $\delta_i(f)$ 非常量。
- **严格下影条件**：若 $\delta_i(f)(b) = 1$（即 $\varphi_f(b) \ge i$）且 $x \lessdot b$，则或者 $\varphi_f(x) \ge i > i-1$（故 $\rho_{i-1}(f)(x) = 1$），或者 $\varphi_f(x) = i-1$ 且 $\varphi_f(b) = i$（于是 $f$ 在 $x \lessdot b$ 上下降，必有 $f(x) = 1$，故 $\rho_{i-1}(f)(x) = 1$）。因此 $\partial^- \delta_i(f) \le \rho_{i-1}(f)$。同理，若 $\rho_i(f)(b) = 1$ 且 $x \lessdot b$：若 $\varphi_f(b) \ge i+1$，则 $\varphi_f(x) \ge i$，故 $\delta_i(f)(x) = 1$；若 $\varphi_f(b) = i$ 且 $f(b) = 1$，则 $f$ 不可能在 $x \lessdot b$ 上下降，故 $\varphi_f(x) = \varphi_f(b) = i$，仍有 $\delta_i(f)(x) = 1$。因此 $\partial^- \rho_i(f) \le \delta_i(f)$。
- **交替表示**：对任意 $x \in Q_n$，设 $\varphi_f(x) = r$，则 $\delta_1(x) = \dots = \delta_r(x) = 1$，$\delta_{r+1}(x) = \dots = \delta_k(x) = 0$，$\rho_0(x) = \dots = \rho_{r-1}(x) = 1$，$\rho_{r+1}(x) = \dots = \rho_k(x) = 0$，于是 $\bigvee_{j=0}^{k-1}(\rho_j \land \neg \delta_{j+1}) \lor \rho_k$ 在 $x$ 处恰等于 $\rho_r(f)(x) = f(x)$。

*充分性与唯一性*：反过来，给定满足严格下影条件的单调链 $1 \ge \rho_0 \ge \delta_1 \ge \dots \ge \delta_k \ge \rho_k \ge 0$（每个 $\delta_i$ 非常量）。沿任意极大链 $C : x^{(0)} \lessdot \dots \lessdot x^{(n)}$，记 $a_i \in \{1,\dots,n\}$ 为 $\delta_i$ 从 $0$ 翻为 $1$ 的唯一位置，$b_j \in \{0,\dots,n+1\}$ 为 $\rho_j$ 从 $0$ 翻为 $1$ 的位置（常量 $1$ 取 $0$，常量 $0$ 取 $n+1$）。严格下影条件保证 $0 \le b_0 < a_1 < b_1 < \dots < a_k < b_k \le n+1$。因此 $f$ 沿 $C$ 在下标 $a_1, \dots, a_k$ 处恰好发生 $k$ 次 $1 \to 0$ 下降，从而 $f$ 链紧且 $d(f) = k$；同时对任意 $x$ 有 $\varphi_f(x) = |\{i : \delta_i(x) = 1\}|$，故 $\delta_i$ 与 $\rho_j$ 由 $f$ 唯一恢复。$\square$

**第 (2) 部分证明（精确公式规模恒等式，对应 `chainTight_upper_bound`、`chainTight_formula_leafSize_ge`、`chainTight_negBudget_formulaSize_eq`）**：

*上界*：对每个非常量 $\rho_j(f)$ 与 $\delta_i(f)$ 分别取最优单调公式，代入交替表示 $f = \bigvee_{j=0}^{k-1}(\rho_j(f) \land \neg \delta_{j+1}(f)) \lor \rho_k(f)$ 并消去常量合取/析取项（如 $1 \land \neg \delta_1 = \neg \delta_1$、省略 $\lor 0$）。所得公式恰用 $k = d(f)$ 个深度为 $1$ 的平行 $\neg$ 门，叶数为 $\sum_{j=0}^k L_m^*(\rho_j(f)) + \sum_{i=1}^k L_m^*(\delta_i(f))$。

*下界*：对任意链紧公式 $H$（令 $k = \operatorname{neg}(H) = d(H)$），定义规范单调代价不变量
$$\Phi(H) := \sum_{j=0}^{k} L_m^*(\rho_j(H)) + \sum_{i=1}^{k} L_m^*(\delta_i(H)).$$
我们对 $H$ 作结构归纳，证明 $L(H) \ge \Phi(H)$：

1. **基础步（$H = x_i$ 或常量 $0, 1$，$k = 0$）**：此时 $\rho_0(H) = H$，故 $\Phi(H) = L_m^*(H) = L(H)$。
2. **反相步（$H = \neg G$，$k = \operatorname{neg}(G) + 1 \ge 1$，对应 `canonCost_not`）**：由引理 2.1，$G$ 链紧且 $\operatorname{neg}(G) = k - 1$，$G(0^n) = 0$，$G(1^n) = 1$。对任意 $v \in Q_n$ 及 $0^n$ 到 $v$ 的单调路径 $P$，
   $$\varphi_H(v) = \operatorname{drops}_P(\neg G) = \operatorname{rises}_P(G) = \operatorname{drops}_P(G) + G(v) - G(0^n) = \varphi_G(v) + G(v).$$
   逐点核对示性定义立得**精确移位恒等式**：
   - 对所有 $1 \le i \le k$，$\delta_i(H)(v) = \mathbf{1}[\varphi_G(v) + G(v) \ge i] = \rho_{i-1}(G)(v)$；
   - $\rho_0(H) \equiv 1$ 且 $\rho_k(H) \equiv 0$；
   - 对所有 $1 \le j \le k-1$，$\rho_j(H)(v) = \mathbf{1}[\varphi_G(v) \ge j] = \delta_j(G)(v)$。
   因为 $L_m^*(1) = L_m^*(0) = 0$，故 $\Phi(H) = \Phi(G) \le L(G) = L(H)$。
3. **析取步（$H = H_1 \lor H_2$，$k_1 = \operatorname{neg}(H_1), k_2 = \operatorname{neg}(H_2), k = k_1 + k_2$，对应 `level_const_of_potential_add`、`canonCost_or_le`）**：
   由引理 2.1，$H_1, H_2$ 链紧且对所有 $v \in Q_n$ 有 $\varphi_H(v) = \varphi_{H_1}(v) + \varphi_{H_2}(v)$。考察每个等势层 $S_r := \{v \in Q_n : \varphi_H(v) = r\}$（$0 \le r \le k$）：
   - $S_0 = \overline{\delta_1(H)}$ 为包含 $0^n$ 的下集，从而在 $Q_n$ 中连通；$S_k = \delta_k(H)$ 为包含 $1^n$ 的上集，从而在 $Q_n$ 中连通。
   - 对 $1 \le r \le k-1$，$S_r = \delta_r(H) \setminus \delta_{r+1}(H)$。验证双下影条件 $\partial_2^- \delta_{r+1}(H) \subseteq \delta_r(H)$：若 $\varphi_H(b) \ge r + 1$ 且 $x \le b$ 满足 $|b| - |x| \le 2$，则在长为 $2$ 的链 $x \lessdot w \lessdot b$ 上，$H$ 不可能在两条边上**连续**发生 $1 \to 0$ 下降（因 $H(w)$ 不可能同时为 $0$ 与 $1$）。因此 $\varphi_H(b) - \varphi_H(x) \le 1$，从而 $\varphi_H(x) \ge r$，即 $x \in \delta_r(H)$。由**定理 1**，诱导子图 $Q_n[S_r]$ **连通**。
   - 对 $S_r$ 内任意无向边 $u \sim v$，因 $\varphi_{H_1}, \varphi_{H_2}$ 沿有向边单调不减且其和 $\varphi_H(u) = \varphi_H(v) = r$ 为常数，故 $\varphi_{H_1}, \varphi_{H_2}$ 在 $u, v$ 上取值相同。由 $Q_n[S_r]$ 的连通性，存在非负整数 $a_r, b_r$（$a_r + b_r = r$）使得在 $S_r$ 上恒有 $\varphi_{H_1} \equiv a_r$ 且 $\varphi_{H_2} \equiv b_r$。
   - 沿任意极大链，$\varphi_H$ 依次遍历 $0, 1, \dots, k$，故对每个 $r \in \{1,\dots,k\}$ 有 $(a_r - a_{r-1}, b_r - b_{r-1}) \in \{(1,0), (0,1)\}$。由此将 $\{1,\dots,k\}$ 划分为不相交并 $R_1 \sqcup R_2$，其中 $R_1 = \{r_1 < \dots < r_{k_1}\} = \{r : a_r = a_{r-1}+1\}$，$R_2 = \{s_1 < \dots < s_{k_2}\} = \{r : b_r = b_{r-1}+1\}$。
   - 立得 $\delta_i(H_1) = \delta_{r_i}(H)$（$1 \le i \le k_1$）与 $\delta_j(H_2) = \delta_{s_j}(H)$（$1 \le j \le k_2$），从而
     $$\sum_{i=1}^{k} L_m^*(\delta_i(H)) = \sum_{i=1}^{k_1} L_m^*(\delta_i(H_1)) + \sum_{j=1}^{k_2} L_m^*(\delta_j(H_2)).$$
   - 进一步建立**零值传递性**：若 $t \in \{0,\dots,k-1\}$ 且 $t + 1 \in R_1$，任取 $x \in S_t$，沿单调链向上走至首次离开 $S_t$ 进入 $S_{t+1}$ 的边 $u' \lessdot v$。因 $H$ 在 $u' \lessdot v$ 上下降，必有 $H(v) = 0$，从而 $H_2(v) = 0$；又因 $t + 1 \in R_1$，故 $\varphi_{H_2}(x) = b_t = b_{t+1} = \varphi_{H_2}(v)$，即 $H_2$ 在 $x$ 到 $v$ 之间无下降，因此 $H_2(x) \le H_2(v) = 0$。对称地，若 $t + 1 \in R_2$，则在 $S_t$ 上恒有 $H_1 \equiv 0$。
   - 由此逐点验证：对每个 $0 \le a < k_1$（令 $r = r_{a+1} \in R_1$），有 $\rho_a(H_1) \equiv \rho_{r_{a+1}-1}(H)$；对称地对每个 $0 \le b < k_2$ 有 $\rho_b(H_2) \equiv \rho_{s_{b+1}-1}(H)$；而对顶层 $k$ 有 $\rho_k(H) \equiv \rho_{k_1}(H_1) \lor \rho_{k_2}(H_2)$。由于 $\{r_{a+1}-1\} \sqcup \{s_{b+1}-1\} = \{0,\dots,k-1\}$ 且对任意单调函数 $g_1, g_2$ 均有 $L_m^*(g_1 \lor g_2) \le L_m^*(g_1) + L_m^*(g_2)$，得
     $$\Phi(H) \le \Phi(H_1) + \Phi(H_2) \le L(H_1) + L(H_2) = L(H).$$
4. **合取步（$H = H_1 \land H_2$，对应 `canonCost_and_le`）**：第 3 步的精确对偶。由定理 1 同样得划分 $R_1 \sqcup R_2 = \{1,\dots,k\}$ 与 $\delta_i(H_1) = \delta_{r_i}(H)$、$\delta_j(H_2) = \delta_{s_j}(H)$。从 $x \in S_t$（$t \ge 1$）向下走至首次从 $S_{t-1}$ 进入 $S_t$ 的边 $w \lessdot u'$，必有 $H(w) = 1$，故 $H_1(w) = H_2(w) = 1$；若 $t \in R_1$ 则 $H_2 \equiv 1$ 于 $S_t$，若 $t \in R_2$ 则 $H_1 \equiv 1$ 于 $S_t$。由此得 $\rho_a(H_1) \equiv \rho_{r_a}(H)$（$1 \le a \le k_1$）、$\rho_b(H_2) \equiv \rho_{s_b}(H)$（$1 \le b \le k_2$）以及 $\rho_0(H) \equiv \rho_0(H_1) \land \rho_0(H_2)$，同样推出 $\Phi(H) \le \Phi(H_1) + \Phi(H_2) \le L(H)$。$\blacksquare$

---

## 4. 定理 3：全体对称函数、奇偶函数三次方膨胀与块复合

本节对应 Lean 4 模块 `NegationTightFormulas/Khrapchenko.lean` 与 `NegationTightFormulas/SymmetricParity.lean`。

记阈值函数 $T_r^n(x) := \mathbf{1}[|x| \ge r]$（$1 \le r \le n$），精确权重函数 $E_r^n(x) := \mathbf{1}[|x| = r]$，奇偶函数 $\mathrm{XOR}_n(x) := \mathbf{1}[|x| \equiv 1 \pmod 2]$ 与 $\mathrm{XNOR}_n(x) := \mathbf{1}[|x| \equiv 0 \pmod 2]$。

**定理 3（对称函数精确公式与奇偶三次方下界）**：
1. 设 $f : Q_n \to \{0,1\}$ 为对称函数 $f(x) = w(|x|)$，记跃变权重集 $\operatorname{Trans}(f) := \{r \in \{1,\dots,n\} : w(r-1) \ne w(r)\}$。则 $f$ 链紧且
   $$L^{(d(f))}(f) = \sum_{r \in \operatorname{Trans}(f)} L_m(T_r^n).$$
   特别地，对 $1 \le r < n$ 有 $L^{(1)}(E_r^n) = L_m(T_r^n) + L_m(T_{r+1}^n)$。
2. 对 $\mathrm{XOR}_n$（$d = \lfloor n/2 \rfloor$）与 $\mathrm{XNOR}_n$（$d = \lceil n/2 \rceil$），有
   $$L^{(\lfloor n/2 \rfloor)}(\mathrm{XOR}_n) = L^{(\lceil n/2 \rceil)}(\mathrm{XNOR}_n) = \sum_{r=1}^{n} L_m(T_r^n) \ge \binom{n+2}{3} = \frac{n(n+1)(n+2)}{6}.$$
   进一步结合 Radhakrishnan（1997）关于单调阈值公式的下界 $L_m(T_k^n) \ge \lfloor k/2 \rfloor n \log_2(n/(k-1))$（$2 \le k \le n/2$），可得渐近加强下界
   $$L^{(\lfloor n/2 \rfloor)}(\mathrm{XOR}_n) \ge \frac{2\ln 2 + 1}{16\ln 2} n^3 - O(n^2 \log n) \approx 0.215168\,n^3.$$
   对比无反相限制的公式规模 $L(\mathrm{XOR}_n) \le \frac{9}{8}n^2$（$n = 2^m$ 时 $L(\mathrm{XOR}_n) = n^2$），在 Morizumi 最小反相阈值处强制产生无条件的 $\Omega(n)$ 倍多项式膨胀（至少 $\frac{4}{27}n$ 倍）。
3. 设 $g : Q_m \to \{0,1\}$ 为链紧函数（$d(g) = k$），$M_1, \dots, M_m$ 为定义在不相交变量块上的非常量单调函数，则块复合 $f = g \diamond (M_1, \dots, M_m)$ 链紧且 $d(f) = k$，并满足
   $$L^{(k)}(f) = \sum_{j=0}^{k} L_m^*(\rho_j(g) \diamond \vec{M}) + \sum_{i=1}^{k} L_m^*(\delta_i(g) \diamond \vec{M}).$$

### 证明

**(1)** 因 $f(x) = w(|x|)$ 仅依赖权重 $|x|$，沿任意极大链 $C$，其下降边恰好发生在权重 $D(f) = \{r : w(r-1) = 1, w(r) = 0\}$，上升边发生在 $U(f) = \{r : w(r-1) = 0, w(r) = 1\}$。故 $f$ 链紧且 $\varphi_f(x)$ 等于权重 $0$ 到 $|x|$ 中的下降总数。非常量的 $\delta_i(f)$ 与 $\{T_r^n : r \in D(f)\}$ 一一对应，非常量的 $\rho_j(f)$ 与 $\{T_r^n : r \in U(f)\}$ 一一对应，而 $D(f) \sqcup U(f) = \operatorname{Trans}(f)$。应用定理 2 即得（对应 `symmetric_chainTight`、`symmetric_negBudget_formulaSize_eq`、`exactWeight_negBudget_formulaSize_eq`）。

**(2)** 对 $\mathrm{XOR}_n$ 与 $\mathrm{XNOR}_n$，均有 $\operatorname{Trans}(f) = \{1, \dots, n\}$，且下降数分别为 $\lfloor n/2 \rfloor$ 与 $\lceil n/2 \rceil$（对应 `parity_negBudget_formulaSize_eq`、`xnor_negBudget_formulaSize_eq`）。由 Khrapchenko 定理（`Khrapchenko.lean` 中纯自然数交叉相乘形式 `khrapchenko_mono_formula` 及推论 `khrapchenko_threshold_mono`），取 $A = \{x : |x| = r\}$ 与 $B = \{y : |y| = r - 1\}$，跨边数 $|E(A,B)| = r\binom{n}{r}$，故
$$L_m(T_r^n) \ge \frac{|E(A,B)|^2}{|A|\cdot|B|} = \frac{r^2 \binom{n}{r}^2}{\binom{n}{r}\binom{n}{r-1}} = r(n - r + 1).$$
对 $r = 1$ 到 $n$ 求和得 $\sum_{r=1}^n r(n - r + 1) = \frac{n(n+1)(n+2)}{6}$（对应 `parity_negBudget_cubic_lower`、`xnor_negBudget_cubic_lower`）。利用对称性 $L_m(T_k^n) = L_m(T_{n+1-k}^n)$ 与 Radhakrishnan（1997）下界，其黎曼和收敛到 $n^3 \int_0^{1/2} x \log_2(1/x)\,dx = \frac{2\ln 2 + 1}{16\ln 2} n^3$，离散误差为 $O(n^2 \log n)$。

**(3)** 沿乘积超立方体的任意极大链，每一步仅翻转某一个块 $j$ 中的一个变量，因各块变量不相交且每个 $M_j$ 单调非常量（$M_j(0) = 0, M_j(1) = 1$），该链在映射 $x \mapsto (M_1(x^{(1)}), \dots, M_m(x^{(m)}))$ 下的像（去重后）恰好构成 $Q_m$ 的一条极大链，且下降次数与原链完全一致。于是 $\varphi_f(x) = \varphi_g(M_1(x^{(1)}), \dots, M_m(x^{(m)}))$，由此 $\delta_i(f) = \delta_i(g) \diamond \vec{M}$、$\rho_j(f) = \rho_j(g) \diamond \vec{M}$。应用定理 2 即证。$\blacksquare$

**注记（[P3-P1] 块复合的 Lean 形式化等价性）**：在 `NegationTightFormulas/SymmetricParity.lean` 中，`blockComp`、`blockComp_chainTight` 与 `blockComp_negBudget_formulaSize_eq` 按 $m$ 个等长块 `Vert (m * b)` 进行形式化。这一形式化与任意块长 $(b_1, \dots, b_m)$ 的一般不相交变量块完全等价：令 $b := \max_j b_j$，对每个长度不足 $b$ 的块补入 $b - b_j$ 个哑元（dummy variables），既不改变各 $M_j$ 的单调性与端值条件 $M_j(0^b)=0, M_j(1^b)=1$，也不改变任意限制反相预算下的公式最小叶数（哑元不会降低最优公式规模，因可将其替换为常量 $0$ 而不增加叶数与反相门数）。

---

## 5. 定理 4：单反相门有向无环电路的精确复杂度

本节在 §1.3 约定的二元门规模 $C^{(1)}(f)$（计 $\{\land, \lor\}$ 门数，不计 $\neg$ 门）下，刻画所有 $d(f) = 1$ 的链紧函数的单反相门 DAG 电路复杂度，并给出 $C^{(1)}(\mathrm{XOR}_3) \ge 7 > 6 = C_{U_2}(\mathrm{XOR}_3)$ 的完整组合证明。对应 Lean 4 模块 `NegationTightFormulas/OneNegCircuit.lean`。

**定理 4（单反相门 DAG 电路刻画）**：设 $f : Q_n \to \{0,1\}$ 是满足 $d(f) = 1$（从而电路反演复杂度 $I_C(f) = 1$）的链紧函数，其规范单调链为 $1 \ge \rho_0(f) \ge \delta_1(f) \ge \rho_1(f) \ge 0$。
1. 在计算 $f$ 的**任意**单反相门 DAG 电路 $\mathcal{C}$ 中，唯一 $\neg$ 门的输入线必恒等于 $\delta_1(f)$；且将该 $\neg$ 门的输出线 $z = \neg \delta_1(f)$ 替换为常量 $1$（或 $0$）所得单调电路必分别恒等于 $\rho_0(f)$（或 $\rho_1(f)$）。
2. 若 $f(0^n) = 1, f(1^n) = 0$，则 $C^{(1)}(f) = C_m(\delta_1(f))$；若 $f(0^n) = 0, f(1^n) = 0$，则 $C^{(1)}(f) = C_m(\rho_0(f), \delta_1(f)) + 1$；若 $f(0^n) = 1, f(1^n) = 1$，则 $C^{(1)}(f) = C_m(\delta_1(f), \rho_1(f)) + 1$。
3. 若 $f(0^n) = 0, f(1^n) = 1$，则
   $$C^{(1)}(f) \ge \min\bigl(C_m(\rho_0(f), \delta_1(f)),\, C_m(\rho_1(f), \delta_1(f))\bigr) + 2.$$
   特别地，对三元奇偶函数 $\mathrm{XOR}_3$，有 $C^{(1)}(\mathrm{XOR}_3) \ge 7 > 6 = C_{U_2}(\mathrm{XOR}_3)$。

### 证明

**(1)（对应 `one_not_unique_negated_input`）**：任意单反相门 DAG 电路 $\mathcal{C}$ 均可写为 $f(x) = M(x, \neg G(x))$，其中 $G$ 是单调函数（唯一 $\neg$ 门的输入线不经过任何 $\neg$ 门），$M(x, z)$ 关于 $(x, z)$ 单调。沿任意极大链 $C$，$f$ 恰好在 $\delta_1(f)$ 从 $0$ 翻为 $1$ 的唯一边界边 $u \lessdot v$ 上发生 $1 \to 0$ 下降。由于 $M(x, z)$ 单调，$M(u, \neg G(u)) = 1 > 0 = M(v, \neg G(v))$ 必导致 $\neg G(u) = 1$ 且 $\neg G(v) = 0$，即 $G(u) = 0, G(v) = 1$。从而单调函数 $G$ 在每条极大链上与 $\delta_1(f)$ 具有完全相同的翻转边，故 $G \equiv \delta_1(f)$。
考察 $M(x, 1)$：当 $\delta_1(f)(x) = 0$ 时，$M(x, 1) = M(x, \neg \delta_1(f)(x)) = f(x) = \rho_0(f)(x)$；当 $\delta_1(f)(x) = 1$ 时，沿任意向下路径到达边界边 $u \lessdot v$（满足 $u \le x, \delta_1(f)(u) = 0, \delta_1(f)(v) = 1$），因 $f$ 在此边下降必有 $f(u) = 1$，由单调性 $M(x, 1) \ge M(u, 1) = f(u) = 1 = \rho_0(f)(x)$。故 $M(x, 1) \equiv \rho_0(f)$。对称地，$M(x, 0) \equiv \rho_1(f)$。

**(2)（对应 `one_not_circuit_exact_pure_neg`、`one_not_circuit_exact_zero_zero`、`one_not_circuit_exact_one_one`）**：
- 若 $f(0^n) = 1, f(1^n) = 0$，则 $\rho_0 \equiv 1, \rho_1 \equiv 0$，故 $f = \neg \delta_1(f)$。上界显然只需计算 $\delta_1(f)$ 再接一个 $\neg$ 门（二元门数 $C_m(\delta_1(f))$）；下界由 (1) 知电路必须先单调计算 $\delta_1(f)$，故二元门数至少为 $C_m(\delta_1(f))$。
- 若 $f(0^n) = 0, f(1^n) = 0$，则 $\rho_1 \equiv 0$ 而 $\rho_0$ 非常量，$f = \rho_0 \land \neg \delta_1$。上界：用 $C_m(\rho_0, \delta_1)$ 个二元门同时计算 $(\rho_0, \delta_1)$，取反 $\delta_1$ 后再加 $1$ 个 $\land$ 门，共 $C_m(\rho_0, \delta_1) + 1$ 个二元门。下界：在任意计算 $f$ 的单反相门电路 $\mathcal{C}$ 中，反相输出线 $z = \neg \delta_1$ 不可能直接作为电路输出（因 $z(0^n) = 1 \ne 0 = f(0^n)$），且若 $z$ 未被任何二元门使用则 $f$ 单调，与 $d(f)=1$ 矛盾。因此 $z$ 至少馈入一个二元门 $g$。将 $z$ 替换为常量 $1$ 并做常量传播（`compileSubst`：$u \land 1 \mapsto u, u \lor 1 \mapsto 1$），不会改变 $\delta_1$ 之前的单调子电路，使电路输出变为 $M(x, 1) = \rho_0(f)$，且至少消去二元门 $g$，得到同时计算 $(\rho_0, \delta_1)$ 的单调电路，其二元门数不超过 $\operatorname{binSize}(\mathcal{C}) - 1$。故 $C^{(1)}(f) \ge C_m(\rho_0, \delta_1) + 1$。
- 若 $f(0^n) = 1, f(1^n) = 1$，完全对偶（将 $z$ 替换为常量 $0$ 消去至少 $1$ 个二元门），得 $C^{(1)}(f) = C_m(\delta_1, \rho_1) + 1$。

**(3)（对应 `one_not_circuit_ge_two_of_zero_one`）**：设 $f(0^n) = 0, f(1^n) = 1$。首先 $z = \neg \delta_1$ 不可能是输出线，也不可能直接馈入输出门 $g_{\mathrm{out}}$：若 $g_{\mathrm{out}} = u \land z$ 则 $f(1^n) \le z(1^n) = 0$ 矛盾；若 $g_{\mathrm{out}} = u \lor z$ 则 $f(0^n) \ge z(0^n) = 1$ 矛盾。取最小电路 $\mathcal{C}$ 中一个有效（通向输出门）且由 $z$ 馈入的二元门 $g_1 \ne g_{\mathrm{out}}$，则 $g_1$ 必馈入某个后续二元门 $g_2 \ne g_1$。
- 若 $g_1 = u \lor z$，将 $z$ 替换为常量 $1$ 经常量传播使 $g_1 \mapsto 1$，不仅消去 $g_1$，而且 $g_1$ 的常量输出 $1$ 进一步消去 $g_2$，同时保持 $\delta_1$ 不变并使输出变为 $\rho_0(f)$，故 $\operatorname{binSize}(\mathcal{C}) - 2 \ge C_m(\rho_0, \delta_1)$。
- 若 $g_1 = u \land z$，将 $z$ 替换为常量 $0$ 使 $g_1 \mapsto 0$，同时消去 $g_1$ 与 $g_2$，保持 $\delta_1$ 不变并使输出变为 $\rho_1(f)$，故 $\operatorname{binSize}(\mathcal{C}) - 2 \ge C_m(\rho_1, \delta_1)$。
合并两情形即得 $C^{(1)}(f) \ge \min(C_m(\rho_0, \delta_1), C_m(\rho_1, \delta_1)) + 2$。

### 推论：$C^{(1)}(\mathrm{XOR}_3) \ge 7$ 的完整证明（[P3-R2] 补齐）

对 $\mathrm{XOR}_3$，有 $d(\mathrm{XOR}_3) = 1$，$\mathrm{XOR}_3(000) = 0$，$\mathrm{XOR}_3(111) = 1$，其规范单调链为 $\rho_0 = T_1^3$，$\delta_1 = T_2^3 = \mathrm{MAJ}_3$，$\rho_1 = T_3^3$。下面给出三步组合下界证明（与 `NegationTightFormulas/OneNegCircuit.lean` 中的三条定理逐一对应）：

1. **$C_m(\mathrm{MAJ}_3) \ge 4$（对应 `OneNegCircuit.lean` 定理 `maj3_monoCircuitSize_ge_four`）**：
   反设存在至多 $3$ 个二元门的单调电路计算 $\mathrm{MAJ}_3$。易检 $0, 1, 2$ 个二元门均不能计算 $\mathrm{MAJ}_3$（$1$ 个门仅依赖至多 $2$ 个变量；$2$ 个门时若输出门为 $\lor$，其两输入必均 $\le \mathrm{MAJ}_3$，而变量 $x_i$ 与常量 $1$ 均不满足 $\le \mathrm{MAJ}_3$，故只能把唯一的先前门与常量 $0$ 或自身相或，退化为 $1$ 个门；输出门为 $\land$ 时对偶）。于是电路恰有 $3$ 个门 $g_0, g_1, g_2$ 且输出为 $g_2$。
   - 若 $g_2 = u \lor v$：两输入必满足 $u, v \le \mathrm{MAJ}_3$，因单变量 $x_i$ 在单位向量 $e_i$ 处取 $1$ 而 $\mathrm{MAJ}_3(e_i) = 0$，故 $u, v$ 只能取自 $\{0, g_0, g_1\}$，从而必有 $\mathrm{MAJ}_3 = g_0 \lor g_1$。特别地 $g_0 \le \mathrm{MAJ}_3$ 且非恒 $0$，而 $g_0$ 只能由变量与常量构成，故必有 $g_0 = x_p \land x_q$（$p \ne q$）。设第三个变量为 $r$，则 $g_1$ 须满足 $g_1 \le \mathrm{MAJ}_3$ 且在双一向量 $e_p + e_r$ 与 $e_q + e_r$ 上均取 $1$。考察 $g_1$ 的门类型：若 $g_1 = a \lor b$，则 $a, b \le \mathrm{MAJ}_3$，但可用线 $\{0, 1, x_1, x_2, x_3, g_0\}$ 中满足 $\le \mathrm{MAJ}_3$ 的仅有 $0$ 与 $g_0 = x_p \land x_q$，二者在 $e_p + e_r$ 上均为 $0$，矛盾；若 $g_1 = a \land b$，则可用线中在 $e_p + e_r$ 与 $e_q + e_r$ 上均取 $1$ 的仅有常量 $1$ 与 $x_r$，而二者在 $e_r$ 上亦取 $1$，导出 $g_1(e_r) = 1 > 0 = \mathrm{MAJ}_3(e_r)$，矛盾。
   - 若 $g_2 = u \land v$：完全对偶（$g_0 = x_p \lor x_q$，考察 $g_1$ 在 $e_p, e_q$ 与 $e_p + e_q$ 上的取值导出矛盾）。
   由此 $C_m(\mathrm{MAJ}_3) \ge 4$（上界 $4$ 由 $(x_1 \lor x_2) \land x_3 \lor (x_1 \land x_2)$ 达到）。

2. **$C_m(T_1^3, \mathrm{MAJ}_3) = 5$（下界对应 `OneNegCircuit.lean` 定理 `pair_t1_maj3_ge_five`）**：
   设单调双输出电路 $\mathcal{P}$ 同时计算 $(T_1^3, \mathrm{MAJ}_3)$。因 $T_1^3$ 非常量且非单变量，其输出线必为某个二元门 $g_{k_1}$。在 $\mathcal{P}$ 中将门 $g_{k_1}$ 的输出替换为常量 $1$ 并做常量传播（`compileSubst(..., true)`），至少消去门 $g_{k_1}$ 本身，使二元门数至少减少 $1$。验证所得单调电路 $\mathcal{M}$ 仍计算 $\mathrm{MAJ}_3$：对所有 $|x| \ge 1$ 有 $T_1^3(x) = 1$，替换前后所有门值不变，故 $\mathcal{M}(x) = \mathrm{MAJ}_3(x)$；对 $x = 000$，由单调性 $\mathcal{M}(000) \le \mathcal{M}(100) = \mathrm{MAJ}_3(100) = 0 = \mathrm{MAJ}_3(000)$。因此 $C_m(T_1^3, \mathrm{MAJ}_3) \ge C_m(\mathrm{MAJ}_3) + 1 \ge 5$。
   上界 $5$ 由显式电路给出：$a = x_1 \lor x_2$，$b = x_1 \land x_2$，$T_1^3 = a \lor x_3$，$c = a \land x_3$，$\mathrm{MAJ}_3 = b \lor c$。故 $C_m(T_1^3, \mathrm{MAJ}_3) = 5$。

3. **$C_m(T_3^3, \mathrm{MAJ}_3) = 5$（下界对应 `OneNegCircuit.lean` 定理 `pair_t3_maj3_ge_five`）**：
   对偶地，在计算 $(T_3^3, \mathrm{MAJ}_3)$ 的单调电路中将 $T_3^3$ 的输出门替换为常量 $0$ 并做常量传播（`compileSubst(..., false)`），至少消去 $1$ 个二元门，且对所有 $|x| \le 2$ 保持 $\mathrm{MAJ}_3$ 值不变，对 $x = 111$ 由单调性 $\mathcal{M}(111) \ge \mathcal{M}(110) = 1$ 仍得 $\mathrm{MAJ}_3(111)$。故 $C_m(T_3^3, \mathrm{MAJ}_3) \ge C_m(\mathrm{MAJ}_3) + 1 \ge 5$；对偶显式电路给出上界 $5$。

4. **合并结论（对应 `OneNegCircuit.lean` 定理 `xor3_one_not_circuit_ge_seven`）**：
   代入定理 4(3) 立得
   $$C^{(1)}(\mathrm{XOR}_3) \ge \min\bigl(C_m(T_1^3, \mathrm{MAJ}_3),\, C_m(T_3^3, \mathrm{MAJ}_3)\bigr) + 2 = 5 + 2 = 7 > 6 = C_{U_2}(\mathrm{XOR}_3).$$
   注：经独立程序 `verify.py` 在全部单反相门 3 变量 DAG 电路上的零截断穷举搜索确认，精确值为 $C^{(1)}(\mathrm{XOR}_3) = 8$（显式 8 二元门见证：先用 6 门算出 $T_1^3, \mathrm{MAJ}_3, T_3^3$，取反 $\mathrm{MAJ}_3$，再以 $(T_1^3 \land \neg \mathrm{MAJ}_3) \lor T_3^3$ 结束），说明解析下界 $7$ 已足以无条件分离 $C^{(1)}(\mathrm{XOR}_3)$ 与无限制电路规模 $C_{U_2}(\mathrm{XOR}_3) = 6$，且与精确值仅差 $1$。$\blacksquare$

---

## 6. Lean 4 形式化与计算验证索引

| 定理 | Lean 4 模块与核心定理名（见 `Audit.lean`） | 独立计算核验（`verify.py`） |
|---|---|---|
| 定理 1（双下影连通性与 $2n$ 直径） | `DoubleShadow.lean`: `geodesic_shadow_to_maximal`, `double_shadow_diameter_le_two_n`, `double_shadow_connected` | $Q_2, Q_3, Q_4$ 全部上集对穷举（$Q_4$ 单下影 225/822 不连通，双下影 0/201 不连通） |
| 定理 2（链紧双射与精确公式规模） | `Formulas.lean`, `ChainTight.lean`: `drops_le_negCount`, `chainTight_eval_eq_canonAlt`, `strictShadowChain_chainTight`, `chainTight_negBudget_formulaSize_eq` | $n \le 4$ 全部 2062 个非常量链紧函数双射计数与 $n=2,3$ 及 $n=4$ 对称/链紧精确规模核验 |
| 定理 3（对称函数、$\mathrm{XOR}_n$ 三次方下界与块复合） | `Khrapchenko.lean`, `SymmetricParity.lean`: `khrapchenko_threshold_mono`, `symmetric_negBudget_formulaSize_eq`, `parity_negBudget_cubic_lower`, `blockComp_negBudget_formulaSize_eq` | $n=2,3,4$ 全部对称函数、$L^{(2)}(\mathrm{XOR}_4)=24$ vs $L^{(3)}(\mathrm{XOR}_4)=16$、Khrapchenko 与 Radhakrishnan 常数 |
| 定理 4（单反相门 DAG 电路与 $C^{(1)}(\mathrm{XOR}_3)\ge 7$） | `OneNegCircuit.lean`: `one_not_unique_negated_input`, `one_not_circuit_exact_zero_zero`, `one_not_circuit_ge_two_of_zero_one`, `maj3_monoCircuitSize_ge_four`, `pair_t1_maj3_ge_five`, `pair_t3_maj3_ge_five`, `xor3_one_not_circuit_ge_seven` | $n=3$ 全部 55 个 $d=1$ 链紧函数精确 1-NOT 电路规模，$C_m(\mathrm{MAJ}_3)=4$，$C_m(T_1^3,\mathrm{MAJ}_3)=C_m(T_3^3,\mathrm{MAJ}_3)=5$，解析下界 $7$ 与穷举精确值 $8$ 对照 |
