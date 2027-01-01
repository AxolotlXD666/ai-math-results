# 有限域精确仿射划分与 XOR Log-Rank 猜想的定量单步障碍

**摘要.** 对布尔函数 $f : \mathbb{F}_2^n \to \{\pm 1\}$，记傅里叶稀疏度 $s = |\operatorname{supp}(\widehat{f})|$、谱 $L_1$ 范数 $L = \|\widehat{f}\|_1 \le \sqrt{s}$。十余年来，单色仿射子空间最小余维的一般上界始终停留在 $\widetilde{O}(\sqrt{s})$（Tsang–Wong–Xie–Zhang，FOCS 2013；Shpilka–Tal–Volk，ITCS 2014）。本文首先给出超平面限制下谱 $L_1$ 下降的精确恒等式，随后在任意有限域 $F = \mathbb{F}_{2^d}$ 上构造五行精确仿射划分 $V_a = \{(a(v+\lambda), v) : v \in \ker(\operatorname{Tr})\}$（任意非零频率落入 $V_a^\perp$ 的重数严格属于 $\{0, 2\}$），由此构造显式函数族 $f_d$ 与杂交族 $F_{d,2}$，在保持 $\operatorname{codim}_{\min} = d + 1 = O(\log s)$（完整单色仿射划分最大余维分别为 $d+1$ 与 $d+2$）与 $\|\widehat{F_{d,2}}\|_\infty = 1/2$ 的同时，将 Hatami–Hosseini–Lovett–Ostuni（ICALP 2024）的 $O(s^{5/6})$ 折叠障碍定量推进至精确的 $O(\sqrt{s})$ 量级，否决任何对所有布尔函数统一保证单步 $\Delta L = \omega(1)$、$\Delta s = \omega(\sqrt{s})$ 或（通过 $F_{d,2}$）$\|\widehat{f}\|_\infty$ 相对增长 $\omega(1/\sqrt{s})$ 的单步进展引理。全部 13 条代数、真实 Walsh–Fourier 变换桥梁（`abs_fdHat_eq_fdSpecAbs`、`fd_walsh_hyperplane_l1_drop_le_one`）与反例定理已在 Lean 4.37.0-rc1 + Mathlib 中零 `sorry` 形式化并通过公理审计（858 行）。

---

## 1. 引言与主要定理

对布尔函数 $f : \mathbb{F}_2^n \to \{\pm 1\}$，XOR Log-Rank 猜想在多项式因子内等价于问是否总存在余维为 $\operatorname{poly}(\log s(f))$ 的单色仿射子空间。Hatami、Hosseini、Lovett 与 Ostuni（ICALP 2024）曾用不相交仿射子空间 addressing 构造了 $O(s^{5/6})$ 碰撞障碍。本文通过有限域精确覆盖划分将单步碰撞障碍压紧至 $O(\sqrt{s})$。

### 定理 1.1（精确超平面 $L_1$ 下降恒等式）
对任意实值函数 $f : \mathbb{F}_2^n \to \mathbb{R}$ 与任意非零 $\alpha \in \mathbb{F}_2^n$，记 $f_b := f|_{\langle \alpha, x \rangle = b}$（$b \in \{0, 1\}$），则
$$
\frac{\|\widehat{f_0}\|_1 + \|\widehat{f_1}\|_1}{2} = \|\widehat{f}\|_1 - \Delta(\alpha),
\qquad
\Delta(\alpha) := \sum_{\{\beta, \beta \oplus \alpha\}} \min\bigl(|\widehat{f}(\beta)|,\; |\widehat{f}(\beta \oplus \alpha)|\bigr).
$$

**证明.** 限制 $\langle \alpha, x \rangle = 0$（或 $1$）将每个无序频率对 $\{\beta, \beta \oplus \alpha\}$ 合并为 $\widehat{f}(\beta) + \widehat{f}(\beta \oplus \alpha)$（或 $\widehat{f}(\beta) - \widehat{f}(\beta \oplus \alpha)$）。由初等恒等式 $|u + v| + |u - v| = 2(|u| + |v| - \min(|u|, |v|))$（Lean 4：`hyperplane_l1_drop_pointwise`）对所有 $2^{n-1}$ 对求和即得（Lean 4：`hyperplane_l1_drop_sum`）。$\square$

### 定理 1.2（五行有限域精确仿射划分与重数 $\{0, 2\}$ 定理）
设 $F = \mathbb{F}_{2^d}$（$d \ge 1$），$\operatorname{Tr} : F \to \mathbb{F}_2$ 为域迹，取 $\lambda \in F$ 满足 $\operatorname{Tr}(\lambda) = 1$，记 $H := \ker(\operatorname{Tr})$（$\dim_{\mathbb{F}_2} H = d - 1$）。对每个 $a \in F$，定义余维 $d$ 的仿射子空间
$$
V_a := \bigl\{(a(v + \lambda),\; v) : v \in H\bigr\} \subseteq F \times H \cong \mathbb{F}_2^{2d-1}.
$$
则：
1. **精确不交划分**：对任意 $(u, v) \in F \times H$，因 $\operatorname{Tr}(v+\lambda) = 0 + 1 = 1 \ne 0$ 故 $v + \lambda \ne 0$ 可逆，存在唯一的 $a = u(v+\lambda)^{-1} \in F$ 使 $(u, v) \in V_a$（Lean 4：`v_add_lam_ne_zero`、`affine_partition_cover_unique`、`affine_partition_disjoint`）；
2. **非零频率重数 $\in \{0, 2\}$**：以迹配对 $\langle (\xi, \eta), (u, v) \rangle = \operatorname{Tr}(\xi u) + \eta(v)$ 识别对偶空间，则 $(\xi, \eta) \in V_a^\perp$ 当且仅当 $\forall v \in H,\; \operatorname{Tr}(\xi a v) + \eta(v) = 0$。若 $\xi = 0, \eta \ne 0$ 则无解（共 $2^{d-1}-1$ 个频率）；若 $\xi \ne 0$，线性映射 $a \mapsto (v \mapsto \operatorname{Tr}(\xi a v))$ 的核为 $\{0, \xi^{-1}\}$（维数 $1$），由秩-零度定理它是满射故必存在解 $a_1$，全部解恰好是 $\{a_1, a_1 + \xi^{-1}\}$（共 $\binom{2^d}{2}$ 个频率；Lean 4：`perp_solution_pair`）。

---

## 2. 显式反例族 $f_d$ 与 $F_{d,2}$

令数据变量取 $y_a, y^{(a)}_1, y^{(a)}_2 \in \{0, 1\}$，$\mathrm{AND}_2(y_1, y_2) := 1 - 2 y_1 y_2 \in \{\pm 1\}$，定义
$$
f_d(u, v, y) := \sum_{a \in F} \mathbf{1}_{V_a}(u, v)\,(-1)^{y_a},
\qquad
F_{d,2}(u, v, y) := \sum_{a \in F} \mathbf{1}_{V_a}(u, v)\,\mathrm{AND}_2(y^{(a)}_1, y^{(a)}_2).
$$

### 推论 2.1（精确 $O(\sqrt{s})$ 单步超平面障碍）
1. 对 $f_d$：其傅里叶支撑精确分解为 $2^d$ 个两两不相交的块 $\bigsqcup_{a \in F}\{(\gamma, e_a) : \gamma \in V_a^\perp\}$，每个系数绝对值恒为 $2^{-d}$，故 $s(f_d) = 4^d$、$L(f_d) = 2^d = \sqrt{s}$、$\operatorname{codim}_{\min}(f_d) = d + 1$（且存在余维 $d+1$ 的完整单色仿射划分）。对**任意**非零频率 $\alpha = (\alpha_{u,v}, \alpha_y) \ne 0$ 与任意一侧 $b \in \{0, 1\}$：
   - 若 $\alpha_y = 0$，则 $\alpha_{u,v}$ 至多属于 $2$ 个 $V_a^\perp$，且因 $\operatorname{Tr}(\lambda) = 1$ 两块分居超平面两侧（同侧块合半、异侧块全消），故 $L$ 下降 $\le 1$、$s$ 下降 $\le \frac{3}{2}\cdot 2^d$；
   - 若 $\alpha_y \ne 0$，碰撞必满足 $\alpha_y = e_a \oplus e_b$（$a \ne b$），消去 $\eta$ 后至多两个 $\xi$ 解相差 $(a+b)^{-1}$，且对应傅里叶符号乘积之比为 $(-1)^{\operatorname{Tr}(\lambda)} = -1$，故任意一侧恰有一对相消、一对相长，精确得 $\Delta L = 2\cdot 2^{-d} \le 1$、$\Delta s = 3 \le \frac{3}{2}\cdot 2^d$（对一切 $d \ge 1$ 成立）。
2. 对 $F_{d,2}$：利用 $\mathrm{AND}_2(y_1, y_2) = \frac{1}{2} + \frac{1}{2}(-1)^{y_1} + \frac{1}{2}(-1)^{y_2} - \frac{1}{2}(-1)^{y_1 \oplus y_2}$，常数项合并为 $\widehat{F_{d,2}}(0) = 1/2$，故 $s = 3\cdot 4^d + 1$、$L = \frac{3}{2}\cdot 2^d + \frac{1}{2}$、$\|\widehat{F_{d,2}}\|_\infty = 1/2$、$\operatorname{codim}_{\min}(F_{d,2}) = d + 1$（完整单色仿射划分最大余维 $d+2$）。对任意非零超平面限制：$\alpha_y = 0$ 时若 $\xi = 0$ 则零碰撞，若 $\xi \ne 0$ 则 $L$ 降 $\frac{3}{2}$、$s$ 降 $\frac{9}{2}\cdot 2^d$；同块 $\alpha = (\beta, c)$ 仅当 $\beta \in V_a^\perp$ 时发生碰撞，由 $\sigma_1\sigma_2\sigma_3 = -1$ 的互补符号 $\tau = \pm 1$ 知内部碰撞与 DC 碰撞必一消一长，故 $L$ 降 $\le 1$（取 $1$ 或 $1/2^d$）、$s$ 降 $\le 2\cdot 2^d + 1 \le \frac{9}{2}\cdot 2^d$、$\|\widehat{F_{d,2}}\|_\infty$ 升 $\le 2^{-d-1}$；跨两块 $\alpha_y$ 时恰至多 2 对异号碰撞，$L$ 降 $\le 2^{-d}$、$s$ 降 $\le 3$；跨 $\ge 3$ 块时零碰撞。

需要指出，该结果否决的是“对一切布尔函数统一保证单步 $\Delta L = \omega(1)$、$\Delta s = \omega(\sqrt{s})$ 或 $\|\widehat{f}\|_\infty$ 相对增长 $\omega(1/\sqrt{s})$ 的进展引理”，并不排除多步摊还或自适应相干策略。

---

## 3. 端到端 Lean 4 形式化与验证

`lean/XorLogrankPartition.lean`（858 行）已在 Lean 4.37.0-rc1 + Mathlib 中形式化全部 13 条审计定理，除 11 条结构与频谱模型定理外，新增真实 Walsh–Fourier 变换桥梁 `abs_fdHat_eq_fdSpecAbs`（证明 $|\widehat{f_d}(\omega)| = \mathrm{fdSpecAbs}(\omega)$）与真实 Walsh 域平均下降定理 `fd_walsh_hyperplane_l1_drop_le_one`，经 `lean/Audit.lean` 审计零 `sorry`、仅依赖 `[propext, Classical.choice, Quot.sound]`。`verify.py`（纯 Python 3 标准库）对 $d = 1$ 至 $6$ 穷举验证有限域划分与重数 $\{0, 2\}$，并构造 $f_1, f_2, f_3, F_{1,2}, F_{2,2}$ 完整真值表与精确 FWHT 穷举验证全部碰撞超平面的双侧下降界。
