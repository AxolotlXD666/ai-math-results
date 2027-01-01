# Wigner 半圆四次扫除-切比雪夫上界（$\mathrm{bs}(f) \le 0.49\deg(f)^2$）与谱 $L_1$ 框架渐近理论底的数值研究

**摘要.** 在配套条目 **M06** 中，单对（$\pm i$）二次扫除-切比雪夫插值结合布尔傅里叶 $L_1$ 粒度界 $\|\widehat{g}\|_1 \le 2^{d-1}$ 证得半二次上界 $\mathrm{bs}(f) \le \frac{1}{2}\deg(f)^2$（$d \ge 128$）。单对扫除在约 $0.496\deg(f)^2$ 处遭遇饱和上限。同时注意到 Eriksson（2026 年 12 月公开工作论文）报告了渐近 $\limsup \mathrm{bs}(f)/d^2 \le 0.49$；本文给出显式解析的 Wigner 半圆四次四元组扫除构造与显式有限次数阈值：
1. **Wigner 半圆四次扫除定理**：在单位圆弧 $[\frac{\pi}{2}-\Delta, \frac{\pi}{2}+\Delta]$（$\Delta = 0.575\text{ rad}$，$\varepsilon = 0.1180$）上按 Wigner 半圆分布 $\rho(u) = \frac{2}{\pi}\sqrt{1-u^2}$ 布置对称复四元组 $\{e^{\pm i\phi_s}, -e^{\pm i\phi_s}\}$，以精确实系数四次扫除因子 $B_s(w) = 1 - \frac{2\cos 2\psi_s}{R_s^2} w^2 + \frac{1}{R_s^4} w^4$ 抵消实轴对数位势，证得对所有 $\deg(f) \ge 398$ 有
   $$
   \mathrm{bs}(f) \le \frac{49}{100}\,\deg(f)^2 = 0.49\,\deg(f)^2
   $$
   （对所有 $d \ge 1$ 有 $\mathrm{bs}(f) \le 0.49 d^2 + 1576$）。
2. **离散 Parseval $L_1/H^\infty$ 范数等价与理论底数值猜想**：利用 $(d+1)$ 次单位根上的离散 Parseval 恒等式证明 $\max_{|z|=1}|P(z)| \le \sum_{j=0}^d |a_j| \le \sqrt{d+1}\max_{|z|=1}|P(z)|$；并报告离散化二维超调和障碍问题的数值求解结果，提出离散 Hamming 网格谱 $L_1$ 松弛渐近理论底位于 $c^*_{L_1} \approx 0.4848$ 附近的数值猜想（注：本文未对该理论底给出连续最优性或可达性证明）。

---

## 1. 引言与为何单对（$\pm i$）扫除止步于 $0.496$

设 $f : \{0,1\}^n \to \{0,1\}$ 为全布尔函数，$b = \mathrm{bs}(f)$，$d = \deg(f)$。经块坍缩与 $S_b$ 对称化后，单变量实多项式 $P(z) = \sum_{j=0}^d c_j M_j(z)$ 满足实轴约束 $P(1)=1$、$P(1-2/b)=-1$、$|P(x_k)|\le 1$（$2 \le k \le b$）以及由布尔傅里叶 $L_1$ 粒度界导出的复单位圆盘界 $|P(z)| \le C(b,d)2^{d-1}$（$|z|\le 1$）。

在配套工作 **M06** 中，全部 $n_c$ 个复节点集中在 $\pm i$ 附近，并用单对二次扫除因子 $(1 + \alpha w^2)$（$\alpha = 3 - 2\sqrt{2}$）抵消其在 $[-1,1]$ 上的对数位势。每单位集中在 $\pm i$ 的复质量在端点 $\theta=0$ 处移出的相位密度为 $\frac{\sqrt{2}}{2} \approx 0.7071$。要使 $c$ 突破 $0.496$，总复质量比例 $\varepsilon = n_c/d$ 必须超过约 $0.114$；然而在单点集中下，复节点自身的对数排斥位势会在 $\theta = \pi/2$ 处过早将增长率 $\min G(\theta)$ 压成负数。将复节点按光滑密度散布在较宽圆弧 $[\frac{\pi}{2}-\Delta, \frac{\pi}{2}+\Delta]$ 上，并以该散布测度的精确四次扫除因子替代单对扫除，即可解除自排斥拥堵。

| 体制 | 常数 $c$ | 适用范围 / 状态 | 复节点支撑弧 | 总复质量 $\varepsilon$ |
| :--- | :--- | :--- | :--- | :--- |
| 纯实多项式壁垒 | $0.58206$ | 实轴精确极限 | 无 | $0$ |
| 单对二次扫除（M06） | $0.50000$ | 严格认证，$d \ge 129$ | $[67^\circ, 113^\circ]$（$\pm i$ 扫除） | $0.1070$ |
| 单对饱和上限 | $\approx 0.496$ | 渐近天花板 | 集中于 $\pm i$ 附近 | $\approx 0.114$ |
| **Wigner 四次扫除（本文）** | **$0.49000$** | **严格认证，$d \ge 398$** | **$[57.05^\circ, 122.95^\circ]$（$\Delta = 0.575$）** | **$0.1180$** |
| Wigner 数值前沿 | $0.48800$ | $d = 2000$ 数值通过 | $[56.5^\circ, 123.5^\circ]$ | $0.1205$ |
| 猜想二维理论底（猜想 4.2） | $\approx 0.4848$ | 有限网格 LP 数值证据 | $[56.41^\circ, 123.59^\circ]$ | $0.12202$ |

---

## 2. 四次对称四元组扫除因子与 Wigner 半圆位势

在单位圆弧 $[\frac{\pi}{2}-\Delta, \frac{\pi}{2}+\Delta]$（$\Delta = 0.575\text{ rad}$，$\varepsilon = 0.1180$）上按 Wigner 半圆密度 $\rho(u) = \frac{2}{\pi}\sqrt{1-u^2}$ 的分位数选取 $K = \lfloor \varepsilon d / 4 \rfloor$ 个角度 $\phi_s = \frac{\pi}{2} + \Delta u_s$，并与其关于实轴、虚轴的镜像组成对称复四元组 $\{e^{\pm i\phi_s}, -e^{\pm i\phi_s}\}$。

记 $w_s = R_s e^{i\psi_s}$（$R_s > 1$）为 $e^{i\phi_s}$ 的外部 Joukowsky 原像，即 $e^{i\phi_s} = \frac{1}{2}(w_s + w_s^{-1})$。定义精确实系数四次扫除因子
$$
B_s(w) := 1 - \frac{2\cos 2\psi_s}{R_s^2}\, w^2 + \frac{1}{R_s^4}\, w^4.
$$

### 引理 2.1（对称四元组无奇点扫除与 Poisson 移出公式）
记 $W_s(z) := (z - e^{i\phi_s})(z - e^{-i\phi_s})(z + e^{i\phi_s})(z + e^{-i\phi_s})$，$z = \frac{1}{2}(w + w^{-1})$（$w \ne 0$），$A_s := R_s^2 + 1$。则：
1. **实系数展开**：$B_s(w) = (1 - w^2/w_s^2)(1 - w^2/\overline{w_s}^2)$ 的系数全为实数，恰为上式；
2. **无奇点因式分解**：$W_s(z) = \frac{R_s^4}{16} B_s(w) B_s(w^{-1})$，特别在单位圆 $w = e^{i\theta}$ 上有 $|B_s(e^{i\theta})|^2 = \frac{16}{R_s^4} W_s(\cos\theta)$；
3. **对称四元组 Poisson 核**：四元组在 $\theta \in [0,\pi]$ 处平均（单节点）移出的相位密度为
   $$
   P_{\mathrm{quad}}(\theta; R_s, \psi_s) = \frac{(R_s^2 - 1)(R_s^2 + 1)}{2}\left(\frac{1}{A_s^2 - 4R_s^2\cos^2(\theta-\psi_s)} + \frac{1}{A_s^2 - 4R_s^2\cos^2(\theta+\psi_s)}\right),
   $$
   在端点 $\theta = 0$ 处化简为 $P_{\mathrm{quad}}(0; R_s, \psi_s) = \frac{(R_s^2-1)(R_s^2+1)}{(R_s^2+1)^2 - 4R_s^2\cos^2\psi_s}$。

**证明.** (1) 由 $w_s^{-2} + \overline{w_s}^{-2} = 2R_s^{-2}\cos 2\psi_s$ 与 $w_s^{-2}\overline{w_s}^{-2} = R_s^{-4}$ 直接展开即得。
(2) 利用 Joukowsky 恒等式 $(\frac{u+u^{-1}}{2})^2 - (\frac{v+v^{-1}}{2})^2 = -\frac{v^2}{4}(1 - u^2/v^2)(1 - u^{-2}/v^2)$ 分别对 $v = w_s$ 与 $v = \overline{w_s}$ 相乘即得 $W_s(z) = \frac{R_s^4}{16} B_s(w)B_s(w^{-1})$；取 $w = e^{i\theta}$ 并利用 $B_s$ 的实系数性质得 $|B_s(e^{i\theta})|^2 = \frac{16}{R_s^4} W_s(\cos\theta)$。
(3) 因子 $1 - e^{2i\theta}/(R_s^2 e^{2i\psi_s})$ 的辐角导数为 $1 - \frac{R_s^4 - 1}{R_s^4 - 2R_s^2\cos(2\theta - 2\psi_s) + 1}$，由 $\cos 2\alpha = 2\cos^2\alpha - 1$ 改写分母为 $A_s^2 - 4R_s^2\cos^2(\theta - \psi_s)$ 并与 $-\psi_s$ 取平均即得。$\square$

### 引理 2.2（Wigner 半圆分布与精确闭式对数位势）
令 $F(t) := \frac{t - \frac{1}{2}\sin 2t}{\pi}$（$t \in [0,\pi]$）。则 $F(0) = 0$、$F(\pi) = 1$、$F'(t) = \frac{2}{\pi}\sin^2 t \ge 0$ 严格递增。作代换 $u = -\cos t \in [-1,1]$ 得密度 $\rho(u) = \frac{2}{\pi}\sqrt{1-u^2}$，其对数位势有精确闭式
$$
\int_{-1}^1 \log|u-v|\,\frac{2}{\pi}\sqrt{1-v^2}\,dv = u^2 - \frac{1}{2} - \log 2 \qquad (\forall u \in [-1,1]).
$$

**证明.** 令 $u = \cos\alpha$、$v = \cos\beta$，将经典切比雪夫傅里叶展开 $\log|\cos\alpha - \cos\beta| = -\log 2 - 2\sum_{n=1}^\infty \frac{\cos(n\alpha)\cos(n\beta)}{n}$ 与 $\frac{2}{\pi}\sin^2\beta\,d\beta = \frac{1-\cos 2\beta}{\pi}\,d\beta$ 在 $[0,\pi]$ 上逐项积分，由余弦系正交性仅 $n=0$ 与 $n=2$ 存活，即得 $-\log 2 + \frac{1}{2}\cos 2\alpha = \cos^2\alpha - \frac{1}{2} - \log 2$。$\square$

---

## 3. 零手工常数全 $d \ge 7000$ 一致解析证明与有限段认证

实节点相位由 $\Psi_{0.49}(\theta) := (m-1)\theta + 2\sum_{s=1}^K \arg(1 - c_{1,s}e^{2i\theta} + c_{2,s}e^{4i\theta}) = (r-1)\pi$ 确定。在 `scripts/prove_049_all_d_iv_strict.py` 中，全部常数均由初等代数不等式推得并在 30 位 `mpmath.iv` 中求值，零手工常数、零数值积分：

### 引理 3.1（$c = 0.49, d \ge 7000$ 的严格解析界）
1. **一行全局 Poisson 上界**：因 $\cos^2 \le 1$，故 $A_s^2 - 4R_s^2\cos^2 \ge (R_s^2-1)^2$，直接得 $P_{\mathrm{quad}}(\theta) \le \frac{R_{\min}^2+1}{R_{\min}^2-1} \le 1.480413$，从而全局导数比 $\Psi'_{0.49}(0)/\Psi'_{0.49}(\theta) \le \mathrm{glob\_ratio\_ub} \le 1.110158$；
2. **$[0, 0.35]$ 代数曲率界**：在 20 个 $\phi$ 分箱上逐箱以 `mpmath.iv` 计算有理恒等式上界，导出 $P_{\mathrm{curv,ub}} \le 1.5099$、$\mathrm{curv}_c \le 0.194621$；
3. **阶梯下包络总变差与单调性离散误差**：对 80 档分位箱的逐箱下包络阶梯函数 $g_{\mathrm{step}}$ 计算精确总变差（相邻阶梯高度差绝对值之和），无须估计原函数箱内振荡；同弧奇异和 $\frac{1}{M}\sum_{j \ne i}\log|u_i - u_j|$ 对每个固定 $M \ge M_{\min}$ 满足误差 $E(M) \le \frac{2\log(4M/\pi)}{M}$，由 $M \ge 3$ 时单调递减性代入 $M = M_{\min} = 412$ 得 $\mathrm{same\_disc\_err} \le 0.030401$。

在 30 位 `mpmath.iv` 中结合精确正弦乘积局部间距、全局无条件间距 $|t_s - t_r| \ge c_{\mathrm{eff,lo}}|s-r|\min(r+s-2,\, 2m-r-s) \ge c_{\mathrm{eff,lo}}|s-r|^2$（通过 $d=7000, n_c=824$ 双反例回归校验：$r=239, s=240$ 处 $686.803959 \in [685.836086, 691.552494]$；$r=6176, s=21$ 处全局下界 $22{,}139{,}307.8 \le b = 24{,}010{,}001$）、$|w|=1.6$ Cauchy 围道桥接（误差 $< 10^{-2000}$）、零松弛 $F^{-1}$ 严格外包、24 子区间显式混合格点（$k_1=1$ 精确无舍入，$3 \le r \le 35$ 固定格点超出位移经 $\mathrm{excess\_fix\_sum}$ 传入，后半区三层拆分 $K_1=10, K_2=80$，逐子区间 $\max\log(u_{0,\mathrm{hi}}/(L_{\mathrm{lb}} - R_{\mathrm{ub}})) \le 7.0840$）以及含 $1/|\ell_0(i)|$ 与 $\mathrm{max\_sum\_ks\_ts\_ub} \le 0.07387$ 的精确调和和预因子（$\mathrm{err}_{5001} \le 0.08073$、$\mathrm{err}_{\mathrm{end,edge}} \le 4.62627$、$\mathrm{disc\_pref\_ub} \le 0.000348$），一致认证对一切 $d \ge 7000$：
- 实节点余量 $L_{\mathrm{lb}} = 1.502496 > 1.502194 = R_{\mathrm{ub}}$（最差正裕度 $+0.000302$）；
- 复节点增长率 $\min G(\theta) \ge +0.002064$，总对数比 $\log(\mathrm{LHS}/\mathrm{RHS}) \ge +0.83$（即 $\mathrm{LHS}/\mathrm{RHS} > 2.29 > 1$）且随 $d$ 严格递增。

配合 `scripts/certify_049_range.py` 对全部 6,602 个有限次数 $398 \le d \le 6999$ 的严格 IEEE-754 误差认证（零失败，`min_log_ratio_lb = +0.000784`、`min_L/R_lb = 1.001162`、`max_eps_d = 1.185e-4`）以及 `scripts/verify_tight_points_iv.py` 对最紧边界 $d = 398, 399, 400, 405$ 的纯 25 位 `mpmath.iv` 交叉复核，即证毕 $\mathrm{bs}(f) \le 0.49\deg(f)^2$（$\forall d \ge 398$）；合并 $1 \le d \le 397$ 的已认证上界得全 $d \ge 1$ 的全局界 $\mathrm{bs}(f) \le 0.49 d^2 + 1576$。

---

## 4. 离散 Parseval $L_1/H^\infty$ 范数等价与谱 $L_1$ 理论底数值猜想

### 命题 4.1（单位圆 $L_1 / H^\infty$ 范数等价）
对任意 $d$ 次复多项式 $P(z) = \sum_{j=0}^d a_j z^j$，有
$$
\max_{|z|=1}|P(z)| \le \sum_{j=0}^d |a_j| \le \sqrt{d+1}\max_{|z|=1}|P(z)|.
$$

**证明.** 左端由三角不等式立得。右端取 $N = d+1$ 与单位根 $\omega_k = e^{2\pi i k/N}$（$k = 0, \dots, d$）。因 $|j-m| < N$，几何级数正交性给出 $\frac{1}{N}\sum_{k=0}^d \omega_k^{j-m} = \mathbf{1}_{j=m}$，从而离散 Parseval 恒等式 $\sum_{j=0}^d |a_j|^2 = \frac{1}{N}\sum_{k=0}^d |P(\omega_k)|^2 \le \max_{|z|=1}|P(z)|^2$，再由柯西–施瓦茨不等式即得右端。$\square$

### 猜想 4.2（离散 Hamming 网格谱 $L_1$ 松弛的渐近理论底）
注：若把离散 Hamming 网格约束 $|P(x_k)| \le 1$ 替换成整个连续区间 $[-1,1]$ 上 $|P(x)| \le 1$，则由 Bernstein–Szegő 不等式已直接强制 $b/d^2 \le 4/\pi^2 + O(d^{-2}) \approx 0.4053$。针对离散 Hamming 网格松弛，我们分别在两组网格上数值求解对应超调和障碍问题
$$
\min_{\sigma \ge 0} \int P_{\mathrm{bal}}(0; z)\,d\sigma(z) \quad \text{s.t.} \quad G\sigma(z) \ge \log R(z) - \log 2 - \log_+|z|
$$
（报告原/对偶可行性、互补松弛与对偶间隙）：
1. 单位圆 150 点网格（`scripts/solve_unit_circle_equilibrium.py`）：支撑弧 $[56.41^\circ, 123.59^\circ]$，$\varepsilon^* = 0.122022$，$\rho^*(0) = 0.912712$，对应 $0.58195\,\rho^*(0)^2 = 0.484790$、$0.58206\,\rho^*(0)^2 = 0.484881$（原松弛 $-1.42\times 10^{-11}$、对偶松弛 $-3.33\times 10^{-16}$、对偶间隙 $7.51\times 10^{-13}$）；
2. 6 半径 240 点环域网格（`scripts/check_2d_and_exact_floor.py`）：全部质量集中于 $r = 1.00$ 的 $[57.50^\circ, 122.50^\circ]$，$\varepsilon^* = 0.122064$，$\rho^*(0) = 0.912680$，对应 $0.58195\,\rho^*(0)^2 = 0.484756$、$0.58206\,\rho^*(0)^2 = 0.484848$（原松弛 $-3.89\times 10^{-10}$、对偶松弛 $-3.33\times 10^{-16}$、对偶间隙 $5.93\times 10^{-11}$）。

这些有限网格数值解为“离散谱 $L_1$ 松弛极限位于 $0.4848$ 附近”提供数值支持，但连续最优性、唯一性与渐近可达性仍为公开问题。

---

## 5. 形式化与认证边界

- **Lean 4.37.0-rc1 + Mathlib（`lean/`）**：审计通过 12 条核心定理（`Balayage049` 全部 10 条 + `mixed_lagrange_refutation` + `poly_disk_bound`），0 `sorry`，0 `native_decide`，仅依赖 `[propext, Classical.choice, Quot.sound]`。需明确说明 `balayage_049_above_spectral_l1_floor` 仅是有理数代理比较 $0.58195 \cdot 0.91271^2 < 0.4848$，并非猜想 4.2 的形式化证明。
- **CI 脚本（`verify.py`）**：纯 Python 3 标准库，验证四次四元组扫除恒等式、离散 Parseval $L_1/H^\infty$ 等价以及 $c = 0.49$ 边界代表次数 $d = 398, 400, 500$。
- **全 $d$ 认证套件（`scripts/`）**：需 `numpy` 与 `mpmath`，完整复现 $398 \le d \le 6999$、$d \ge 7000$ 严格尾部与二维障碍问题数值实验。
