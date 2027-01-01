# 借由傅里叶 $L_1$ 粒度界与二次扫除-切比雪夫插值证明半二次上界 $\mathrm{bs}(f) \le \frac{1}{2}\deg(f)^2$

**摘要.** 对全布尔函数 $f : \{0,1\}^n \to \{0,1\}$，记 $\mathrm{bs}(f)$ 为块敏感度，$\deg(f)$ 为实多项式次数。过去三十二年间，形如 $\mathrm{bs}(f) \le c\,\deg(f)^2$ 的二次上界从 $c = 2$（Nisan–Szegedy，1994）推进至 $c = 1$（Tal，2013）以及 $c = 3/5 = 0.60$（$\deg(f) \ge 4$，Correia，2026）。然而，凡是仅利用对称化单变量多项式 $P$ 在汉明格点 $x_k = 1 - 2k/b$ 上有界性 $|P(x_k)| \le 1$ 的纯实多项式方法，均在切比雪夫极值常数 $c_{\mathrm{Cheb}} \approx 0.58206$ 处遭遇不可逾越的理论壁垒。

本文利用布尔函数独有的算术性质打破这一壁垒：记 $g = 1 - 2f_{\mathrm{block}} : \{0,1\}^b \to \{\pm 1\}$，任意次数不超过 $d$ 的布尔函数的 Walsh–Fourier 系数必为 $2^{-(d-1)}$ 的整数倍；结合 Parseval 恒等式三行即得谱 $L_1$ 界 $\|\widehat{g}\|_1 \le 2^{d-1}$，进而通过 Krawtchouk 三项递推导出复单位圆盘上的全局上界 $|P(z)| \le C(b,d)\,2^{d-1}$（$|z| \le 1$，当 $b = \Theta(d^2)$ 时 $C(b,d) = O(1)$）。将该复平面界与实/复混合拉格朗日插值及精确二次扫除-切比雪夫（Balayage-Chebyshev）多项式结合，我们证明并严格认证了以下完整上界阶梯：

1. 对所有 $d \ge 4$，$\mathrm{bs}(f) \le \frac{9}{16} d^2 = 0.5625 d^2$；对所有 $d \ge 7$，$\mathrm{bs}(f) \le \frac{11}{20} d^2 = 0.55 d^2$；对所有 $d \ge 10$，$\mathrm{bs}(f) \le \frac{53}{100} d^2 = 0.53 d^2$；
2. **半二次定理（$c = 0.50$）**：对所有 $d \ge 129$（及 $d = 128$），$\mathrm{bs}(f) \le \frac{1}{2} d^2 = 0.50 d^2$（采用 $\alpha = 3 - 2\sqrt{2}$ 的精确二次扫除-切比雪夫多项式，恰好为 Tal 2013 上界的一半与 Nisan–Szegedy 1994 的四分之一）。

本文全部核心傅里叶、Krawtchouk、二次扫除与混合拉格朗日定理（3 个模块共 26 条定理）已在 Lean 4.37.0-rc1 + Mathlib 中零 `sorry` 形式化并通过公理审计；有限次区间与零手工常数无穷尾部均由严格区间算术与 IEEE-754 误差界脚本完成认证。将单对二次扫除推广为解析 Wigner 半圆四次扫除（$\mathrm{bs}(f) \le 0.49 d^2$，$d \ge 398$）并对谱 $L_1$ 渐近理论底做数值研究的独立成果见配套条目 **M07**（`2026-12-31-block-sensitivity-wigner-balayage`）。

---

## 1. 引言与主要定理

设 $f : \{0,1\}^n \to \{0,1\}$ 为全布尔函数，$\deg(f)$ 为其唯一多线性实多项式表示的总次数，$\mathrm{bs}(f)$ 为其最大块敏感度。若 $f$ 在某输入（经坐标取反及必要时以 $1 - f$ 替换，不妨设为 $0^n$）处具有 $b = \mathrm{bs}(f)$ 个两两不相交的极小敏感块 $B_1, \dots, B_b$，将每块 $B_i$ 坍缩为单变量 $y_i \in \{0,1\}$ 并将块外变量固定为 $0$，即得 $b$ 元布尔函数 $f_{\mathrm{block}} : \{0,1\}^b \to \{0,1\}$，满足 $\deg(f_{\mathrm{block}}) \le d := \deg(f)$、$f_{\mathrm{block}}(0^b) = 0$ 且对每个标准基向量 $e_i$ 有 $f_{\mathrm{block}}(e_i) = 1$。令 $g := 1 - 2f_{\mathrm{block}} : \{0,1\}^b \to \{\pm 1\}$ 并对对称群 $S_b$ 求平均，得到次数不超过 $d$ 的单变量实多项式 $P$，它在汉明格点 $x_k := 1 - 2k/b$（$k = 0, 1, \dots, b$）上满足：
$$
P(1) = 1, \qquad P\!\left(1 - \frac{2}{b}\right) = -1, \qquad |P(x_k)| \le 1 \quad (k = 2, \dots, b). \tag{1.1}
$$

仅利用实轴条件 (1.1) 时，平移切比雪夫多项式给出不可逾越的渐近壁垒 $c_{\mathrm{Cheb}} \approx 0.58206$。另一方面，在小次数 $d = 1, 2, 3$ 处分别存在显式布尔函数（$x_1$、$x_1 + x_2 + x_3 - x_1x_2 - x_2x_3 - x_3x_1$、Kushilevitz 六元三次函数）达到 $\mathrm{bs}(f) = 1, 3, 6$，均严格大于 $\frac{1}{2} d^2$，故任何不带加常数的 $\mathrm{bs}(f) \le c\,d^2$（$c \le 0.50$）定理在数学上必然附带次数门槛 $d \ge d_0$。

### 定理 1.1（完整认证上界阶梯）
对任意全布尔函数 $f : \{0,1\}^n \to \{0,1\}$，记 $d = \deg(f)$：
1. 对所有 $d \ge 4$，有 $\mathrm{bs}(f) \le \frac{9}{16} d^2 = 0.5625 d^2$；对所有 $d \ge 7$，有 $\mathrm{bs}(f) \le \frac{11}{20} d^2 = 0.55 d^2$；
2. 对所有 $d \ge 10$，有 $\mathrm{bs}(f) \le \frac{53}{100} d^2 = 0.53 d^2$；
3. **半二次定理**：对所有 $d \ge 129$（以及 $d = 128$），有 $\mathrm{bs}(f) \le \frac{1}{2} d^2 = 0.50 d^2$。

### 推论 1.2（带加常数的全整数 $d \ge 1$ 上界）
由定理 1.1(1)–(3) 与 $d \le 3$ 的 Tal 上界直接合并（$d = 127$ 处 $0.03 \times 127^2 = 483.87 < 484$），对任意 $d \ge 1$ 成立 $\mathrm{bs}(f) \le \frac{1}{2} d^2 + 484$。

---

## 2. 傅里叶 $L_1$ 粒度界与复单位圆盘全局界

在均匀测度的布尔超立方体 $\{0,1\}^b$ 上，记 Walsh 特征 $\chi_S(x) := \prod_{i \in S} (-1)^{x_i}$，傅里叶系数 $\widehat{g}(S) := 2^{-b}\sum_{x \in \{0,1\}^b} g(x)\chi_S(x)$。正交性 $\mathbb{E}_x[\chi_S\chi_T] = \mathbf{1}_{S=T}$ 给出反演公式 $g(x) = \sum_S \widehat{g}(S)\chi_S(x)$ 与 Parseval 恒等式 $\sum_S \widehat{g}(S)^2 = \mathbb{E}[g^2]$。

### 引理 2.1（子立方体限制与傅里叶粒度）
设 $g : \{0,1\}^b \to \{\pm 1\}$ 满足 $\deg(g) \le d$（$d \ge 1$），则对任意 $S \subseteq [b]$ 均有 $2^{d-1}\widehat{g}(S) \in \mathbb{Z}$。

**证明.** 若 $|S| > d$ 则 $\widehat{g}(S) = 0$。对 $|S| \le d$ 按 $|S|$ 从 $d$ 向下归纳：任取含 $S$ 且大小为 $|T| = \min(d, b) \ge 1$ 的子集 $T \subseteq [b]$，将 $T$ 外坐标置 $0$ 得限制函数 $g_T : \{0,1\}^T \to \{\pm 1\}$。代入傅里叶展开有
$$
\widehat{g_T}(S) = 2^{-|T|}\sum_{y \in \{0,1\}^T} g_T(y)\chi_S(y) = \widehat{g}(S) + \sum_{U \supsetneq S,\; U \cap T = S} \widehat{g}(U).
$$
因为 $2^{|T|} \ge 2$ 个 $\pm 1$ 之和必为偶数，故 $2^{|T|-1}\widehat{g_T}(S) \in \mathbb{Z}$，乘以 $2^{d-|T|} \in \mathbb{Z}_{\ge 1}$ 得 $2^{d-1}\widehat{g_T}(S) \in \mathbb{Z}$。右端求和项均满足 $|U| > |S|$，由归纳假设 $2^{d-1}\widehat{g}(U) \in \mathbb{Z}$，相减即得 $2^{d-1}\widehat{g}(S) \in \mathbb{Z}$。$\square$

### 引理 2.2（谱 $L_1$ 界）
对任意 $d \ge 1$ 次布尔函数 $g : \{0,1\}^b \to \{\pm 1\}$，有 $\sum_{S \subseteq [b]} |\widehat{g}(S)| \le 2^{d-1}$。

**证明.** 令 $m_S := 2^{d-1}\widehat{g}(S) \in \mathbb{Z}$。对一切整数均有 $|m| \le m^2$，故 $|\widehat{g}(S)| \le 2^{d-1}\widehat{g}(S)^2$。对所有 $S$ 求和并由 Parseval 恒等式 $\sum_S \widehat{g}(S)^2 = \mathbb{E}[g^2] = 1$ 即得 $\sum_S |\widehat{g}(S)| \le 2^{d-1}$。$\square$

将 $g$ 对 $S_b$ 对称化得到 $P(z) = \sum_{j=0}^d c_j M_j(z)$，其中 $c_j := \sum_{|S|=j}\widehat{g}(S)$ 满足 $\sum_{j=0}^d |c_j| \le 2^{d-1}$，而归一化 Krawtchouk 多项式满足 $M_0(z) = 1$、$M_1(z) = z$ 与三项递推
$$
(b - j)M_{j+1}(z) = b z M_j(z) - j M_{j-1}(z) \qquad (1 \le j < b). \tag{2.1}
$$

### 引理 2.3（复单位圆盘全局上界）
对一切 $1 \le d < b$，记 $C(b, j) := \prod_{r=1}^{j-1}\frac{b+r}{b-r}$。则对所有 $|z| \le 1$ 成立
$$
|M_j(z)| \le C(b, j) \quad (0 \le j \le d), \qquad |P(z)| \le C(b, d)\,2^{d-1}.
$$
进一步，若 $b \ge c\,d^2$ 且 $cd > 1$，则 $\log C(b, d) \le \frac{1}{c(1 - (cd)^{-2})}$。

**证明.** 对 $j$ 归纳：$|M_0(z)| = 1$、$|M_1(z)| = |z| \le 1$；递推步由 $C(b, j-1) \le C(b, j)$ 与三角不等式得 $(b-j)|M_{j+1}(z)| \le (b+j)C(b,j)$，即 $|M_{j+1}(z)| \le C(b, j+1)$。从而 $|P(z)| \le C(b,d)\sum_{j=0}^d |c_j| \le C(b,d)\,2^{d-1}$。对数界由 $\log\frac{1+u}{1-u} \le \frac{2u}{1-u^2}$（$u = r/b \le (cd)^{-1}$）对 $r = 1, \dots, d-1$ 求和立得。$\square$

---

## 3. 混合拉格朗日反驳原理与小次数精确有理对偶

### 引理 3.1（实/复混合拉格朗日反驳原理）
取 $d + 1$ 个互异插值节点：实格点 $x_{k_0} = 1, x_{k_1} = 1 - 2/b, x_{k_2}, \dots, x_{k_m} \in [-1,1]$ 与 $n_c = d - m$ 个复节点 $z_1, \dots, z_{n_c}$（$|z_s| \le 1$），并取求值点 $z_0$（$|z_0| \le 1$ 且异于所有节点）。记相应拉格朗日基多项式为 $\ell_r(z_0)$ 与 $L_s(z_0)$。若
$$
|\ell_0(z_0) - \ell_1(z_0)| - \sum_{r=2}^m |\ell_r(z_0)| \;>\; C(b, d)\,2^{d-1}\left(1 + \sum_{s=1}^{n_c} |L_s(z_0)|\right), \tag{3.1}
$$
则不存在满足 (1.1) 与引理 2.3 的 $d$ 次多项式 $P$（从而不存在 $\deg(f) \le d$ 且 $\mathrm{bs}(f) \ge b$ 的布尔函数）。

**证明.** 由拉格朗日插值恒等式 $\ell_0(z_0)P(1) + \ell_1(z_0)P(1 - 2/b) + \sum_{r=2}^m \ell_r(z_0)P(x_{k_r}) = P(z_0) - \sum_{s=1}^{n_c} L_s(z_0)P(z_s)$，代入 $P(1)=1$、$P(1-2/b)=-1$、$|P(x_{k_r})|\le 1$ 及引理 2.3 两边取模即与 (3.1) 矛盾。$\square$

当复节点共轭成对时，$\prod_s (x - z_s)$ 在实轴上恒正，故 $|\ell_0(z_0) - \ell_1(z_0)| \ge \cos(\Delta\phi/2)(|\ell_0(z_0)| + |\ell_1(z_0)|)$，其中 $\Delta\phi = \arg(z_0 - x_0) - \arg(z_0 - x_1)$。

对于小次数 $d = 4, 5, 6, 7$，实格点上的精确有理谱 $L_1$ 对偶 $\lambda_r \in \mathbb{Q}$（满足 $\max_{0 \le j \le d}|\sum_r \lambda_r M_j(x_{k_r})| \le 1$ 且 $\lambda_0 - \lambda_1 - \sum_{r \ge 2}|\lambda_r| > 2^{d-1}$）直接给出反驳：
- $(d, b) = (4, 10)$：节点 $[0,1,2,10]$，权重 $[5, -15, \frac{45}{4}, -\frac{1}{4}]$，目标值 $17/2 = 8.5 > 8$；
- $(d, b) = (5, 15)$：节点 $[0,1,2,14,15]$，权重 $[\frac{27}{2}, -\frac{75}{2}, \frac{105}{4}, -\frac{15}{4}, \frac{5}{2}]$，目标值 $37/2 = 18.5 > 16$；
- $(d, b) = (6, 21)$：节点 $[0,1,2,6,15,19,21]$，目标值 $28403/780 \approx 36.414 > 32$；
- $(d, b) = (7, 27)$：节点 $[0,1,2,6,21,25,27]$，目标值 $13593/200 = 67.965 > 64$。

以上四条均已在 `BlockSensitivityDeg.lean` 形式化并在 `verify.py` 用精确 `Fraction` 复核。配合 $d = 8$ 至 $35$ 的精确有理对偶与莫比乌斯混合拉格朗日认证（`scripts/verify_certified_055.py`、`scripts/verify_certified_053.py`），即得定理 1.1(1)–(2)。

---

## 4. 精确二次扫除-切比雪夫律与半二次定理（$c = 0.50$）

令 $\alpha := 3 - 2\sqrt{2} = (1+\sqrt{2})^{-2} \in (0,1)$，满足 $1 + \alpha^2 = 6\alpha$。在 Joukowsky 映射 $z = \frac{1}{2}(w + w^{-1})$ 下，直接展开即得无奇点因式分解：
$$
(1 + \alpha w^2)(1 + \alpha w^{-2}) = 4\alpha\left(\left(\frac{w + w^{-1}}{2}\right)^2 + 1\right),
$$
取 $w = e^{i\theta}$ 得单位圆精确抵消 $|1 + \alpha e^{2i\theta}|^2 = 4\alpha(1 + \cos^2\theta)$，以及精确 Poisson 相位导数
$$
\frac{d}{d\theta}\operatorname{atan2}(\alpha\sin 2\theta,\; 1 + \alpha\cos 2\theta) = 1 - \frac{\sqrt{2}}{1 + \cos^2\theta}.
$$
定义实节点相位 $\Psi_{0.50}(\theta) := (m-1)\theta + n_c\operatorname{atan2}(\alpha\sin 2\theta, 1 + \alpha\cos 2\theta)$，其导数为 $\Psi'_{0.50}(\theta) = (d - 1) - n_c\frac{\sqrt{2}}{1+\cos^2\theta}$，在端点 $\theta = 0$ 处 $\Psi'_{0.50}(0) = (d - 1) - \frac{\sqrt{2}}{2}n_c$。取 $n_c/d \approx 0.107$ 及复圆弧 $[67^\circ, 113^\circ]$，在 $c = 0.50$ 时等效局部常数升至 $c_{\mathrm{eff}} > 0.5835 > 0.58206$。

### 零手工常数全 $d \ge 5500$ 一致解析认证（`scripts/prove_050_all_d_iv_strict.py`）
设 $n_c = 4\lfloor 0.107d/4 \rfloor$（恒为 $4$ 的倍数，故 $N_{\mathrm{arc}} = n_c/2$ 恒偶，求值点 $z_0 = i$ 对一切 $d \ge 5500$ 严格避开全部复弧节点；$0.107 - 4/d < n_c/d \le 0.107$）、$m = d - n_c$（共 $m+1$ 个实节点与 $n_c$ 个复节点）。由 Cauchy 围道多项式桥接引理（`paper.tex` Lemma 4.2），多项式 $H(z) = \frac{w-w^{-1}}{4}(w^{m-1}(1+\alpha w^2)^{n_c} - w^{-(m-1)}(1+\alpha w^{-2})^{n_c})$ 在 $[-1,1]$ 上以误差 $< 10^{-1400}$ 精确衔接全部实节点与复节点 Lagrange 权重，且复节点四元组配对给出有利的 $\frac{|Q_{\mathrm{cplx}}(1)|}{|Q_{\mathrm{cplx}}(x)|} \le (\frac{2}{1+x^2})^{n_c/2}$。将 $c_{\mathrm{eff}}(d) \in [0.584553, 0.585434]$ 划为 16 个子区间，在每个子区间上采用显式混合格点（$k_0=0, k_1=1, k_2=2$，$3 \le r \le 40$ 取子区间固定整数 $k_{\mathrm{fix}}[r]$，$r \ge 41$ 取最近整数 $\operatorname{round}(t_r)$）。所有常数均由初等不等式在 30 位 `mpmath.iv` 区间算术中直接导出：
1. **曲率界与全局导数比**：$\mathrm{curv}_c \le 0.054580$，$\Psi'(0)/\Psi'(\theta) \le 1.089990$；
2. **精确正弦乘积局部间距与全局无条件间距下界**：对 $3 \le r < s \le 680$ 使用 $t_s - t_r = b\sin\frac{\theta_s+\theta_r}{2}\sin\frac{\theta_s-\theta_r}{2}$ 乘积下界；对全部 $1 \le r, s \le m$（$s \ne r$）由 $\sin u \ge \frac{2}{\pi}\min(u,\pi-u)$ 得全局无条件界 $|t_s - t_r| \ge c_{\mathrm{eff,lo}}|s-r|\min(r+s-2,\, 2m-r-s) \ge c_{\mathrm{eff,lo}}|s-r|^2$（通过 $d=5500, n_c=588$ 双反例回归检验：$r=239, s=240$ 处 $687.254354 \in [685.770471, 690.609687]$；$r=4912, s=21$ 处全局下界 $14{,}002{,}043.9 \le b = 15{,}125{,}001$）；
3. **逐点位移与严格尾和**：$k_1 = t_1 = 1$ 精确无舍入（$\delta_1 = 0$），$2 \le r \le 40$ 显式传入精确位移 $\delta_r = \max|k_r - t_r|$，并将超出 $1/2$ 的余量经 $\mathrm{excess\_fix\_sum}$ 传入全部实尾和（$\mathrm{err}_{5001} \le 0.07588$、$K_{\mathrm{edge}} = 15$ 边缘界 $\mathrm{err}_{\mathrm{end,edge}} \le 4.61820$）；复节点预因子同时计入 $|Q'_{\mathrm{real}}(1)/\widetilde{Q}'_{\mathrm{real}}(1)|$ 的 $\mathrm{max\_sum\_ks\_ts\_ub} \le 0.06902$、纯舍入微扰 $\mathrm{disc\_pref\_ub} \le 0.000396$ 以及含 $1/|\ell_0(i)|$ 的精确调和和 $\mathrm{harm\_sum\_ub}$；
4. **实/复余量认证**：16 个子区间全部通过，最差实节点余量 $L_{\mathrm{lb}} = 1.503880 > 1.503374 = R_{\mathrm{ub}}$（余量 $+0.000505$，逐子区间 $\max\log(u_{0,\mathrm{hi}}/(L_{\mathrm{lb}} - R_{\mathrm{ub}})) \le 6.5701$）；复增长率 $\min G(\theta) \ge +0.001649$，于 $d = 5500$ 处 $\log(\mathrm{LHS}/\mathrm{RHS}) \ge +1.61$ 且对所有 $d \ge 5500$ 严格递增。

配合有限区间 $129 \le d \le 5499$ 全部 5,371 个次数的 IEEE-754 误差认证（`scripts/certify_050_range.py`，零失败，最小 $\log(\mathrm{LHS}/\mathrm{RHS})_{\mathrm{lb}} = +0.00760$）以及 `verify.py` 中显式纳入的 $d = 128$ 证书（$b=8193, n_c=14, m=114$，余量 $+0.534963$），即完成定理 1.1(3) 的证明。

---

## 5. 形式化与机器认证边界

1. **Lean 4.37.0-rc1 + Mathlib（`lean/`）**：3 个模块（`BooleanFourierL1`、`BlockSensitivityDeg`、`Balayage050`）共 26 条基础与原理定理全部经 `Audit.lean` 审计通过，零 `sorry`、零 `native_decide`，仅依赖 `[propext, Classical.choice, Quot.sound]`；最终有限次数与无穷尾部主定理的实例化认证由 Python 区间算术脚本承担，不在 Lean 中验证。
2. **零依赖 CI 验证脚本（`verify.py`）**：纯 Python 3 标准库，验证 $d = 4, 5, 6, 7$ 精确有理数反驳、$d = 1, 2$ 显式布尔函数构造与 $d = 128, 129, 130, 150, 300$ 边界证书。
3. **全 $d$ 完整区间认证套件（`scripts/`）**：需 `numpy` 与 `mpmath`，已补齐全部自包含辅助模块，完整复现 $0.5625 / 0.55 / 0.53 / 0.50$ 全部有限段与零手工常数无穷尾部认证。
