# 傅里叶熵-影响力猜想（FEI）的方差归一化决策树界与遗传最大影响力元定理

**摘要.** Friedgut 与 Kalai（1996）提出的傅里叶熵-影响力（FEI）猜想断言存在绝对常数 $C > 0$，使得对一切布尔函数 $f : \{-1, +1\}^n \to \{-1, +1\}$ 成立 $H(\widehat{f}^2) \le C\, I(f)$。本文给出经典 Jensen–Shannon 与 Hellinger 散度不等式（Taneja 2005）的五行自包含微积分重证以导出 $\mathrm{JS}(\widehat{f_0}^2 \,\|\, \widehat{f_1}^2) \le \frac{2}{\ln 2}\mathrm{Inf}_i(f)$，并通过单点翻转 bent 函数严格证明常数 $C_{\mathrm{JS}} = 2/\ln 2$ 在布尔函数上紧致可达；由此推导出无需情形拆分的方差归一化单步熵不等式与总节点方差决策树界
$$
H(\widehat{f}^2) \le \left(2 + \frac{2}{\ln 2}\right) I(f) + V(T)\, h_2\!\left(\frac{I(f)}{V(T)}\right), \qquad V(T) := \sum_{v \in T} \Pr[v]\,\mathrm{Var}(f_v) \le D_{\mathrm{avg}}(T),
$$
在 $I(f) \ll D_{\mathrm{avg}}(T)$ 区域渐近改进 Wan–Wright–Wu（ITCS 2014，假设 $I(f) \ge 1$）的 $12 D_{\mathrm{avg}}(T)I(f)$ 与 Chakraborty 等（TCS 2016）/ Arunachalam 等（ACM TOCT 2021）的 $2 D_{\mathrm{avg}}(T)$。将该界作用于阈值贪心树即得遗传元定理：若 $f$ 的每个非常数限制 $g$ 满足 $\max_j \mathrm{Inf}_j(g) \ge \mathrm{Var}(g)/M$，则存在合法阈值贪心树并有 $H(\widehat{f}^2) \le (\log_2 M + 2 + 3/\ln 2)\,I(f)$。记 $\kappa_0 := 3 + 3/\ln 2 \approx 7.328$，由此一行推得：叶数为 $S \ge 2$ 的决策树满足双对数界 $(\log_2\log_2 S + \kappa_0)I(f)$（指数改进 $O(I\log S)$）、全套查询复杂度对数界 $(\log_2 R_0 + \kappa_0)I(f)$（统一得 $O(I\log(2\mu))$），以及借由六行超立方体 Abel 分部求和证得的精确证书影响力引理 $\max_j \mathrm{Inf}_j(g) \ge \frac{2}{2^w-1}(1-p)$（$\mathrm{AND}_w$ 精确取等），推得 $m$-项 DNF 界 $(\log_2 m + \kappa_0)I(f) = O(I\log(2m))$ 与宽度-$w$ DNF 界 $(w + \kappa_0)I(f)$。从 Walsh–Fourier 分析、Parseval 恒等式、单步方差归一化引理、总节点方差界到从遗传假设内部构造阈值贪心树的完整元定理，整条端到端证明链已在 Lean 4.37.0-rc1 + Mathlib 中零 `sorry` 形式化并通过公理审计（8 条审计定理，1,802 行）。

---

## 1. 引言与主要定理

对布尔函数 $f : \{-1, +1\}^n \to \{-1, +1\}$，其 Walsh–Fourier 展开为 $f(x) = \sum_{S \subseteq [n]} \widehat{f}(S)\chi_S(x)$。由 Parseval 恒等式 $\sum_S \widehat{f}(S)^2 = 1$，$\widehat{f}^2$ 是 $2^{[n]}$ 上的概率分布，其香农熵与总影响力分别为
$$
H(\widehat{f}^2) := \sum_{S \subseteq [n]} \widehat{f}(S)^2 \log_2\frac{1}{\widehat{f}(S)^2}, \qquad I(f) := \sum_{i=1}^n \mathrm{Inf}_i(f) = \sum_{S \subseteq [n]} |S|\,\widehat{f}(S)^2,
$$
方差为 $\mathrm{Var}(f) = 1 - \widehat{f}(\emptyset)^2 = \sum_{S \ne \emptyset}\widehat{f}(S)^2$。此前决策树归纳法得到的界——Wan–Wright–Wu（2014）的 $12 D_{\mathrm{avg}}(T)I(f)$ 与 Chakraborty 等（2016）/ Arunachalam 等（2021）的 $2 D_{\mathrm{avg}}(T)$——在 $I(f) \ll D_{\mathrm{avg}}(T)$ 时均存在显著损失（注：在深度为 1 的 dictator 等低深度平衡函数上，$2 D_{\mathrm{avg}} = 2$ 小于本文常数 $2 + 2/\ln 2 \approx 4.885$，两者并非无条件支配关系），根本原因在于单步归纳时未将空集系数 $S = \emptyset$ 剥离、未将条件熵对节点方差 $\mathrm{Var}(f_v)$ 归一化。

### 定理 1.1（总节点方差决策树界）
设 $T$ 为计算布尔函数 $f$ 的任意有效决策树，记总期望节点方差 $V(T) := \sum_{v \in T} \Pr[v]\,\mathrm{Var}(f_v)$，并按连续延拓约定 $0\cdot h_2(0/0) := 0$。则 $0 \le I(f) \le V(T) \le D_{\mathrm{avg}}(T)$ 且
$$
H(\widehat{f}^2) \le \left(2 + \frac{2}{\ln 2}\right) I(f) + V(T)\, h_2\!\left(\frac{I(f)}{V(T)}\right).
$$
当 $f$ 非常数（$V(T) \ge I(f) > 0$）时，上式推出 $H(\widehat{f}^2) \le \left(\log_2\frac{V(T)}{I(f)} + 2 + \frac{3}{\ln 2}\right) I(f)$。将 $V(T)$ 替换为 $D_{\mathrm{avg}}(T)$ 或零错随机平均深度 $R_{0,\mathrm{avg}}(f)$ 同样成立。

### 定理 1.2（遗传最大影响力元定理）
若存在 $M \ge 1$ 使得 $f$ 的每个非常数限制 $g$ 满足 $\max_j \mathrm{Inf}_j(g) \ge \mathrm{Var}(g)/M$，则存在计算 $f$ 的合法阈值贪心树 $T_{\mathrm{greedy}}$ 满足 $V(T_{\mathrm{greedy}}) \le M\,I(f)$，从而对任意非常数 $f$ 有
$$
H(\widehat{f}^2) \le \left(\log_2 M + 2 + \frac{3}{\ln 2}\right) I(f) \approx (\log_2 M + 6.328)\,I(f).
$$

---

## 2. 精确 JS–影响力常数与方差归一化单步引理

固定变量 $i \in [n]$，记 $f_0 = f|_{x_i = +1}$、$f_1 = f|_{x_i = -1}$、$q = \mathrm{Inf}_i(f)$、$v = \mathrm{Var}(f)$、$p(S) = \frac{1}{2}(\widehat{f_0}(S)^2 + \widehat{f_1}(S)^2) = \widehat{f}(S)^2 + \widehat{f}(S \cup \{i\})^2$（$S \not\ni i$）。由香农熵链式法则：
$$
H(\widehat{f}^2) - \frac{H(\widehat{f_0}^2) + H(\widehat{f_1}^2)}{2} = \mathrm{JS}(\widehat{f_0}^2 \,\|\, \widehat{f_1}^2) + \sum_{S \not\ni i} p(S)\, h_2\!\left(\frac{\widehat{f}(S \cup \{i\})^2}{p(S)}\right).
$$

### 引理 2.1（精确 JS–影响力不等式）
对一切布尔函数 $f$ 与坐标 $i$，成立 $\mathrm{JS}(\widehat{f_0}^2 \,\|\, \widehat{f_1}^2) \le \frac{2}{\ln 2}\mathrm{Inf}_i(f)$，且常数 $2/\ln 2$ 精确不可改进。

**证明.** 因 $\mathrm{Inf}_i(f) = \frac{1}{4}\sum_{S \not\ni i}(\widehat{f_0}(S)-\widehat{f_1}(S))^2$，只需对任意 $a \ge b \ge 0$ 证逐点不等式 $\frac{a^2}{2}\ln\frac{2a^2}{a^2+b^2} + \frac{b^2}{2}\ln\frac{2b^2}{a^2+b^2} \le \frac{(a-b)^2}{2}$。若 $b = 0$ 则左端为 $\frac{a^2}{2}\ln 2 < \frac{a^2}{2}$；若 $a \ge b > 0$，令 $t = b/a \in (0, 1]$，归约到辅助函数 $\phi(t) := \frac{(1-t)^2}{2} - \frac{1}{2}\ln\frac{2}{1+t^2} - \frac{t^2}{2}\ln\frac{2t^2}{1+t^2} \ge 0$。求导得 $\phi'(t) = -(1 - t) - t\ln\frac{2t^2}{1+t^2}$、$\phi''(t) = -\ln u - (1 - u) \ge 0$（$u = \frac{2t^2}{1+t^2} > 0$）。由 $\phi(1) = \phi'(1) = 0$ 得 $\phi'(t) \le 0$，从而 $\phi(t) \ge 0$（Lean 4：`js_influence_phi_nonneg`）。当 $t \to 1^-$ 时 $\phi(t) = \frac{1}{24}(1-t)^4 + O((1-t)^5)$。为在布尔函数上实现全局紧性（注意 $\mathrm{AND}_k$ 的比值极限仅为 $2$ 而非 $2/\ln 2$），取 $n = 2m$（$N = 2^{2m} > 4$）上的内积 bent 函数 $g(x,y) = (-1)^{x\cdot y}$ 及单点翻转版本 $g'$：所有 $N$ 项系数满足 $|\widehat{g}(S)| = N^{-1/2}$、$|\widehat{g}(S) - \widehat{g'}(S)| = 2/N$，符号不变且比值 $t_S = 1 \pm 2/\sqrt{N} \to 1$ 一致收敛。引入选择变量 $i$ 令 $f_0 = g, f_1 = g'$，则 $\mathrm{Inf}_i(f) = 1/N$ 且 $\mathrm{JS}(\widehat{g}^2 \,\|\, \widehat{g'}^2) = \frac{2}{N\ln 2} + O(N^{-2})$，故比值严格趋于 $2/\ln 2$。$\square$

### 引理 2.2（方差归一化单步引理）
对一切布尔函数 $f$ 与坐标 $i$，有
$$
H(\widehat{f}^2) - \frac{H(\widehat{f_0}^2) + H(\widehat{f_1}^2)}{2} \le \left(2 + \frac{2}{\ln 2}\right)\mathrm{Inf}_i(f) + \mathrm{Var}(f)\, h_2\!\left(\frac{\mathrm{Inf}_i(f)}{\mathrm{Var}(f)}\right).
$$

**证明.** 令 $w_0 = \widehat{f}(\emptyset)^2 + \widehat{f}(\{i\})^2 \le 1$、$a_0 = \widehat{f}(\{i\})^2$。因 $f_0, f_1 \in \{\pm 1\}$ 蕴含 $|f_0(x)-f_1(x)|/2 = (f_0(x)-f_1(x))^2/4$，故 $|\widehat{f}(\{i\})| = |\mathbb{E}[(f_0-f_1)/2]| \le \mathbb{E}[(f_0-f_1)^2/4] = q$，即 $a_0 \le q^2$。无需对 $w_0$ 分类，直接剥离 $S = \emptyset$：
- 尾部总质量 $v - a_0$、总分子 $q - a_0$，由 Jensen 不等式（$v = a_0$ 按连续延拓取 $0$）与 $y \mapsto (r+y)h_2(y/(r+y))$（$r = v - q \ge 0$）单调增得尾部 $\le v\,h_2(q/v)$；
- 首项在 $a_0 = 0$ 或 $a_0 = w_0$ 时为 $0$；否则由 $h_{\mathrm{nat}}(u) \le u(1 - \ln u)$（Lean 4：`binary_entropy_nat_le`）与 $w_0 \le 1$ 得 $w_0 h_{\mathrm{nat}}(a_0/w_0) \le a_0(1 - \ln a_0)$，再利用 $-\ln a_0 = 2\ln\frac{1}{2\sqrt{a_0}} + 2\ln 2 \le \frac{1}{\sqrt{a_0}} - 2 + 2\ln 2$，得 $a_0(1 - \ln a_0) \le \sqrt{a_0} + (2\ln 2 - 1)a_0 \le (2\ln 2)q$，除以 $\ln 2$ 得 $w_0 h_2(a_0/w_0) \le 2q$。

与引理 2.1 相加即得 $(2 + 2/\ln 2)q + v h_2(q/v)$（Lean 4：`variance_normalized_single_step`）。$\square$

---

## 3. 定理 1.1、1.2、精确证书影响力引理与四条推论

**定理 1.1 与 1.2 证明.** 对有效决策树 $T$ 做结构归纳：叶节点处 $f$ 为常数，三项皆为 $0$。分支节点 $T = \mathrm{branch}(i, T_0, T_1)$ 处，利用精确分裂恒等式 $I(f) = \mathrm{Inf}_i(f) + \frac{1}{2}(I(f_0) + I(f_1))$ 与 $V(T) = \mathrm{Var}(f) + \frac{1}{2}(V(T_0) + V(T_1))$，再对凹函数 $h_2$ 的透视函数 $(v, q) \mapsto v h_2(q/v)$ 连续两次应用两点超可加性，即得定理 1.1（Lean 4：`total_tree_variance_fei_bound`）。在遗传假设下按未查询变量数归纳可构造出计算 $f$ 的合法贪心树 $T_{\mathrm{greedy}}$（若 $\mathrm{Var}(g) > 0$，则由 $\mathrm{Var}(g) \le M\mathrm{Inf}_i(g)$ 知 $\mathrm{Inf}_i(g) > 0$，故 $i$ 必未查询过），结合 Poincaré 不等式 $I(f) \ge \mathrm{Var}(f) > 0$ 即得定理 1.2（Lean 4：`hereditary_max_inf_fei_theorem`）。$\square$

### 引理 3.1（六行 Abel 分部求和证精确证书最大影响力界）
若非常数 $g : \{0,1\}^n \to \{0,1\}$（$p = \Pr[g=1]$）具有大小为 $w \ge 1$ 的 $1$-证书，则 $\max_j \mathrm{Inf}_j(g) \ge \frac{2}{2^w - 1}(1 - p) > 2^{1-w}(1-p)$，且 $\mathrm{AND}_w$ 精确取等。

**证明.** 翻转文字使证书为 $y = 1^w$，对余下变量求均值记 $h(y) := \mathbb{E}_z[g(y, z)]$，$c_k := \mathbb{E}_{|y|=k}[h(y)]$（$c_w = 1$），$E_m$ 为权 $m-1 \to m$ 边上 $|h(v)-h(u)|$ 均值。双正则性给出 $c_m - c_{m-1} \le E_m$ 与 $\frac{1}{w}\sum_{j=1}^w \mathrm{Inf}_j(h) = 2^{1-w}\sum_{m=1}^w \binom{w-1}{m-1}E_m$；Abel 求和结合组合不等式 $\sum_{k=0}^{m-1}\binom{w}{k} \le (2^w - 1)\binom{w-1}{m-1}$（Lean 4：`certificate_abel_weight_bound`）即得 $1 - p \le \frac{2^w - 1}{2}\cdot\frac{1}{w}\sum_{j=1}^w \mathrm{Inf}_j(g)$。$\square$

### 推论 3.2（四条统一推论）
记 $\kappa_0 = 3 + 3/\ln 2 \approx 7.328$：
1. **决策树叶数 $S \ge 2$**：均匀分布下叶深度期望等于叶分布香农熵，故每个限制的平均深度 $D_{\mathrm{avg}}(T_g) = H(\text{leaf}) \le \log_2 S$，OSSS 给出 $M = 2\log_2 S$，得 $H(\widehat{f}^2) \le (\log_2\log_2 S + \kappa_0)\,I(f)$；
2. **查询复杂度**：OSSS 给出 $M = 2R_0(f)$，得 $H(\widehat{f}^2) \le (\log_2 R_0(f) + \kappa_0)\,I(f)$，结合 Buhrman–de Wolf（2002）与 Huang（2019）敏感度猜想多项式关系统一推得 $D, R, Q, C, \deg, \mathrm{bs}, s$ 的 $O(I\log(2\mu))$ 界；
3. **$m$-项 DNF / CNF**：并集界给出 $2^{-w_r} \ge p/m$，由引理 3.1 的弱化形式 $2^{1-w_r}(1-p)$ 得 $M = 2m$，故 $H(\widehat{f}^2) \le (\log_2 m + \kappa_0)\,I(f) = O(I\log(2m))$；
4. **宽度-$w$ DNF / CNF**：每限制存在大小 $\le w$ 的证书，由引理 3.1 弱化形式得 $M = 2\cdot 2^w$，故 $H(\widehat{f}^2) \le (\min(C_0(f), C_1(f)) + \kappa_0)\,I(f) \le (w + \kappa_0)\,I(f)$。

---

## 4. 端到端 Lean 4 形式化与验证

`lean/FeiVarianceTree.lean`（1,802 行）已在 Lean 4.37.0-rc1 + Mathlib 中端到端形式化全部 8 条审计定理（`js_influence_phi_nonneg`、`binary_entropy_nat_le`、`hereditary_max_inf_fei_step`、`certificate_abel_weight_bound`、`variance_normalized_single_step`、`total_tree_variance_fei_bound`、`hereditary_max_inf_fei_bound`、`hereditary_max_inf_fei_theorem`），经 `lean/Audit.lean` 审计零 `sorry`、仅依赖 `[propext, Classical.choice, Quot.sound]`。单点翻转 bent 函数紧性及 OSSS / 推论应用由正文分析证明，并由 `verify.py`（纯 Python 3 标准库，含递归贪心树 $V(T_{\mathrm{greedy}})$ 计算）做实证复核。
