# PateAllOrders (`v2.1.0` — Full 33pp Manuscript Formalization)

**All sixteen unrestricted headline manuscript propositions (and all 28 component propositions) are proved end-to-end in Lean 4.** Each theorem below has type `SpecGate.<name>` in [Main.lean](PateAllOrders/Main.lean), with exactly the hypotheses of its statement and zero custom wrappers in [SpecGates.lean](PateAllOrders/SpecGates.lean). No proof takes any conjecture, rank restriction, integrability assumption, or differential equation as input.

## The sixteen headline paper statements (`16 / 16` proved, native Mathlib `rfl` Spec-Gates)

| Manuscript | Theorem in `PateAllOrders` | Scope |
| --- | --- | --- |
| Theorem 1 | `real_log_convexity` | Convexity of $L(t) = \log Q_t$ on $[0,\infty)$ for every positive-diagonal Gram matrix. |
| Theorem 1 | `quantitative_curvature` | Continuity on $[0,\infty)$, smoothness on $(0,\infty)$, diagonal affinity, right limit $C(s) \to 1/24$, inverse-moment integrability & deficit signs, and quantitative curvature lower bound with strictness off-diagonal. |
| Theorem 1 (`eq:high`) | `unified_curvature` | Unified single-formula curvature lower bound $L''(s) \ge \kappa(s) D(s)$ with $\kappa(s) = \frac{1}{4(1+s+s^2)}$ for all $s > 0$, plus the high-order bound $s^2 L''(s) \ge \frac{7s-3}{24(s+1)} D(s)$ for all $s \ge 1$, both strict for nondiagonal $M$. |
| Theorem 2 | `pate_all_orders` | Pate's power inequality and every integer midpoint inequality for every complex positive semidefinite matrix of positive order, including vanishing diagonal entries and exact strictness criteria. |
| Theorem 2 | `yuan_parrilo` | Both sphere bounds, rank-one equality in the lower bound for positive diagonal, and refinement through $Q_2/P$ with exact strictness criteria. |
| Theorems 2 and 4 | `real_comparisons` | For positive diagonal, real supermultiplicativity, one-step growth, real powers, ratio comparisons, two-point upper bound, and slope bound with exact strictness clauses. |
| Theorem 3 | `fixed_positive_rays` | Fixed positive weight vectors $\alpha_i > 0$ with piecewise coefficient, weighted curvature bound, and diagonal criterion. |
| Theorem 3 (`eq:ray`) | `unified_fixed_positive_rays` | Unified fixed-ray curvature bound $L_\alpha''(t) \ge \sum_i \alpha_i^2 \kappa(t\alpha_i) D_i(t\alpha)$ with $\kappa(s) = \frac{1}{4(1+s+s^2)}$, strictness of both inequalities for nondiagonal $M$, and diagonal affinity. |
| Theorem 4 | `resolvent_slope` | Independent resolvent proof of the scalar gap, strict positivity off-diagonal, slope lower bound, and two-point upper bound with exact diagonal equality (including singular Gram matrices). |
| Theorem 4 (`eq:slope`) | `resolvent_slope_triangle` | Full-triangle resolvent slope bound $\log R - L'(s) \ge \int_0^\infty \frac{b g_M(b)}{2s+2b+1}\,db \ge \frac{1}{2s+3}\int_1^2 g_M(b)\,db$, integrability, strict positivity off-diagonal, and exact two-point comparison. |
| Corollary 6.1 (`cor:weighted`) | `weighted_sphere` | Real-weight sphere supremum $R_\alpha(M)$ attainment, weighted lower sphere bound with exact `rank = 1` equality criterion, upper bound $Q_\alpha(1) \le R_\alpha(M)$ with exact diagonal equality criterion, and general $0 \le a < b$ secant bound $Q_\alpha(b) \le R_\alpha(M)^{b-a} Q_\alpha(a)$. |
| §8.1–8.2 (`eq:mellin`, `eq:rankdomain`, `prop:conditional`) | `conditional_centering` | Exact rank-domain integrability equivalence ($p \in \Omega_M \iff \int g \prod |l_i|^{-2p_i} < \infty$), Mellin–determinant identity $\prod \Gamma(p_i) \int g \prod |l_i|^{-2p_i} = Z(p)$, and directional conditional-centering convexity of $\mathcal{L}(p) = \log Z(p) - \sum \log(\Gamma(p_i)\Gamma(1-p_i))$ with strict positivity for positive directions and nondiagonal $M$. |
| §8.3 (`eq:origin`) | `origin_curvature_formula` | Exact first derivative $L_\alpha'(0) = \sum_i \alpha_i \log M_{ii}$ and exact dilogarithm curvature $L_\alpha''(0) = \sum_{i \ne j} \alpha_i \alpha_j \operatorname{Li}_2(|M_{ij}|^2/(M_{ii} M_{jj})) \ge 0$ (strict iff nondiagonal). |
| Theorem 5 (`th:dual`) | `negative_powers_and_inversion` | Exact negative integrability domain $(-t_*, \infty)$ with $t_* = \min_{\emptyset \ne S} \operatorname{rank}(M_S)/\sum_{i \in S} \alpha_i$, real analyticity, convexity, strict curvature off-diagonal, and diagonal affinity on $(-t_*, \infty)$; plus for $M > 0$ entire continuations $F_M, F_{M^{-1}} : \mathbb{C} \to \mathbb{C}$ satisfying complex and real reciprocity $F_M(s) = (\det M)^{-1} F_{M^{-1}}(-1-s)$, global real positivity, analyticity, convexity, strictness off-diagonal, and diagonal affinity on all of $\mathbb{R}$. |
| Corollary 8.1 (`cor:reciprocal`) | `reciprocal_representation` | For EVERY PSD Gram matrix $M$ (without assuming $M > 0$ or positive diagonal, e.g. singular $M = J_2$), any representing probability measure on $[0,\infty)$ matching all integer moments matches $Q_s(M)$ for every real $s > 0$ and is unique (and has $\nu(\{0\})=0$ and upper endpoint $R(M)$ when positive-diagonal); plus for $M > 0$, existence equivalence between $M$ and $M^{-1}$, unique reciprocal measure identity $\int \varphi(y)\,d\nu_{M^{-1}}(y) = (\det M) \int \varphi(x^{-1}) x^{-1}\,d\nu_M(x)$ for every bounded measurable $\varphi$, all positive and negative real moments via $F_M$, and exact compact support endpoints $[1/R(M^{-1}), R(M)]$. |
| Corollary 8.2 (`cor:decay`) | `sphere_maximum_decay` | Asymptotic curvature lower bound $\liminf_{s \to \infty} s^2 L''(s) \ge c_M = \frac{7}{24}(1 - (\prod M_{ii})/R(M))$ (both in `EReal` and with explicit $\varepsilon$-threshold), quantitative polynomial decay $Q_s(M)/R(M)^s \le C s^{-c_M}$ and $O(s^{-c_M})$, and absence of atoms at both the upper endpoint $R(M)$ (for all nondiagonal positive-diagonal $M$) and the lower endpoint $1/R(M^{-1})$ (for all nondiagonal $M > 0$). |

[SpecGates.lean](PateAllOrders/SpecGates.lean) imports `Mathlib` alone and contains zero references to `PateAllOrders.*`. Every one of the **44 Spec-Gates** (`16` headline paper theorems + `28` component theorems) is locked by literal `rfl` equality in [Audit.lean](PateAllOrders/Audit.lean) (`spec_gate_*`) and proved in `Audit.verified_bundle`.

## Analytic proof guide (`v2.1.0` additions)

### Unified curvature & full-triangle resolvent slope (Theorems 1, 3, 4)

- [UnifiedMargin.lean](PateAllOrders/UnifiedMargin.lean) proves the unified scalar margin $\kappa(s) = \frac{1}{4(1+s+s^2)}$ for all $s > 0$ and the high-order margin $\frac{7s-3}{24(s+1)}$ for all $s \ge 1$.
- [UnifiedCurvature.lean](PateAllOrders/UnifiedCurvature.lean) lifts both margins through the tilted Bargmann–Fock variance identity to yield `unified_ray_theorem`, `high_curvature_lower`, and `unified_curvature_theorem`.
- [ResolventTriangle.lean](PateAllOrders/ResolventTriangle.lean) integrates the exact Green-function slice $G_s(a,b)$ over the full triangle $0 < a < b < \infty$ to establish `resolved_triangle` ($\log R - L'(s) \ge \int_0^\infty \frac{b g_M(b)}{2s+2b+1}\,db$).

### Real-weight sphere bounds (Corollary 6.1)

- [GammaAsymptotics.lean](PateAllOrders/GammaAsymptotics.lean) establishes polar integration for arbitrary positive weights (`polar_ray_moment`), Stirling asymptotics (`tendsto_log_Gamma_prefactor`), and the logarithmic Gamma-ratio upper bound (`GammaAsymp.gamma_ratio_log_bound`).
- [WeightedSphere.lean](PateAllOrders/WeightedSphere.lean) proves weighted sphere attainment (`R_ray_isGreatest`), asymptotic slope $\lim_{t\to\infty} L_\alpha(t)/t = \log R_\alpha(M)$, the two-point upper bound (`weighted_sphere_upper`), the lower bound with exact `rank = 1` characterization via circle averaging (`weighted_sphere_lower`), Corollary 6.1 (`weighted_sphere_corollary`), and the equal-weight specialization (`equal_weight_sphere_lower`).

### Negative exponents, reciprocity, entire extension, and Stieltjes moments (Theorem 5 & Section 8)

- [PosDefDet.lean](PateAllOrders/PosDefDet.lean) proves the complex Gaussian determinant integral (`posDef_gaussian_integral`), rank-one determinant updates, and the Tonelli Mellin–determinant identity (`mellin_determinant_ennreal`).
- [NegativeDomain.lean](PateAllOrders/NegativeDomain.lean) proves exact rank-domain characterization (`spanRank_eq_submatrix_rank`, `Hdet_exponential_decay`, `mellin_determinant_eq`, `not_integrable_of_not_rankDomain`, `ray_integrable_iff`, `tStar_eq_one_of_posDef`).
- [NegativeConvexity.lean](PateAllOrders/NegativeConvexity.lean) proves Proposition 8.1 (`conditional_centering`) via conditional centering of the log-determinant integral and deduces strict negative-exponent ray curvature (`rayLog_neg_curvature`).
- [NegativeDual.lean](PateAllOrders/NegativeDual.lean) proves holomorphic strip continuation and real analyticity (`rayLog_analyticOnNhd`), exact origin derivatives (`origin_curvature`), Theorem 5 Part 1 (`ray_negative_theorem`), matrix-inversion reciprocity on the overlap strip (`normalized_reciprocal_strip`), and global entire continuation & reciprocity (`entire_reciprocity_theorem`).
- [MomentRepresentations.lean](PateAllOrders/MomentRepresentations.lean) proves Weierstrass/compact-support moment uniqueness, positive real moment extension and $\nu(\{0\}) = 0$ (`representing_positive_real_moments`), negative real moments via global Taylor series of $R^{-z} F_M(z)$ and Tonelli, Corollary 8.1 (`reciprocal_representation_theorem`), and Corollary 8.2 (`sphere_maximum_decay_theorem` and `sphere_minimum_no_atom`) via clipping, stochastic dominance, `high_curvature_lower`, and double monotone integration.

## Verification

Full quadruple-kernel verification (`lean4 --wfail`, `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `leanchecker --fresh`, and independent Rust `nanoda_bin`) is executed via `python3 check_lean.py --require-complete --fresh` and recorded in `audit/PASS_4K_READY.md` and `PASS_4K_READY`.
