# PateAllOrders

**All seven unrestricted propositions are proved in Lean.** Each theorem below has type `SpecGate.<name>` in [Main.lean](PateAllOrders/Main.lean), with exactly the hypotheses of its statement. No proof takes an additional conjecture, rank restriction, integrability assumption or differential equation as input.

## The seven paper statements

| Manuscript | Theorem in `PateAllOrders` | Scope |
| --- | --- | --- |
| Theorem 1 | `real_log_convexity` | Convexity of the log of the Gamma-normalized moment on the closed nonnegative half-line for every positive-diagonal Gram matrix. |
| Theorem 1 | `quantitative_curvature` | Smoothness for positive orders, the coefficient and its right limit at zero, the individual inverse moments and deficit signs, and the strict curvature bound for nondiagonal matrices. |
| Theorem 2 | `pate_all_orders` | Pate's power inequality and every integer midpoint inequality for every complex positive semidefinite matrix of positive order. A zero diagonal entry forces equality. With positive diagonal and a nondiagonal matrix, every midpoint is strict and the power bound is strict for `k > 1`. |
| Theorem 2 | `yuan_parrilo` | Both sphere bounds, rank-one equality in the lower bound for positive diagonal, and the refinement through the second moment ratio with its strictness criteria. |
| Theorems 2 and 4 | `real_comparisons` | For positive diagonal, real supermultiplicativity, one-step growth, real powers, ratio comparisons, the two-point upper bound and the slope bound, including their endpoint and strictness clauses. |
| Theorem 3 | `fixed_positive_rays` | Every fixed vector of positive weights, with the coefficient for each exponent, the weighted curvature lower bound, and the diagonal criterion for zero curvature. |
| Theorem 4 | `resolvent_slope` | The scalar gap, positivity of its integral exactly off the diagonal, the quantitative slope bound and the two-point comparison with equality for distinct endpoints exactly on the diagonal. Singular Gram matrices are included. |

[SpecGates.lean](PateAllOrders/SpecGates.lean) imports Mathlib alone. Its reviewed SHA-256 digest is unchanged. The statements use finite complex matrices and vector families, Mathlib's permanent, Kronecker product, rank, real powers, Gamma function, Lebesgue integrals, derivatives and filters. Each Gaussian coordinate has density `exp (−‖z‖²) / π` with respect to Lebesgue measure. The sphere maximum `R` is the unit-sphere supremum multiplied by `m^m`. Attainment on the sphere of squared radius `m` is proved separately.

The literal equalities proved by `rfl` check definitions. [Audit.lean](PateAllOrders/Audit.lean) also supplies `Audit.verified_bundle`, a conjunction of the **35 actual proofs** from `Main.lean`. The 28 component statements retain their original scope, including the hypotheses of any conditional reductions. The only change to [check_lean.py](check_lean.py) is the addition of auxiliary names for the full theorem audit.

## Analytic proof guide

Here `P` denotes a `Tilt.Model`. It contains the original Gram representation and arbitrary positive exponents. The measure `P.μ` retains the total mass of the tilted Gaussian, and `P.ν` is its probability normalization.

### Section 2. Form domain, radial identities and signs

- [TiltIBP.lean](PateAllOrders/TiltIBP.lean) proves integration by parts with smooth compact cutoffs supported away from the zero hyperplanes. The gauge controls both those hyperplanes and the tail at infinity. [TiltAdjoint.lean](PateAllOrders/TiltAdjoint.lean) proves the adjoint pairing and the derivative commutator.
- [FormGraph.lean](PateAllOrders/FormGraph.lean) closes the graph of the value and all complex antiholomorphic derivatives in a finite Hilbert sum of weighted `L²` spaces. The compactly supported twice continuously differentiable core is dense in this graph. [FormClosure.lean](PateAllOrders/FormClosure.lean) separately proves totality of the tests, density of the value projection and its injectivity (`closable`). [FormVariance.lean](PateAllOrders/FormVariance.lean) applies the commutator identity and `Forms.variance_test` to the actual log observable.
- [RadialIBP.lean](PateAllOrders/RadialIBP.lean) gives both normalized identities in `P.radial_ibp` for locally Lipschitz tests with the stated inverse growth at zero and polynomial growth at infinity. The proof approximates derivatives on compact intervals, uses absolute continuity there, then sends the endpoints to zero and infinity. Raising the exponent of one factor supplies the required polynomial moments. The smooth identities `P.radial_first` and `P.radial_second` are also available with explicit integrability conditions.
- [CircularSign.lean](PateAllOrders/CircularSign.lean) gives the sign for every nonnegative measurable radial test integrable against `‖r‖`, strictness for positive tests exactly when there is a nonorthogonal partner, and the normalized deficit identity. The proof in [RadialSign.lean](PateAllOrders/RadialSign.lean) removes the selected factor, represents a radial functional by an integral of a squared score, and extends positivity from compact tests. This proves the circular-averaging conclusion directly in the original Gaussian space. [RealDeficit.lean](PateAllOrders/RealDeficit.lean) proves `Fock.deficit_real` for arbitrary positive real exponents.

### Sections 3–5. The weighted variance bound

- [ShapeDerivative.lean](PateAllOrders/ShapeDerivative.lean), [BetaODE.lean](PateAllOrders/BetaODE.lean) and [BetaMoment.lean](PateAllOrders/BetaMoment.lean) prove the Gamma equation, differentiation in the shape parameter and the resulting identities. [ShapeBound.lean](PateAllOrders/ShapeBound.lean) proves the shape comparison by integration of a derivative bound. [RadialBonus.lean](PateAllOrders/RadialBonus.lean) combines it with `Radial.cancel_gamma` and the strict scalar margin.
- [ResidualEnergy.lean](PateAllOrders/ResidualEnergy.lean) identifies the solution in the closed form domain and gives the residual equation and exact contribution identity. [PriceComparison.lean](PateAllOrders/PriceComparison.lean) bounds the derivative and source terms of the regularized multiplier using the two square completions. [WeakCost.lean](PateAllOrders/WeakCost.lean) passes the estimate from the dense core to the residual. The multiplier and radial cost limits are justified under the integral.
- [TiltBound.lean](PateAllOrders/TiltBound.lean) proves `P.tilted_bound` for an arbitrary real center, with strict gain from any interacting pair. [RayCurvature.lean](PateAllOrders/RayCurvature.lean) rescales this estimate along a positive ray. The constant ray supplies the variance hypothesis of `Fock.curvature_assembly` in [CurvatureTheorems.lean](PateAllOrders/CurvatureTheorems.lean).

### Sections 6–7. Comparisons and the independent resolvent proof

- The real convexity theorem supplies the input to `pate_from_log`, `sphere_from_log` and `real_from_log`. The integer power and midpoint statements also handle vanishing diagonal entries.
- [MatrixScaling.lean](PateAllOrders/MatrixScaling.lean) proves the scaling inequality by the three-lines argument on the scaled row matrix `A`. The identity `A z = 1` eliminates the zero spectral modes. This treats singular covariance directly, without a positive-definite approximation.
- [StochasticDominance.lean](PateAllOrders/StochasticDominance.lean) proves comparison against the Gamma law for every bounded decreasing test on the positive half-line. Strictly decreasing tests give strict comparison exactly for a factor with a nonorthogonal partner. [StochasticIdentity.lean](PateAllOrders/StochasticIdentity.lean) uses bounded continuous approximants under the sum of Lebesgue measure and the tilted radial pushforward. The square-resolvent test is a specialization.
- [MatrixIBP.lean](PateAllOrders/MatrixIBP.lean) proves the directional matrix equation. [MatrixODE.lean](PateAllOrders/MatrixODE.lean) subtracts the reference equation and proves the sign of the remainder and the decay estimate. [MatrixLogIntegral.lean](PateAllOrders/MatrixLogIntegral.lean) proves absolute integrability and the logarithm representation. The Green function estimate gives the exact factor `exp(−4) · 4^(−2s) / 2`. [ResolventGrowth.lean](PateAllOrders/ResolventGrowth.lean) gives the endpoint and equality cases by the mean value theorem. The proof of `resolvent_slope` uses none of the other six paper theorems.

## Additional results and independent special cases

| Scope | Result | Lean entry points |
| --- | --- | --- |
| Every positive order and dimension, every natural multiplicity including zero | Monomial pairing, Gaussian matching, factorial normalization and reality of repeated permanents | `monomial_pairing`, `gaussian_matching` |
| All ranks | Polar formula with normalized angular measure, radial factor, limit of angular roots and `Q k ^ (1/k) → R` | `polar_integration`, `sphere_limit_and_equality`, `radialFactor_ratio`, `radialFactor_root` |
| All ranks | Lower sphere bound `m! R / m^m ≤ P` with equality precisely in rank one for positive diagonal | `Fock.sphere_lower`, `Fock.lower_equality` |
| All ranks at the first midpoint | `P² ≤ Q 2` with equality precisely for diagonal matrices or matrices with a zero diagonal entry | `first_center`, `first_center_all` |
| A zero diagonal entry | Vanishing at positive multiplicities, vanishing sphere maximum, and normalization at zero | `zero_entry_case` |
| Diagonal and rank-one matrices | Exact real moments for all nonnegative exponents, mixed moment formulas in their stated integrability ranges | `extreme_grams`, `Fock.mixed_diagonal`, `Fock.mixed_rank_one` |
| Rank at most four, or `2 rank ≤ m + 2`, or diagonal, or a zero diagonal entry | Pate power inequality at all positive integers and `P ≤ R`. For a positive diagonal and a nondiagonal matrix the power inequality is strict for `k ≥ 2` and `P < R` | `unconditional_power_ranges` |
| Positive diagonal and `2 rank ≤ m + 2` | All integer midpoint comparisons and integer supermultiplicativity | `low_rank_midpoints` |
| Positive diagonal and `2 rank ≤ m + 2` | Every successive ratio is at most `R`. When `rank < m`, the ratio bound and every midpoint inequality are strict. This includes the boundary `2 rank = m + 2` for `m ≥ 3`. | `successive_ratios`, `all_ratio_bounds`, `bFactor_strict` |
| Positive diagonal and `2 rank ≤ m + 1` | Real log-convexity on the closed half-line, strict for nondiagonal matrices | `small_rank_convexity` |
| All nonzero forms and positive real exponents | Continuity through zero, analyticity at positive parameters, and the exact variance identity on the uniform ray and on separate positive rays | `log_variance`, `ray_variance_identity`, `Fock.gamma_scale` |
| Diagonal with strictly positive entries | Slope equal to `log R`, equality in the two-point upper bound, vanishing resolvent gap and zero curvature on every positive ray | `diagonal_limits`, `Fock.diagonal_resolvent`, `Fock.diagonal_ray` |
| All ranks and positive real exponents | Integrability of the inverse moments, diagonal and rank-one deficit formulas, and the gamma law and zero deficit of any factor orthogonal to all others | `inverse_real_exponents`, `ray_deficits`, `isolated_factor` |
| All ranks, every positive integer exponent on the uniform ray | Nonnegativity of each deficit, strict exactly for a factor with a nonorthogonal partner | `inverse_integer`, `Bargmann.multiple_norm`, `Bargmann.power_criterion` |
| All positive radial parameters | Kernel integral and derivative, strict rational and square-root bounds, differentiable integral for `a`, `b = -u a′`, bounds for `a,b,c`, the cost inequality, the scalar margin and the right limit `C(s) → 1/24` | `gamma_kernel`, `radial_bounds`, `integrated_margin`, `curvature_coefficient` |

The first midpoint uses a two-copy trace decomposition, a gradient Gram matrix and polynomial rigidity. The integer deficit argument uses the creation operator adjoint and an induction on the multiplicity. These arguments are independent of the unrestricted convexity proof. The low-rank, combinatorial and Gaussian foundations include adapted MIT-licensed sources from the local rank-four project, rebuilt in this namespace with the same toolchain. See `LICENSE`.

Sections 8 and 9 of the manuscript include a separate coefficient-matrix presentation and worked rational enclosures, cyclic expansions and computational examples. The first midpoint and several exact families are covered above. The seven paper statements do not require a complete formalization of those additional calculations.

## Local verification

The project uses Lean `4.35.0` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Both implicit-variable options are disabled.

| Check | Result |
| --- | --- |
| `lake --wfail build PateAllOrders` | Passed, 9,257 jobs, zero warnings and zero errors. |
| `python3 check_lean.py --static-only --require-complete` | Passed, 7/7 paper proofs, 28 component proofs, 35 literal statement matches, 210 reachable modules, 23,626 Lean source lines and zero forbidden constructs. |
| Fresh import and `#print axioms` through `check_lean.check_axioms` | 1,460/1,460 declarations checked. 1,456 use `propext`, `Classical.choice` and `Quot.sound`. Four use only `propext` and `Quot.sound`. |
| Direct statement check | Lean accepted all 35 proofs as terms of their literal Mathlib propositions on a fresh import. |
| Isolated source build | All 210 project modules recompiled from identical sources using the pinned dependencies and an initially empty project build directory. The strict source audit passed again. The two fresh axiom reports matched byte for byte. |

Independent kernel replay is reserved for the Colab Lean 4 Factory. These local checks certify the stated Lean build and axiom inventory only.
