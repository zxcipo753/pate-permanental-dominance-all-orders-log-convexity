# PASS_4K_READY — `PateAllOrders` (100% End-to-End Quadruple-Kernel Lean 4 + Rust `nanoda_bin`)

- **Paper**: *Log-Convexity of Normalized Complex Gaussian Moments and Resolution of the Pate, Yuan–Parrilo, and Sphere Permanental Conjectures in All Orders and All Dimensions* (`v1.1.0`, zero-tail resolution for all $m \ge 1, d \ge 1, s \ge 0$).
- **Status**: **4/4 QUADRUPLE-KERNEL PASS — ZERO ERRORS, ZERO WARNINGS, ZERO FORBIDDEN CONSTRUCTS**.
- **Verified Date (UTC)**: `2026-12-16` (remote host `dedicated Linux x86_64 server`, 8 vCPUs, 50 GiB RAM).
- **Local Sync Path**: `lean/audit/`
- **Remote Path**: `dedicated Linux x86_64 server:lean/`

## Toolchain & Source Inventory

| Field | Value |
| :--- | :--- |
| Lean 4 version | `4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) |
| Mathlib revision | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| `lake-manifest.json` SHA-256 | `2d3ee2fccfad378b3904e24a8e0a9fd10880c779da47ced7d5a50b379aacaf31` |
| `PateAllOrders/SpecGates.lean` SHA-256 | `92e051893e9fda5a53abc1f4a905b9131bfeb457bc792c08bcf3f6a0d4c811c5` |
| Lean options | `autoImplicit = false`, `relaxedAutoImplicit = false` |
| Reachable acyclic `.lean` modules | `210` (`23,626` source lines) |
| Headline paper theorems proved | `7 / 7` (`unproved_paper_statements: []`) |
| Component theorems proved | `28 / 28` |
| Immutable native Mathlib `rfl` Spec-Gates | `35 / 35` (all in `PateAllOrders.Audit.verified_bundle`) |
| Explicit audited theorem declarations | `1,460 / 1,460` |
| Forbidden constructs (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `set_option linter.`) | `0` |
| Permitted axioms (across all 1,460 targets & full export) | `Classical.choice`, `Quot.sound`, `propext` ONLY |

## Headline Paper Theorems Covered (7/7 Unrestricted, Native Mathlib `rfl` Spec-Gates)

1. `PateAllOrders.real_log_convexity` (`SpecGate.real_log_convexity`) — Theorem 1: convexity of $L(t) = \log Q_t$ on $[0,\infty)$ for all $m, d \ge 1$ and positive-diagonal Gram matrices.
2. `PateAllOrders.quantitative_curvature` (`SpecGate.quantitative_curvature`) — Theorem 1: continuity on $[0,\infty)$, smoothness on $(0,\infty)$, affine equality when diagonal, $C(s) \to 1/24$, integrability and sign of all deficits $D_i(s)$ with exact iff criterion, and quantitative lower bounds $L''(s) \ge \kappa(s) D(s) \ge 0$ with strictness off-diagonal.
3. `PateAllOrders.pate_all_orders` (`SpecGate.pate_all_orders`) — Theorem 2: Pate's inequality $\operatorname{per}(J_k \otimes M) \ge (k!)^m P^k$ and all integer midpoint inequalities $Q_k^2 \le Q_{k-1} Q_{k+1}$ for all $m \ge 1$, all `M.PosSemidef`, and all $k \ge 1$, including zero diagonal entries and exact biconditional strictness.
4. `PateAllOrders.yuan_parrilo` (`SpecGate.yuan_parrilo`) — Theorem 2: both Yuan–Parrilo sphere bounds $\frac{m!}{m^m} R(M) \le P \le R(M)$, rank-one equality characterization for positive diagonal, and $P \le Q_2/P \le R(M)$ with exact biconditional strictness.
5. `PateAllOrders.real_comparisons` (`SpecGate.real_comparisons`) — Theorems 2 & 4: real supermultiplicativity $Q_{x+y} \ge Q_x Q_y$, $Q_{s+1} \ge P Q_s$, $Q_t \ge P^t$, $Q_{s+1}/Q_s \ge Q_2/P$, $Q_y \le R(M)^{y-x} Q_x$, and $L'(s) \le \log R(M)$, all with exact strictness characterizations.
6. `PateAllOrders.fixed_positive_rays` (`SpecGate.fixed_positive_rays`) — Theorem 3: convexity and quantitative curvature bound along every fixed positive ray $\alpha_i > 0$, with positive curvature iff $M$ is nondiagonal.
7. `PateAllOrders.resolvent_slope` (`SpecGate.resolvent_slope`) — Theorem 4: independent matrix-resolvent proof of $\log R(M) - L'(s) \ge \frac{1}{2} e^{-4} 4^{-2s} \int_1^2 g_M(b)\,db \ge 0$, exact positivity criterion off-diagonal (singular matrices included), and $Q_b \le R(M)^{b-a} Q_a$ with exact equality criterion.

Plus 28/28 component theorems (including `monomial_pairing`, `gaussian_matching` with zero imaginary part, `sphere_limit_and_equality` with sphere maximum attainment `IsGreatest`, `polar_integration`, Section 8 `first_center` with equality iff, `zero_entry_case`, `extreme_grams`, `log_variance`, `ray_variance_identity`, etc.) combined in `PateAllOrders.Audit.verified_bundle`.

## Quadruple-Kernel Verification Results

| Check / Kernel | Result | Wall Time | Details |
| :--- | :--- | ---: | :--- |
| Static source & Spec-Gate audit (`check_lean.py --require-complete`) | **PASS** | — | 210 files, 23,626 lines, 35/35 `rfl` gates, 7/7 paper proofs, 0 forbidden |
| Kernel 1: `lake --wfail build PateAllOrders` + fresh `#print axioms` | **PASS** | `369.40s` | `0` errors, `0` warnings; `1,460/1,460` targets `[Classical.choice, Quot.sound, propext]` only |
| Proof export (`leanexport` v3.1.0, format 3.1.0) | **PASS** | `100.57s` | `75,480` decls (`58,250` thms, `13,617` defs, `3` axioms), `646,209,601` B (`12,034,023` lines) |
| Kernel 2: `leanchecker --from-export` | **PASS** | `248.71s` | Exit code `0` — `Lean default kernel accepts the solution` |
| Kernel 3: `leanchecker-paranoid --from-export` | **PASS** | `320.28s` | Exit code `0` — `Lean default kernel accepts the solution` |
| Kernel 4: Rust `nanoda_bin` (8 threads) | **PASS** | `45.26s` | Exit code `0` — `Checked 75480 declarations with no errors` |
| Total end-to-end verification (`check_lean.py`) | **PASS** | `1201.56s` | All audit reports & deterministic gzip archive written |

## Artifact Digests

- Raw NDJSON export SHA-256: `ef968c3bc44bc5e128d784e32d88a711745c6d3e4fa849c6be6a59e203a0d206`
- Gzip archive `pate_all_orders_export.ndjson.gz` (`98,265,828` bytes) SHA-256: `4147f11e70a80c6a219133b87b9d93744cffd6e313abcce45dd513106e8cc742`
- Reports included: `lean_audit_report.json`, `nanoda_report.txt`, `axioms_report.txt`, `leanchecker_report.txt`, `leanchecker_paranoid_report.txt`, `check_lean_4k.log`, `COVERAGE.md`.

## Handoff Note

Ready for the parent's mandatory Post-4K `Astra max` Spec-Gate Fidelity Audit and `+0.1.0` (`v1.2.0`) release workflow. No GitHub push or Zenodo upload was performed.
