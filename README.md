# Log-Convexity of Normalized Complex Gaussian Moments and the Permanent Conjectures of Pate and Yuan–Parrilo

[![Lean 4 Quadruple-Kernel Verified](https://img.shields.io/badge/Lean%204-4%2F4%20Kernels%20%2B%20nanoda__bin-brightgreen)](lean/audit/PASS_4K_READY.md)

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)  
Version 2.0.0 · December 18, 2026 · [Zenodo concept DOI 10.5281/zenodo.25179035](https://doi.org/10.5281/zenodo.25179035) · [Lean 4 formalization](lean/)

## Results

Let $M=(v_i^*v_j)_{i,j=1}^m$ be a complex Hermitian positive semidefinite Gram matrix. For a standard complex Gaussian vector $Z$, put $f(z)=\prod_i v_i^*z$ and

$$
Q_s=\frac{\mathbb E|f(Z)|^{2s}}{\Gamma(1+s)^m},\qquad Q_0=1,\qquad
P=\operatorname{per}(M),\qquad R(M)=\max_{\|z\|^2=m}|f(z)|^2.
$$

1. **Real log-convexity.** For nonzero forms, $L=\log Q$ is convex on $[0,\infty)$, with $L''(s)>0$ for all $s>0$ exactly when $M$ is nondiagonal. Theorem 1 bounds curvature by a sum of tilted inverse-moment deficits. Its unified coefficient is $\kappa(s)=1/(4(1+s+s^2))$ for all $s>0$ (with $\kappa(s)\to 1/4$ as $s\downarrow 0$ and $s^2\kappa(s)\to 1/4$ as $s\to\infty$).
2. **Permanents and the sphere.** In every order and rank, $Q_{x+y}\ge Q_xQ_y$ for $x,y\ge0$ and $Q_k=\operatorname{per}(J_k\otimes M)/(k!)^m\ge P^k$ for integers $k\ge1$. This proves Pate's all-ones tensor inequality. The upper bound $P\le R(M)$ completes the Yuan–Parrilo sandwich, whose lower bound was known. Theorem 2 gives equality cases, including zero rows. The general Liang–So–Zhang conjecture for two arbitrary factors is outside the result.
3. **Fixed positive rays.** Theorem 3 gives log-convexity with exponents $s_i=t\alpha_i$ for fixed $\alpha_i>0$ and separate factors $\Gamma(1+s_i)$. Each coordinate uses the curvature bound for its own exponent.
4. **Slope and strictness.** Theorem 4 proves $L'(s)\le\log R(M)$ independently by matrix resolvents with the strengthened full-triangle gap factor $b/(2s+2b+1)$, positive for every nondiagonal $M$ with positive diagonal.
5. **Negative exponents, reciprocity, and endpoint decay.** Theorem 5 and Section 8 extend normalized log-convexity to the entire open integrability interval of negative exponents, establish full-rank reciprocity $Q_s(M)=Q_{-1-s}(M^{-1})/\det M$ and entire extension of $Q_s(M)$, add positive real-weight sphere bounds (Corollary 6.1), and prove unconditional power-law endpoint decay ruling out boundary atoms (Corollaries 8.2–8.3). Note: the core Theorems 1–4 and all original bounds are 100% Lean 4 quadruple-kernel verified in `lean/`; the newly added strengthened constants, Corollary 6.1, Theorem 5, and Section 8 are currently proved analytically in the manuscript (Appendix B.7 records the exact formalization boundary).

## Build and verification

Build `main.tex` with Tectonic. The standalone verifier requires Python 3.9 or later and only the standard library.

```sh
tectonic main.tex
python3 -I -B -W error verify.py
python3 -O -I -B -W error verify.py --mode all
```

Every mode runs the full calculation. The names are `quick`, `standard` (default), `full`, `neg_controls`, `selfcheck` and `all`. Each emits the same compact, sorted ASCII JSON object followed by one LF. A failed check raises `Rejected` even under `-O`.

The following command reports the byte count and SHA-256 of standard output with and without the final LF.

```sh
python3 -O -I -W error -B verify.py --mode all | python3 -I -B -c '
import hashlib, json, sys
raw = sys.stdin.buffer.read()
report = json.loads(raw)
payload = raw.removesuffix(b"\n")
print("canonical_bytes=" + str(len(raw)))
print("canonical_sha256=" + hashlib.sha256(raw).hexdigest())
print("canonical_bytes_without_lf=" + str(len(payload)))
print("canonical_sha256_without_lf=" + hashlib.sha256(payload).hexdigest())
print("negative_controls=" + str(report["negative_controls"]))
print(report["status"])'
```

```text
canonical_bytes=15274
canonical_sha256=b3d54e60e364297556cb8a88c69d4272448568756e316a2fa69c613388c3cd3e
canonical_bytes_without_lf=15273
canonical_sha256_without_lf=807d3b4d72d582975b041511dd0511daeb0031d74a6a8bb4d08309a3714d741a
negative_controls=133
PASS
```

## Scope of the exact calculations

The proofs of Theorems 1–4 are purely analytic. Section 9 explains how `verify.py` checks the following finite calculations with integers and rational numbers.

- 64 symbolic identities, including the gamma equation, residual energy, radial margin, pair-series transformation and resolvent subtraction. The weak operator acts on $U_0=X\beta(X\bar X)$ with the Taylor polynomial substituted for $\beta$. There are six scalar sign checks, 49 endpoint comparisons and 5,850 rational branch evaluations, including 1,911 below one.
- For the inverse shift, the verifier starts with $r_0=1$ and iterates $r_j=r_{j-1}(s+j-1)/(s+j)$. At all nine indices $j=0,\ldots,8$ it compares with $s/(s+j)$ and expands the two rising factorials to check $(1+s)_j r_j=(s)_j$.
- 40 coincident-factor, 30 equal-pair and 30 unequal-ray enclosures, 12 integer cross-checks, 80 falling-series terms, two worked enclosures and two counterexamples to extending $D(s)/(12s^2)$ below one.
- 42 real symmetric resolvents of orders 2, 3, 4, 5, 8, 10 and 13 at shifts $a=1/4,1,7/2$. Exact inversion checks the strict harmonic Jensen bound, the directional contraction $\sum_i(\mathbf{1}^*N)_i h_i=m-a\mathbf{1}^*h$, polarization and the simplification $-(HN)_{ii}h_i=(ad_i-1)h_i$.
- One Hermitian example with unit diagonal, $M_{12}=(3+4\mathrm{i})/10$ and $z=(1+2\mathrm{i},3-\mathrm{i})^{\mathsf T}$. At the same three shifts, the verifier checks strict harmonic Jensen, Hermitian polarization and the real value of the column contraction.
- For each complex coordinate, the substitution $z_i\mapsto z_i(1+\varepsilon)$ holds $\bar z$ fixed and uses $\varepsilon^2=0$ over $\mathbb Q(\mathrm{i})$. The coefficients give $R_i(z^*M^{-1}z)=(\mathbf{1}^*N)_i$ and $R_iN=NE_{ii}$ entry by entry. In all six combinations of coordinate and shift, direct inversion in dual numbers checks $R_i h=-HNE_{ii}h$ and $R_i h_i=(ad_i-1)h_i$. A real block inverse independently checks the constant term of $H$.
- 729 formal rational substitutions check the subtraction of the resolvent equations. They do not evaluate expectations.
- Two independent cycle expansions for orders 7, 8, 9, 10 and 12, with 180 coefficient comparisons, 160 moments, 120 midpoint tests and 20 sphere witnesses. Orthogonal extensions of pairs give 144 more midpoint tests.
- 57 derivative levels in seven Gaussian-integer polynomial families, compared with direct multiplication and Ryser permanents.

The JSON includes 133 distinct diagnostics, from `NC-001` through `NC-133`. The complex example rejects swapping the diagonal factors (`NC-125`), using a row sum in the quadratic derivative (`NC-130`), using $E_{ii}N$ (`NC-131`), contracting the row sums (`NC-132`) and substituting $N^{\mathsf T}$ in $-(HN)_{ii}h_i$ (`NC-133`). The domain, integration and limit arguments are proved in the manuscript.

## Formal verification in Lean 4

The companion [`lean/`](lean/) directory contains a complete end-to-end Lean 4 formalization (`leanprover/lean4:v4.35.0`, Mathlib `56a00585`) across **210 `.lean` files (23,626 lines)** covering all **7 unrestricted headline theorems** (Theorems 1–4 plus all equality/strictness characterizations), **28 component theorems**, and **35 immutable native Mathlib `rfl` Spec-Gates** (`PateAllOrders.Audit.verified_bundle`), with `0 sorry`, `0 admit`, `0 custom axioms`, `0 native_decide`, and `0 warnings`, with all **1,460 declarations** depending solely on `[propext, Classical.choice, Quot.sound]`.

All **75,480 exported declarations** pass four independent kernels (`lean/audit/PASS_4K_READY.md`):
- `lake --wfail build PateAllOrders` — PASS (`0` warnings)
- `leanchecker --from-export` — PASS
- `leanchecker-paranoid --from-export` — PASS
- Independent Rust kernel `nanoda_bin` — PASS (`75,480` declarations, `0` errors; raw NDJSON SHA-256 `ef968c3bc44bc5e128d784e32d88a711745c6d3e4fa849c6be6a59e203a0d206`)

The compressed proof export archive (`pate_all_orders_export.ndjson.gz`, 98,265,828 bytes, SHA-256 `4147f11e70a80c6a219133b87b9d93744cffd6e313abcce45dd513106e8cc742`) is attached as a GitHub Release `v1.2.0` asset.

## Author Contributions and Use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.

## License

The verification code is available under the [MIT License](https://opensource.org/license/mit).
