# Log-Convexity of Normalized Complex Gaussian Moments and Resolution of the Pate and Yuan–Parrilo Permanental Conjectures

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)  
December 14, 2026

## Results

Let $M=(v_i^*v_j)_{i,j=1}^m$ be a complex Hermitian positive semidefinite Gram matrix. For a standard complex Gaussian vector $Z$, put $f(z)=\prod_i v_i^*z$ and

$$
Q_s=\frac{\mathbb E|f(Z)|^{2s}}{\Gamma(1+s)^m},\qquad Q_0=1,\qquad
P=\operatorname{per}(M),\qquad R(M)=\max_{\|z\|^2=m}|f(z)|^2.
$$

1. **Real log-convexity.** For nonzero forms, $L=\log Q$ is convex on $[0,\infty)$, with $L''(s)>0$ for all $s>0$ exactly when $M$ is nondiagonal. Theorem 1 bounds curvature by a sum of tilted inverse-moment deficits. Its coefficient is $1/(12s^2)$ for $s\ge1$ and $C(s)$ for $0<s<1$, with $C(s)\to1/24$ at zero.
2. **Permanents and the sphere.** In every order and rank, $Q_{x+y}\ge Q_xQ_y$ for $x,y\ge0$ and $Q_k=\operatorname{per}(J_k\otimes M)/(k!)^m\ge P^k$ for integers $k\ge1$. This proves Pate's all-ones tensor inequality. The upper bound $P\le R(M)$ completes the Yuan–Parrilo sandwich, whose lower bound was known. Theorem 2 gives equality cases, including zero rows. The general Liang–So–Zhang conjecture for two arbitrary factors is outside the result.
3. **Fixed positive rays.** Theorem 3 gives log-convexity with exponents $s_i=t\alpha_i$ for fixed $\alpha_i>0$ and separate factors $\Gamma(1+s_i)$. Each coordinate uses the curvature bound for its own exponent.
4. **Slope and strictness.** Theorem 4 proves $L'(s)\le\log R(M)$ independently by matrix resolvents. Its quantitative gap is positive for every nondiagonal $M$ with positive diagonal, including singular matrices.

## Build and verification

Build `main.tex` with Tectonic. The standalone verifier requires Python 3.9 or later and only the standard library.

```sh
tectonic main.tex
python3 -I -B -W error verify.py
python3 -O -I -B -W error verify.py --mode all
```

Every mode runs the full calculation. The names are `quick`, `standard` (default), `full`, `neg_controls`, `selfcheck` and `all`. Each emits the same compact, sorted ASCII JSON object followed by one LF. A failed check raises `Rejected` even under `-O`.

The following command reproduces the summary from the exact standard output, including the final LF in both the byte count and the digest.

```sh
python3 -O -I -W error -B verify.py --mode all | python3 -I -B -c '
import hashlib, json, sys
raw = sys.stdin.buffer.read()
report = json.loads(raw)
print("canonical_bytes=" + str(len(raw)))
print("canonical_sha256=" + hashlib.sha256(raw).hexdigest())
print("negative_controls=" + str(report["negative_controls"]))
print(report["status"])'
```

```text
canonical_bytes=14950
canonical_sha256=cb946578b6eaaa44bfda47e4dacd810a22143eefd3a9f45d98021019df781e93
negative_controls=129
PASS
```

The JSON object alone, excluding the LF, is 14,949 bytes with SHA-256 `fa5c5da2a7bcb5e4b03d3675f4d0952d8b43547a5a712e91a6d1c2b3050b8b45`.

## Scope of the exact calculations

The proofs of Theorems 1–4 are purely analytic. Section 9 explains how `verify.py` checks the following finite calculations with integers and rational numbers.

- 64 symbolic identities, including the gamma equation, residual energy, radial margin, pair-series transformation and resolvent subtraction, plus 5,850 rational branch evaluations.
- 40 coincident-factor, 30 equal-pair and 30 unequal-ray enclosures, 12 integer cross-checks and two counterexamples to extending $D(s)/(12s^2)$ below one.
- 42 real resolvent matrices of orders 2, 3, 4, 5, 8, 10 and 13, one complex scaling example and 729 formal differential-equation substitutions.
- Two independent cycle expansions for orders 7, 8, 9, 10 and 12, with 180 coefficient comparisons, 120 midpoint tests and 20 sphere witnesses. Orthogonal extensions of pairs give 144 more midpoint tests.
- 57 derivative levels in seven Gaussian-integer polynomial families, compared with direct multiplication and Ryser permanents.

The JSON includes a distinct diagnostic for each prescribed negative control, from `NC-001` through `NC-129`. These checks cover the indicated identities and examples. The domain, integration and limit arguments are proved in the manuscript.

## Author Contributions and Use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.

## License

The verification code is available under the [MIT License](https://opensource.org/license/mit).
