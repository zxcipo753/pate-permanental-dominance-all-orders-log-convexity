module

public import Mathlib

@[expose] public section

noncomputable section

namespace PateAllOrders.SpecGate

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

def real_log_convexity : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let L (t : ℝ) := Real.log (q t)
    ConvexOn ℝ (Set.Ici 0) L

def quantitative_curvature : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let L (t : ℝ) := Real.log (q t)
    let diag := ∀ i j, i ≠ j → M i j = 0
    let u (i : Fin m) (z : Fin d → ℂ) := ‖l i z‖^2 / (M i i).re
    let δ (s : ℝ) := (s^4+4*s^3-5*s+3)/(12*(s+2)*(s^2+5*s+5))
    let C (s : ℝ) := s/(s+1)/s^2 * min (s/(12*((s+2)/(s+1)))) (δ s)
    let w (s : ℝ) (z : Fin d → ℂ) := g z * ‖f z‖^(2*s)
    let D (i : Fin m) (s : ℝ) := 1-s*((∫ z, w s z / u i z) / (∫ z, w s z))
    let total (s : ℝ) := ∑ i, D i s
    ContinuousOn L (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) L ∧
    ContDiffOn ℝ ⊤ L (Set.Ioi 0) ∧
    (diag → ∀ s : ℝ, 0 ≤ s → L s = s * Real.log M.permanent.re) ∧
    Tendsto C (𝓝[>] 0) (𝓝 (1/24)) ∧
    ∀ s : ℝ, 0 < s →
      (∀ i, Integrable (fun z => w s z / u i z) ∧ 0 ≤ D i s ∧
        (0 < D i s ↔ ∃ j, i ≠ j ∧ M i j ≠ 0)) ∧
      (s < 1 → 0 < δ s ∧ 0 < C s) ∧
      let K := if s < 1 then C s else 1/(12*s^2)
      0 ≤ K * total s ∧ K * total s ≤ iteratedDeriv 2 L s ∧
      (¬ diag → 0 < K * total s ∧ K * total s < iteratedDeriv 2 L s)

def pate_all_orders : Prop :=
  ∀ m : ℕ, 0 < m → ∀ M : Matrix (Fin m) (Fin m) ℂ, M.PosSemidef →
    let F (k : ℕ) := ((fun _ _ => 1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M).permanent.re
    let Q (k : ℕ) := F k / (k.factorial:ℝ)^m
    let P := M.permanent.re
    let diag := ∀ i j, i ≠ j → M i j = 0
    let pd := ∀ i, 0 < (M i i).re
    ∀ k : ℕ, 1 ≤ k →
      (k.factorial:ℝ)^m * P^k ≤ F k ∧ Q k^2 ≤ Q (k-1)*Q (k+1) ∧
      ((k.factorial:ℝ)^m * P^k < F k ↔ pd ∧ ¬diag ∧ 1 < k) ∧
      (Q k^2 < Q (k-1)*Q (k+1) ↔ pd ∧ ¬diag)

def yuan_parrilo : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let P := M.permanent.re
    let R := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ,
      (∑ j, ‖z j‖^2) = 1 ∧ ‖f z‖^2 = r}
    let F (k : ℕ) := ((fun _ _ => 1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M).permanent.re
    let Q (k : ℕ) := F k / (k.factorial:ℝ)^m
    let diag := ∀ i j, i ≠ j → M i j = 0
    (m.factorial:ℝ)/(m:ℝ)^m * R ≤ P ∧ P ≤ R ∧
    ((∀ i, 0 < (M i i).re) →
      ((m.factorial:ℝ)/(m:ℝ)^m * R = P ↔ M.rank = 1) ∧
      P ≤ Q 2/P ∧ Q 2/P ≤ R ∧ (P < Q 2/P ↔ ¬diag) ∧ (Q 2/P < R ↔ ¬diag))

def real_comparisons : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let L (t : ℝ) := Real.log (q t)
    let P := M.permanent.re
    let R := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ,
      (∑ j, ‖z j‖^2) = 1 ∧ ‖f z‖^2 = r}
    let F (k : ℕ) := ((fun _ _ => 1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M).permanent.re
    let Q (k : ℕ) := F k / (k.factorial:ℝ)^m
    let diag := ∀ i j, i ≠ j → M i j = 0
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → q x * q y ≤ q (x+y) ∧
      (q x * q y < q (x+y) ↔ ¬diag ∧ 0 < x ∧ 0 < y)) ∧
    (∀ s : ℝ, 0 ≤ s → P * q s ≤ q (s+1) ∧
      (P * q s < q (s+1) ↔ ¬diag ∧ 0 < s)) ∧
    (∀ t : ℝ, 1 ≤ t → P^t ≤ q t ∧ (P^t < q t ↔ ¬diag ∧ 1 < t)) ∧
    (∀ s : ℝ, 1 ≤ s → Q 2/P ≤ q (s+1)/q s ∧
      (Q 2/P < q (s+1)/q s ↔ ¬diag ∧ 1 < s)) ∧
    (∀ x y : ℝ, 0 ≤ x → x ≤ y → q y ≤ R^(y-x) * q x ∧
      (q y < R^(y-x) * q x ↔ ¬diag ∧ x < y)) ∧
    (∀ s : ℝ, 0 < s → deriv L s ≤ Real.log R ∧ (¬diag → deriv L s < Real.log R)) ∧
    P ≤ Q 2/P ∧ Q 2/P ≤ R ∧ (P < Q 2/P ↔ ¬diag) ∧ (Q 2/P < R ↔ ¬diag)

def fixed_positive_rays : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    ∀ α : Fin m → ℝ, (∀ i, 0 < α i) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let w (t : ℝ) (z : Fin d → ℂ) := g z * ∏ i, ‖l i z‖^(2*(t*α i))
    let L (t : ℝ) := Real.log ((∫ z, w t z) / ∏ i, Real.Gamma (1+t*α i))
    let diag := ∀ i j, i ≠ j → M i j = 0
    let u (i : Fin m) (z : Fin d → ℂ) := ‖l i z‖^2 / (M i i).re
    let δ (s : ℝ) := (s^4+4*s^3-5*s+3)/(12*(s+2)*(s^2+5*s+5))
    let C (s : ℝ) := s/(s+1)/s^2 * min (s/(12*((s+2)/(s+1)))) (δ s)
    let D (t : ℝ) (i : Fin m) := 1-t*α i*((∫ z, w t z / u i z) / (∫ z, w t z))
    let K (t : ℝ) (i : Fin m) := if 1 ≤ t*α i then 1/(12*t^2) else (α i)^2*C (t*α i)
    ConvexOn ℝ (Set.Ici 0) L ∧ ∀ t : ℝ, 0 < t →
      (∀ i, 0 ≤ D t i ∧ 0 ≤ K t i*D t i) ∧
      (∑ i, K t i*D t i) ≤ iteratedDeriv 2 L t ∧
      (0 < iteratedDeriv 2 L t ↔ ¬diag) ∧ (diag → iteratedDeriv 2 L t = 0)

def resolvent_slope : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let L (t : ℝ) := Real.log (q t)
    let R := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ,
      (∑ j, ‖z j‖^2) = 1 ∧ ‖f z‖^2 = r}
    let diag := ∀ i j, i ≠ j → M i j = 0
    let u (i : Fin m) (z : Fin d → ℂ) := ‖l i z‖^2 / (M i i).re
    let w (s : ℝ) (z : Fin d → ℂ) := g z * ‖f z‖^(2*s)
    let gap (s b : ℝ) := m * ((∫ t in Set.Ioi (0:ℝ), t^s * Real.exp (-t) / (t+b)^2) /
        Real.Gamma (1+s)) -
      ∑ i, (∫ z, w s z / (u i z+b)^2) / (∫ z, w s z)
    (∀ s : ℝ, 0 < s →
      let G := ∫ b in (1:ℝ)..2, gap s b
      (∀ b, 0 < b → 0 ≤ gap s b) ∧ 0 ≤ G ∧ (0 < G ↔ ¬diag) ∧
      1/2 * Real.exp (-4) * (4:ℝ)^(-2*s) * G ≤ Real.log R - deriv L s ∧
      (diag → deriv L s = Real.log R)) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → q b ≤ R^(b-a)*q a ∧
      (a < b → (q b = R^(b-a)*q a ↔ diag)))

def monomial_pairing : Prop :=
  ∀ d : ℕ, ∀ a b : Fin d → ℕ,
    (∫ z : Fin d → ℂ, (∏ j, ((Real.exp (-(‖z j‖^2)) / π : ℝ) : ℂ)) *
      (∏ j, z j ^ a j) * star (∏ j, z j ^ b j)) =
      if a = b then ((∏ j, (a j).factorial : ℕ) : ℂ) else 0

def gaussian_matching : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let F (k : ℕ) := ((fun _ _ => 1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M).permanent.re
    let Q (k : ℕ) := F k / (k.factorial:ℝ)^m
    let P := M.permanent.re
    q 0 = 1 ∧ q 1 = P ∧
    ∀ k : ℕ, (∫ z, g z * ‖f z‖^(2*(k:ℝ))) = F k ∧ q k = Q k ∧
      (((fun _ _ => 1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M).permanent.im = 0)

def sphere_limit_and_equality : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let R := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ,
      (∑ j, ‖z j‖^2) = 1 ∧ ‖f z‖^2 = r}
    let F (k : ℕ) := ((fun _ _ => 1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M).permanent.re
    let Q (k : ℕ) := F k / (k.factorial:ℝ)^m
    let P := M.permanent.re
    IsGreatest {r : ℝ | ∃ z : Fin d → ℂ, (∑ j, ‖z j‖^2) = m ∧ ‖f z‖^2 = r} R ∧
    (m.factorial:ℝ)/(m:ℝ)^m * R ≤ P ∧
    ((∀ i, 0 < (M i i).re) → ((m.factorial:ℝ)/(m:ℝ)^m * R = P ↔ M.rank = 1)) ∧
    Tendsto (fun k : ℕ => Q k ^ (k⁻¹:ℝ)) atTop (𝓝 R) ∧
    ((∀ k, 1 ≤ k → P^k ≤ Q k) → P ≤ R)

def polar_integration : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let F (k : ℕ) := ((fun _ _ => 1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M).permanent.re
    let Q (k : ℕ) := F k / (k.factorial:ℝ)^m
    let μ := (volume.map (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)).symm).toSphere
    let a (k : ℕ) := (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1,
      (‖f x.val.ofLp‖^2)^k ∂μ) / μ.real Set.univ
    (∀ k : ℕ, Q k = ((d.ascFactorial (k*m):ℝ)/(k.factorial:ℝ)^m) * a k) ∧
    Tendsto (fun k : ℕ => a k ^ (k⁻¹:ℝ)) atTop
      (𝓝 (sSup {r : ℝ | ∃ z : Fin d → ℂ, (∑ j, ‖z j‖^2) = 1 ∧ ‖f z‖^2 = r}))

def first_center : Prop :=
  ∀ m : ℕ, 0 < m → ∀ M : Matrix (Fin m) (Fin m) ℂ, M.PosSemidef →
    let F (k : ℕ) := ((fun _ _ => 1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M).permanent.re
    let Q (k : ℕ) := F k / (k.factorial:ℝ)^m
    let P := M.permanent.re
    let diag := ∀ i j, i ≠ j → M i j = 0
    P^2 ≤ Q 2 ∧ (Q 2 = P^2 ↔ diag ∨ ∃ i, M i i = 0)

def zero_entry_case : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let R := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ,
      (∑ j, ‖z j‖^2) = 1 ∧ ‖f z‖^2 = r}
    let F (k : ℕ) := ((fun _ _ => 1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M).permanent.re
    let Q (k : ℕ) := F k / (k.factorial:ℝ)^m
    let P := M.permanent.re
    (∃ i, M i i = 0) →
    P = 0 ∧ R = 0 ∧ (∀ s : ℝ, q s = if s = 0 then 1 else 0) ∧
    (∀ k : ℕ, 1 ≤ k → F k = 0 ∧ Q k = 0)

def extreme_grams : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let R := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ,
      (∑ j, ‖z j‖^2) = 1 ∧ ‖f z‖^2 = r}
    let P := M.permanent.re
    let diag := ∀ i j, i ≠ j → M i j = 0
    (diag → R = P ∧ ∀ s : ℝ, 0 ≤ s → q s = P^s) ∧
    (M.rank = 1 → ∀ s : ℝ, 0 ≤ s →
      q s = (∏ i, (M i i).re)^s * Real.Gamma (1+m*s) / Real.Gamma (1+s)^m)

def log_variance : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let L (t : ℝ) := Real.log (q t)
    let Y (z : Fin d → ℂ) := Real.log (‖f z‖^2)
    ContinuousOn L (Set.Ici 0) ∧ AnalyticOnNhd ℝ L (Set.Ioi 0) ∧
    ∀ s : ℝ, 0 < s →
      let Z := ∫ z, g z * ‖f z‖^(2*s)
      let mean := (∫ z, g z * (Y z * Real.exp (s * Y z))) / Z
      0 < Z ∧ iteratedDeriv 2 L s =
        (∫ z, g z * ((Y z - mean)^2 * Real.exp (s * Y z))) / Z -
          m * iteratedDeriv 2 (fun t => Real.log (Real.Gamma (1+t))) s

def unconditional_power_ranges : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let P := M.permanent.re
    let R := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ,
      (∑ j, ‖z j‖^2) = 1 ∧ ‖f z‖^2 = r}
    let F (k : ℕ) := ((fun _ _ => 1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M).permanent.re
    let Q (k : ℕ) := F k / (k.factorial:ℝ)^m
    let diag := ∀ i j, i ≠ j → M i j = 0
    (M.rank ≤ 4 ∨ 2*M.rank ≤ m+2 ∨ diag ∨ ∃ i, M i i = 0) →
    (∀ k, P^k ≤ Q k) ∧ P ≤ R ∧
    ((∀ i, 0 < (M i i).re) → ¬diag → P < R ∧ ∀ k : ℕ, 2 ≤ k → P^k < Q k)

def small_rank_convexity : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let L (t : ℝ) := Real.log (q t)
    let diag := ∀ i j, i ≠ j → M i j = 0
    2*M.rank ≤ m+1 →
    ConvexOn ℝ (Set.Ici 0) L ∧ (¬diag → StrictConvexOn ℝ (Set.Ici 0) L)

def low_rank_midpoints : Prop :=
  ∀ m : ℕ, 0 < m → ∀ M : Matrix (Fin m) (Fin m) ℂ, M.PosSemidef →
    (∀ i, 0 < (M i i).re) →
    let F (k : ℕ) := ((fun _ _ => 1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M).permanent.re
    let Q (k : ℕ) := F k / (k.factorial:ℝ)^m
    2*M.rank ≤ m+2 → (∀ k, Q (k+1)^2 ≤ Q k * Q (k+2)) ∧
      (∀ i j, Q i * Q j ≤ Q (i+j))

def growth_from_convexity : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let L (t : ℝ) := Real.log (q t)
    let P := M.permanent.re
    let R := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ,
      (∑ j, ‖z j‖^2) = 1 ∧ ‖f z‖^2 = r}
    let F (k : ℕ) := ((fun _ _ => 1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M).permanent.re
    let Q (k : ℕ) := F k / (k.factorial:ℝ)^m
    let diag := ∀ i j, i ≠ j → M i j = 0
    ConvexOn ℝ (Set.Ici 0) L →
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → q x * q y ≤ q (x+y) ∧
      (q x * q y < q (x+y) ↔ ¬diag ∧ 0 < x ∧ 0 < y)) ∧
    (∀ s : ℝ, 0 ≤ s → P * q s ≤ q (s+1) ∧
      (P * q s < q (s+1) ↔ ¬diag ∧ 0 < s)) ∧
    (∀ t : ℝ, 1 ≤ t → P^t ≤ q t ∧ (P^t < q t ↔ ¬diag ∧ 1 < t)) ∧
    (∀ s : ℝ, 1 ≤ s → Q 2/P ≤ q (s+1)/q s ∧
      (Q 2/P < q (s+1)/q s ↔ ¬diag ∧ 1 < s)) ∧
    (∀ x y : ℝ, 0 ≤ x → x ≤ y → q y ≤ R^(y-x) * q x ∧
      (q y < R^(y-x) * q x ↔ ¬diag ∧ x < y)) ∧
    (∀ s : ℝ, 0 < s → deriv L s ≤ Real.log R ∧ (¬diag → deriv L s < Real.log R)) ∧
    P ≤ Q 2/P ∧ Q 2/P ≤ R ∧ (P < Q 2/P ↔ ¬diag) ∧ (Q 2/P < R ↔ ¬diag)

def curvature_coefficient : Prop :=
    let δ (s : ℝ) := (s^4+4*s^3-5*s+3)/(12*(s+2)*(s^2+5*s+5))
    let C (s : ℝ) := s/(s+1)/s^2 * min (s/(12*((s+2)/(s+1)))) (δ s)
    Tendsto C (𝓝[>] 0) (𝓝 (1/24)) ∧ ∀ s : ℝ, 0 < s →
      (s < 1 → 0 < δ s ∧ 0 < C s) ∧ 0 < (if s < 1 then C s else 1/(12*s^2))

def scalar_margin : Prop :=
    let δ (s : ℝ) := (s^4+4*s^3-5*s+3)/(12*(s+2)*(s^2+5*s+5))
    let C (s : ℝ) := s/(s+1)/s^2 * min (s/(12*((s+2)/(s+1)))) (δ s)
    ∀ s u a b : ℝ, 0 < s → 0 < u →
      let ρ := s/(s+1)
      let τ := (s+2)/(s+1)
      let E := if u < τ then ρ*(s-u)/(12*τ) else -ρ*(1+(1-s)/u)/12
      0 < a → a < ρ → 0 < b → b < a → (1/2 < a → u < s) →
      ρ*u/((s+2)*(2+2*u/(s+3))) ≤ ρ-a-b →
      s^2*(if s < 1 then C s else 1/(12*s^2)) <
        ρ/2 + (a-1/2)*(a+b) + (s-u)*(max (a-1/2) 0)^2 - 2*b*max (a-1/2) 0 + E

def multiplier_cost : Prop :=
  ∀ s u a b c : ℝ, 0 < s → 0 < u →
    let ρ := s/(s+1)
    let τ := (s+2)/(s+1)
    0 < a → a ≤ ρ → 0 ≤ b → b ≤ a*(1-a/ρ) → b^2 ≤ 2/7*a*c → c ≤ u*a/(s+2) →
    let q := s * max (1/a-2) 0
    let z := if a < 1/2 then b^2 / (4*u*a^2*(1-a)^2) else 0
    z ≤ 2/21 ∧ s*(1+q*(a/s))^2/(4*(s+q)*(1-z)) ≤
      a*(1-a) + (max (a-1/2) 0)^2 + ρ/(12*max u τ)

def inverse_integer : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let u (i : Fin m) (z : Fin d → ℂ) := ‖l i z‖^2 / (M i i).re
    ∀ k : ℕ, 1 ≤ k → ∀ i : Fin m,
      let w (z : Fin d → ℂ) := g z * ‖f z‖^(2*(k:ℝ))
      let D := 1-(k:ℝ)*((∫ z, w z / u i z)/(∫ z, w z))
      Integrable (fun z => w z / u i z) ∧ 0 ≤ D ∧
        (0 < D ↔ ∃ j, i ≠ j ∧ M i j ≠ 0)

def gamma_kernel : Prop :=
    let k (v : ℝ) := ∫ t in Set.Ioi (0:ℝ), Real.exp (-t)/(t+v)
    let H (v : ℝ) := 1-v*k v
    ∀ v : ℝ, 0 < v →
      IntegrableOn (fun t => Real.exp (-t)/(t+v)) (Set.Ioi (0:ℝ)) ∧
      HasDerivAt k (k v - 1/v) v ∧
      HasDerivAt H (((1+v)*H v-1)/v) v ∧
      H v = (∫ t in Set.Ioi (0:ℝ), t*Real.exp (-t)/(t+v)) ∧
      (2+v)⁻¹ < H v ∧ H v < (1+v)⁻¹ ∧
      (1+v+Real.sqrt (2/7)*Real.sqrt v)⁻¹ < H v ∧
      0 < H v ∧ H v < 1 ∧ -v*deriv H v = 1-(1+v)*H v ∧
      0 < -v*deriv H v ∧ -v*deriv H v ≤ H v ∧
      -v*deriv H v ≤ Real.sqrt (2/7)*Real.sqrt v*H v

def radial_bounds : Prop :=
    let k (v : ℝ) := ∫ t in Set.Ioi (0:ℝ), Real.exp (-t)/(t+v)
    let H (v : ℝ) := 1-v*k v
    ∀ s u : ℝ, 0 < s → 0 < u →
      let ρ := s/(s+1)
      let a (x : ℝ) := ∫ y in Set.Ioo (0:ℝ) 1, s*(1-y)^s * H (x*y)
      let b := ∫ y in Set.Ioo (0:ℝ) 1, s*(1-y)^s * (1-(1+u*y)*H (u*y))
      let c := ∫ y in Set.Ioo (0:ℝ) 1, u*y*(s*(1-y)^s * H (u*y))
      HasDerivAt a (-b/u) u ∧ b = -u * deriv a u ∧ c = ρ-a u-b ∧
      0 < a u ∧ a u < ρ ∧ 0 < b ∧ b ≤ a u*(1-a u/ρ) ∧ (1/2 < a u → u < s) ∧
      b^2 ≤ 2/7*a u*c ∧ ρ*u/((s+2)*(2+2*u/(s+3))) ≤ c ∧ c ≤ u*a u/(s+2)

def integrated_margin : Prop :=
    let δ (s : ℝ) := (s^4+4*s^3-5*s+3)/(12*(s+2)*(s^2+5*s+5))
    let C (s : ℝ) := s/(s+1)/s^2 * min (s/(12*((s+2)/(s+1)))) (δ s)
    let k (v : ℝ) := ∫ t in Set.Ioi (0:ℝ), Real.exp (-t)/(t+v)
    let H (v : ℝ) := 1-v*k v
    ∀ s u : ℝ, 0 < s → 0 < u →
      let ρ := s/(s+1)
      let a (x : ℝ) := ∫ y in Set.Ioo (0:ℝ) 1, s*(1-y)^s * H (x*y)
      let b := ∫ y in Set.Ioo (0:ℝ) 1, s*(1-y)^s * (1-(1+u*y)*H (u*y))
      let τ := (s+2)/(s+1)
      let E := if u < τ then ρ*(s-u)/(12*τ) else -ρ*(1+(1-s)/u)/12
      let q := s * max (1/a u-2) 0
      let z := if a u < 1/2 then b^2 / (4*u*(a u)^2*(1-a u)^2) else 0
      (s*(1+q*(a u/s))^2/(4*(s+q)*(1-z)) ≤
        a u*(1-a u) + (max (a u-1/2) 0)^2 + ρ/(12*max u τ)) ∧
      s^2*(if s < 1 then C s else 1/(12*s^2)) <
        ρ/2 + (a u-1/2)*(a u+b) + (s-u)*(max (a u-1/2) 0)^2 - 2*b*max (a u-1/2) 0 + E

def inverse_real_exponents : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let u (i : Fin m) (z : Fin d → ℂ) := ‖l i z‖^2 / (M i i).re
    let diag := ∀ i j, i ≠ j → M i j = 0
    ∀ s : ℝ, 0 < s →
    let w (z : Fin d → ℂ) := g z * ‖f z‖^(2*s)
    ∀ i, Integrable (fun z => w z / u i z) ∧
      let D := 1-s*((∫ z, w z/u i z)/(∫ z, w z))
      (diag → D = 0) ∧ (M.rank = 1 → D = 1-1/(m:ℝ))

def ray_deficits : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    ∀ α : Fin m → ℝ, (∀ i, 0 < α i) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let w (t : ℝ) (z : Fin d → ℂ) := g z * ∏ i, ‖l i z‖^(2*(t*α i))
    let L (t : ℝ) := Real.log ((∫ z, w t z) / ∏ i, Real.Gamma (1+t*α i))
    let diag := ∀ i j, i ≠ j → M i j = 0
    let u (i : Fin m) (z : Fin d → ℂ) := ‖l i z‖^2 / (M i i).re
    let D (t : ℝ) (i : Fin m) := 1-t*α i*((∫ z, w t z / u i z) / (∫ z, w t z))
    (diag → ∀ t : ℝ, 0 ≤ t → L t = t*(∑ i, α i * Real.log (M i i).re)) ∧
    ∀ t : ℝ, 0 < t → Integrable (w t) ∧ 0 < (∫ z, w t z) ∧
      ∀ i, Integrable (fun z => w t z / u i z) ∧
        (diag → D t i = 0) ∧ (M.rank = 1 → D t i = 1-α i/(∑ j, α j))

def ray_variance_identity : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    ∀ α : Fin m → ℝ, (∀ i, 0 < α i) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let w (t : ℝ) (z : Fin d → ℂ) := g z * ∏ i, ‖l i z‖^(2*(t*α i))
    let L (t : ℝ) := Real.log ((∫ z, w t z) / ∏ i, Real.Gamma (1+t*α i))
    let Y (z : Fin d → ℂ) := ∑ i, α i * Real.log (‖l i z‖^2)
    ContinuousOn L (Set.Ici 0) ∧ AnalyticOnNhd ℝ L (Set.Ioi 0) ∧
    ∀ t : ℝ, 0 < t →
      let Z := ∫ z, w t z
      let mean := (∫ z, g z * (Y z * Real.exp (t*Y z))) / Z
      iteratedDeriv 2 L t =
        (∫ z, g z * ((Y z - mean)^2 * Real.exp (t*Y z))) / Z -
        ∑ i, (α i)^2 * iteratedDeriv 2 (fun x => Real.log (Real.Gamma (1+x))) (t*α i)

def resolvent_integration : Prop :=
  ∀ (s m : ℝ) (B g r : ℝ → ℝ), 0 < s →
    (∀ x, 0 < x → |B x| ≤ m/x) →
    (∀ x, 0 < x → HasDerivAt B (2*(s+x)/x*B x - (g x+r x)) x) →
    (∀ x, 0 < x → 0 ≤ g x) → (∀ x, 0 < x → 0 ≤ r x) →
    ContinuousOn g (Set.Ioi 0) →
    let W (a x : ℝ) := Real.exp (-2*(x-a))*(a/x)^(2*s)
    (∀ a : ℝ, 0 < a →
      (∫ x in Set.Ioi a, W a x * (g x+r x)) = B a ∧
      0 ≤ (∫ x in Set.Ioi a, W a x * g x) ∧
      (∫ x in Set.Ioi a, W a x * g x) ≤ B a) ∧
    (IntegrableOn B (Set.Ioi (0:ℝ)) →
      1/2 * Real.exp (-4) * (4:ℝ)^(-2*s) * (∫ x in (1:ℝ)..2, g x) ≤
        ∫ a in Set.Ioi (0:ℝ), B a)

def hilbert_variance_test : Prop :=
  ∀ (V E G X I J : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [Fintype I] [Fintype J],
    ∀ (j : V →L[ℂ] E) (f : J → E) (Y : G) (W : X → V) (T : X → G)
      (D : X → I → I → E), DenseRange W →
    (∀ x, (inner ℂ Y (T x)).re = (inner ℂ (∑ i, f i) (j (W x))).re) →
    (∀ x, ‖T x‖^2 = ‖j (W x)‖^2 + ∑ i, ∑ k, (inner ℂ (D x i k) (D x k i)).re) →
    (∀ x, ‖W x‖^2 = ‖j (W x)‖^2 + ∑ i, ∑ k, ‖D x i k‖^2) →
    (∑ i, (inner ℂ (∑ k, f k) (j (ContinuousLinearMap.adjoint j (f i)))).re) ≤ ‖Y‖^2

def variance_criterion : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let L (t : ℝ) := Real.log (q t)
    let diag := ∀ i j, i ≠ j → M i j = 0
    let Y (z : Fin d → ℂ) := Real.log (‖f z‖^2)
    let Z (s : ℝ) := ∫ z, g z * ‖f z‖^(2*s)
    let mean (s : ℝ) := (∫ z, g z * (Y z * Real.exp (s*Y z))) / Z s
    let V (s : ℝ) := (∫ z, g z * ((Y z-mean s)^2 * Real.exp (s*Y z))) / Z s
    ContDiffOn ℝ ⊤ L (Set.Ioi 0) ∧
    (diag → ∀ s : ℝ, 0 ≤ s → L s = s*Real.log M.permanent.re) ∧
    ((∀ s : ℝ, 0 < s → m * iteratedDeriv 2 (fun x => Real.log (Real.Gamma (1+x))) s ≤ V s) →
      ConvexOn ℝ (Set.Ici 0) L)

def isolated_factor : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let u (i : Fin m) (z : Fin d → ℂ) := ‖l i z‖^2 / (M i i).re
    ∀ p : Fin m → ℝ, (∀ j, 0 < p j) →
    ∀ i, (∀ j, i ≠ j → M i j = 0) →
    let w (z : Fin d → ℂ) := g z * ∏ j, (‖l j z‖^2)^(p j)
    let Z := ∫ z, w z
    (∀ φ : ℝ → ℝ, Real.Gamma (1+p i)*(∫ z, w z*φ (u i z)) =
      (∫ t in Set.Ioi (0:ℝ), Real.exp (-t)*(t^(p i)*φ t))*Z) ∧
    1-p i*((∫ z, w z / u i z)/Z) = 0 ∧
    ∀ b : ℝ, (∫ z, w z/(u i z+b)^2) / Z =
      (∫ t in Set.Ioi (0:ℝ), t^(p i)*Real.exp (-t)/(t+b)^2)/Real.Gamma (1+p i)

def successive_ratios : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let R := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ,
      (∑ j, ‖z j‖^2) = 1 ∧ ‖f z‖^2 = r}
    let F (k : ℕ) := ((fun _ _ => 1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M).permanent.re
    let Q (k : ℕ) := F k / (k.factorial:ℝ)^m
    2*M.rank ≤ m+2 → ∀ j : ℕ, Q (j+1)/Q j ≤ R ∧
      (M.rank < m → Q (j+1)^2 < Q j*Q (j+2) ∧ Q (j+1)/Q j < R)

def diagonal_limits : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let L (t : ℝ) := Real.log (q t)
    let R := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ,
      (∑ j, ‖z j‖^2) = 1 ∧ ‖f z‖^2 = r}
    let diag := ∀ i j, i ≠ j → M i j = 0
    let u (i : Fin m) (z : Fin d → ℂ) := ‖l i z‖^2 / (M i i).re
    let w (s : ℝ) (z : Fin d → ℂ) := g z * ‖f z‖^(2*s)
    diag →
      (ConvexOn ℝ (Set.Ici 0) L ∧
      (∀ s : ℝ, 0 < s → deriv L s = Real.log R ∧ iteratedDeriv 2 L s = 0) ∧
      (∀ x y : ℝ, 0 ≤ x → x ≤ y → q y = R^(y-x)*q x)) ∧
      (∀ s : ℝ, 0 < s → ∀ b : ℝ,
        m * ((∫ t in Set.Ioi (0:ℝ), t^s * Real.exp (-t) / (t+b)^2) / Real.Gamma (1+s)) -
          ∑ i, (∫ z, w s z/(u i z+b)^2) / (∫ z, w s z) = 0) ∧
      (∀ α : Fin m → ℝ, (∀ i, 0 < α i) →
        let Lα (t : ℝ) := Real.log ((∫ z, g z * ∏ i, ‖l i z‖^(2*(t*α i))) /
          ∏ i, Real.Gamma (1+t*α i))
        ConvexOn ℝ (Set.Ici 0) Lα ∧ ∀ t : ℝ, 0 < t → iteratedDeriv 2 Lα t = 0)

def unified_curvature : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let L (t : ℝ) := Real.log (q t)
    let diag := ∀ i j, i ≠ j → M i j = 0
    let u (i : Fin m) (z : Fin d → ℂ) := ‖l i z‖^2 / (M i i).re
    let w (s : ℝ) (z : Fin d → ℂ) := g z * ‖f z‖^(2*s)
    let D (i : Fin m) (s : ℝ) := 1 - s * ((∫ z, w s z / u i z) / (∫ z, w s z))
    let total (s : ℝ) := ∑ i, D i s
    let κ (s : ℝ) := 1 / (4 * (1 + s + s^2))
    let hC (s : ℝ) := (7 * s - 3) / (24 * (s + 1))
    ContinuousOn L (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) L ∧
    ContDiffOn ℝ ⊤ L (Set.Ioi 0) ∧
    (diag → ∀ s : ℝ, 0 ≤ s → L s = s * Real.log M.permanent.re) ∧
    ∀ s : ℝ, 0 < s →
      (∀ i, Integrable (fun z => w s z / u i z) ∧ 0 ≤ D i s ∧
        (0 < D i s ↔ ∃ j, i ≠ j ∧ M i j ≠ 0)) ∧
      0 ≤ κ s * total s ∧ κ s * total s ≤ iteratedDeriv 2 L s ∧
      (¬ diag → 0 < κ s * total s ∧ κ s * total s < iteratedDeriv 2 L s) ∧
      (1 ≤ s → hC s * total s ≤ s^2 * iteratedDeriv 2 L s ∧
        (¬ diag → hC s * total s < s^2 * iteratedDeriv 2 L s))

def unified_fixed_positive_rays : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    ∀ α : Fin m → ℝ, (∀ i, 0 < α i) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let w (t : ℝ) (z : Fin d → ℂ) := g z * ∏ i, (‖l i z‖^2)^(t * α i)
    let L (t : ℝ) := Real.log ((∫ z, w t z) / ∏ i, Real.Gamma (1 + t * α i))
    let diag := ∀ i j, i ≠ j → M i j = 0
    let u (i : Fin m) (z : Fin d → ℂ) := ‖l i z‖^2 / (M i i).re
    let D (t : ℝ) (i : Fin m) := 1 - t * α i * ((∫ z, w t z / u i z) / (∫ z, w t z))
    let κ (s : ℝ) := 1 / (4 * (1 + s + s^2))
    ContinuousOn L (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) L ∧
    ContDiffOn ℝ ⊤ L (Set.Ioi 0) ∧
    (diag → ∀ t : ℝ, 0 ≤ t → L t = t * ∑ i, α i * Real.log (M i i).re) ∧
    ∀ t : ℝ, 0 < t →
      let lower := ∑ i, (α i)^2 * κ (t * α i) * D t i
      (∀ i, Integrable (fun z => w t z / u i z) ∧ 0 ≤ D t i ∧
        (0 < D t i ↔ ∃ j, i ≠ j ∧ M i j ≠ 0)) ∧
      0 ≤ lower ∧ lower ≤ iteratedDeriv 2 L t ∧
      (¬ diag → 0 < lower ∧ lower < iteratedDeriv 2 L t)

def resolvent_slope_triangle : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let L (t : ℝ) := Real.log (q t)
    let R := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ,
      (∑ j, ‖z j‖^2) = 1 ∧ ‖f z‖^2 = r}
    let diag := ∀ i j, i ≠ j → M i j = 0
    let u (i : Fin m) (z : Fin d → ℂ) := ‖l i z‖^2 / (M i i).re
    let w (s : ℝ) (z : Fin d → ℂ) := g z * ‖f z‖^(2*s)
    let gap (s b : ℝ) := m * ((∫ t in Set.Ioi (0:ℝ), t^s * Real.exp (-t) / (t+b)^2) /
        Real.Gamma (1+s)) -
      ∑ i, (∫ z, w s z / (u i z+b)^2) / (∫ z, w s z)
    (∀ s : ℝ, 0 < s →
      (∀ b, 0 < b → 0 ≤ gap s b) ∧
      IntegrableOn (fun b => b * gap s b / (2 * s + 2 * b + 1)) (Set.Ioi 0) ∧
      0 ≤ (∫ b in (1:ℝ)..2, gap s b) ∧ ((0 < ∫ b in (1:ℝ)..2, gap s b) ↔ ¬diag) ∧
      0 ≤ (∫ b in Set.Ioi (0:ℝ), b * gap s b / (2 * s + 2 * b + 1)) ∧
      ((0 < ∫ b in Set.Ioi (0:ℝ), b * gap s b / (2 * s + 2 * b + 1)) ↔ ¬diag) ∧
      1 / (2 * s + 3) * (∫ b in (1:ℝ)..2, gap s b) ≤
        (∫ b in Set.Ioi (0:ℝ), b * gap s b / (2 * s + 2 * b + 1)) ∧
      (∫ b in Set.Ioi (0:ℝ), b * gap s b / (2 * s + 2 * b + 1)) ≤ Real.log R - deriv L s ∧
      (diag → deriv L s = Real.log R)) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → q b ≤ R^(b-a)*q a ∧
      (a < b → (q b = R^(b-a)*q a ↔ diag)))

def weighted_sphere : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    ∀ α : Fin m → ℝ, (∀ i, 0 < α i) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let A := ∑ i, α i
    let Uα := sSup {r : ℝ | ∃ z : Fin d → ℂ, (∑ j, ‖z j‖^2) = 1 ∧ (∏ i, (‖l i z‖^2)^(α i)) = r}
    let Rα := (A ^ A / ∏ i, (α i) ^ (α i)) * Uα
    let Qα (t : ℝ) := (∫ z, g z * ∏ i, (‖l i z‖^2)^(t * α i)) / ∏ i, Real.Gamma (1 + t * α i)
    let lower := (Real.Gamma (1 + A) / A ^ A) * (∏ i, (α i) ^ (α i) / Real.Gamma (1 + α i)) * Rα
    let diag := ∀ i j, i ≠ j → M i j = 0
    IsGreatest {r : ℝ | ∃ z : Fin d → ℂ, (∑ j, ‖z j‖^2) = A ∧ (∏ i, (‖l i z‖^2 / α i)^(α i)) = r} Rα ∧
    lower ≤ Qα 1 ∧ (lower = Qα 1 ↔ M.rank = 1) ∧
    Qα 1 ≤ Rα ∧ (Qα 1 = Rα ↔ diag) ∧
    ∀ a b : ℝ, 0 ≤ a → a < b →
      Qα b ≤ Rα ^ (b - a) * Qα a ∧ (Qα b = Rα ^ (b - a) * Qα a ↔ diag)

def conditional_centering : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let diag := ∀ i j, i ≠ j → M i j = 0
    let rS (S : Finset (Fin m)) := Module.finrank ℂ (Submodule.span ℂ (v '' (S : Set (Fin m))))
    let inDom (p : Fin m → ℝ) := (∀ i, 0 < p i) ∧ ∀ S : Finset (Fin m), S.Nonempty → ∑ i ∈ S, p i < (rS S : ℝ)
    let H (y : Fin m → ℝ) := ((1 + ∑ i, (Real.exp (y i) : ℂ) • Matrix.vecMulVec (v i) (star (v i))).det).re
    let Z (p : Fin m → ℝ) := ∫ y : Fin m → ℝ, Real.exp (∑ i, p i * y i) / H y
    let calL (p : Fin m → ℝ) := Real.log (Z p) - ∑ i, Real.log (Real.Gamma (p i) * Real.Gamma (1 - p i))
    (∀ p : Fin m → ℝ, (∀ i, 0 < p i) →
      (Integrable (fun z : Fin d → ℂ => g z * ∏ i, (‖l i z‖^2)^(-p i)) ↔ inDom p)) ∧
    (∀ p : Fin m → ℝ, inDom p →
      (∏ i, Real.Gamma (p i)) * (∫ z : Fin d → ℂ, g z * ∏ i, (‖l i z‖^2)^(-p i)) = Z p ∧
      ∀ h : Fin m → ℝ, (∀ i, 0 ≤ h i) →
        0 ≤ iteratedDeriv 2 (fun t : ℝ => calL (fun i => p i + t * h i)) 0 ∧
        ((∀ i, 0 < h i) → ¬diag →
          0 < iteratedDeriv 2 (fun t : ℝ => calL (fun i => p i + t * h i)) 0))

def origin_curvature_formula : Prop :=
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    ∀ α : Fin m → ℝ, (∀ i, 0 < α i) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let L (t : ℝ) := Real.log ((∫ z, g z * ∏ i, (‖l i z‖^2)^(t * α i)) / ∏ i, Real.Gamma (1 + t * α i))
    let diag := ∀ i j, i ≠ j → M i j = 0
    deriv L 0 = ∑ i, α i * Real.log (M i i).re ∧
    iteratedDeriv 2 L 0 =
      ∑ i, ∑ j ∈ Finset.univ.erase i, α i * α j *
        ∑' k : ℕ, (‖M i j‖^2 / ((M i i).re * (M j j).re))^(k + 1) / ((k + 1 : ℝ)^2) ∧
    0 ≤ iteratedDeriv 2 L 0 ∧
    (¬diag → 0 < iteratedDeriv 2 L 0)

def negative_powers_and_inversion : Prop :=
  (∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    ∀ α : Fin m → ℝ, (∀ i, 0 < α i) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let w (t : ℝ) (z : Fin d → ℂ) := g z * ∏ i, (‖l i z‖^2)^(t * α i)
    let L (t : ℝ) := Real.log ((∫ z, w t z) / ∏ i, Real.Gamma (1 + t * α i))
    let diag := ∀ i j, i ≠ j → M i j = 0
    let rS (S : Finset (Fin m)) := Module.finrank ℂ (Submodule.span ℂ (v '' (S : Set (Fin m))))
    ∃ tStar : ℝ, 0 < tStar ∧
      (∀ S : Finset (Fin m), S.Nonempty → tStar ≤ (rS S : ℝ) / ∑ i ∈ S, α i) ∧
      (∃ S : Finset (Fin m), S.Nonempty ∧ tStar = (rS S : ℝ) / ∑ i ∈ S, α i) ∧
      (∀ t : ℝ, Integrable (w t) ↔ -tStar < t) ∧
      AnalyticOnNhd ℝ L (Set.Ioi (-tStar)) ∧
      ConvexOn ℝ (Set.Ioi (-tStar)) L ∧
      (∀ t : ℝ, -tStar < t →
        0 ≤ iteratedDeriv 2 L t ∧ (¬diag → 0 < iteratedDeriv 2 L t)) ∧
      (diag → ∀ t : ℝ, -tStar < t → L t = t * ∑ i, α i * Real.log (M i i).re)) ∧
  (∀ m d d' : ℕ, 0 < m → 0 < d → 0 < d' →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ), M.PosDef →
      ∀ (v : Fin m → Fin d → ℂ) (w : Fin m → Fin d' → ℂ),
      (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
      (∀ i j, M⁻¹ i j = ∑ x, star (w i x) * w j x) →
      let lv (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
      let lw (i : Fin m) (z : Fin d' → ℂ) := ∑ j, star (w i j) * z j
      let gv (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
      let gw (z : Fin d' → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
      let qM (t : ℝ) := (∫ z, gv z * ‖∏ i, lv i z‖^(2*t)) / Real.Gamma (1+t)^m
      let qMinv (t : ℝ) := (∫ z, gw z * ‖∏ i, lw i z‖^(2*t)) / Real.Gamma (1+t)^m
      let diag := ∀ i j, i ≠ j → M i j = 0
      ∃ F_M F_Minv : ℂ → ℂ,
        Differentiable ℂ F_M ∧ Differentiable ℂ F_Minv ∧
        (∀ s : ℂ, F_M s = (M.det)⁻¹ * F_Minv (-1 - s)) ∧
        (∀ s : ℝ, -1 < s → F_M (s : ℂ) = (qM s : ℂ)) ∧
        (∀ s : ℝ, -1 < s → F_Minv (s : ℂ) = (qMinv s : ℂ)) ∧
        (∀ s : ℝ, 0 < (F_M (s : ℂ)).re ∧ (F_M (s : ℂ)).im = 0) ∧
        (∀ s : ℝ, (F_M (s : ℂ)).re = ((M.det).re)⁻¹ * (F_Minv ((-1 - s : ℝ) : ℂ)).re) ∧
        let L_full (s : ℝ) := Real.log (F_M (s : ℂ)).re
        AnalyticOnNhd ℝ L_full Set.univ ∧
        ConvexOn ℝ Set.univ L_full ∧
        (∀ s : ℝ, 0 ≤ iteratedDeriv 2 L_full s ∧ (¬diag → 0 < iteratedDeriv 2 L_full s)) ∧
        (diag → ∀ s : ℝ, L_full s = s * Real.log M.permanent.re))

def reciprocal_representation : Prop :=
  (∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let R := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ, (∑ j, ‖z j‖^2) = 1 ∧ ‖f z‖^2 = r}
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ν (Set.Iio 0) = 0 →
      (∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν ∧ (∫ x, x ^ k ∂ν) = q k) →
      (∀ s : ℝ, 0 < s → Integrable (fun x : ℝ => x ^ s) ν ∧ (∫ x, x ^ s ∂ν) = q s) ∧
      (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
        μ (Set.Iio 0) = 0 →
        (∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ ∧ (∫ x, x ^ k ∂μ) = q k) →
        μ = ν) ∧
      ((∀ i, 0 < (M i i).re) →
        ν {0} = 0 ∧ ν (Set.Ioi R) = 0 ∧ ∀ ε > 0, 0 < ν (Set.Ioc (R - ε) R))) ∧
  (∀ m d d' : ℕ, 0 < m → 0 < d → 0 < d' →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ), M.PosDef →
      ∀ (v : Fin m → Fin d → ℂ) (w : Fin m → Fin d' → ℂ),
      (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
      (∀ i j, M⁻¹ i j = ∑ x, star (w i x) * w j x) →
      let lv (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
      let lw (i : Fin m) (z : Fin d' → ℂ) := ∑ j, star (w i j) * z j
      let gv (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
      let gw (z : Fin d' → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
      let qM (t : ℝ) := (∫ z, gv z * ‖∏ i, lv i z‖^(2*t)) / Real.Gamma (1+t)^m
      let qMinv (t : ℝ) := (∫ z, gw z * ‖∏ i, lw i z‖^(2*t)) / Real.Gamma (1+t)^m
      let RM := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ, (∑ j, ‖z j‖^2) = 1 ∧ ‖∏ i, lv i z‖^2 = r}
      let RMinv := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d' → ℂ, (∑ j, ‖z j‖^2) = 1 ∧ ‖∏ i, lw i z‖^2 = r}
      (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
        ν (Set.Iio 0) = 0 →
        (∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν ∧ (∫ x, x ^ k ∂ν) = qM k) →
        (∀ s : ℝ, 0 < s → Integrable (fun x : ℝ => x ^ s) ν ∧ (∫ x, x ^ s ∂ν) = qM s) ∧
        (∃ F_M : ℂ → ℂ, Differentiable ℂ F_M ∧
          (∀ s : ℝ, -1 < s → F_M (s : ℂ) = (qM s : ℂ)) ∧
          ∀ r : ℝ, 0 < r → Integrable (fun x : ℝ => x ^ (-r)) ν ∧
            (∫ x, x ^ (-r) ∂ν) = (F_M ((-r : ℝ) : ℂ)).re) ∧
        (∃! ν_inv : Measure ℝ,
          IsProbabilityMeasure ν_inv ∧
          ν_inv (Set.Iio 0) = 0 ∧
          (∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) ν_inv ∧ (∫ y, y ^ k ∂ν_inv) = qMinv k) ∧
          (∀ (φ : ℝ → ℝ) (C : ℝ), Measurable φ → (∀ y, ‖φ y‖ ≤ C) →
            (∫ y, φ y ∂ν_inv) = (M.det).re * ∫ x, φ x⁻¹ * x⁻¹ ∂ν)) ∧
        (0 < RM ∧ 0 < RMinv ∧
          ν (Set.Iio (1 / RMinv)) = 0 ∧
          (∀ ε > 0, 0 < ν (Set.Ico (1 / RMinv) (1 / RMinv + ε))) ∧
          ν (Set.Ioi RM) = 0 ∧
          (∀ ε > 0, 0 < ν (Set.Ioc (RM - ε) RM)))) ∧
      ((∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Set.Iio 0) = 0 ∧
          ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν ∧ (∫ x, x ^ k ∂ν) = qM k) ↔
       (∃ ν_inv : Measure ℝ, IsProbabilityMeasure ν_inv ∧ ν_inv (Set.Iio 0) = 0 ∧
          ∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) ν_inv ∧ (∫ y, y ^ k ∂ν_inv) = qMinv k)))

def sphere_maximum_decay : Prop :=
  (∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let L (t : ℝ) := Real.log (q t)
    let R := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ, (∑ j, ‖z j‖^2) = 1 ∧ ‖f z‖^2 = r}
    let diag := ∀ i j, i ≠ j → M i j = 0
    let cM := (7 / 24 : ℝ) * (1 - (∏ i, (M i i).re) / R)
    0 ≤ cM ∧
    (¬diag → 0 < cM) ∧
    (cM : EReal) ≤ Filter.liminf (fun s : ℝ => (s^2 * iteratedDeriv 2 L s : EReal)) atTop ∧
    (∀ ε > 0, ∀ᶠ s : ℝ in atTop, cM - ε ≤ s^2 * iteratedDeriv 2 L s) ∧
    (∃ C > 0, ∀ s : ℝ, 2 ≤ s → q s / R^s ≤ C * s^(-cM)) ∧
    Asymptotics.IsBigO atTop (fun s : ℝ => q s / R^s) (fun s : ℝ => s^(-cM)) ∧
    (¬diag → ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ν (Set.Iio 0) = 0 →
      (∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν ∧ (∫ x, x ^ k ∂ν) = q k) →
      ν {R} = 0)) ∧
  (∀ m d d' : ℕ, 0 < m → 0 < d → 0 < d' →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ), M.PosDef →
      ∀ (v : Fin m → Fin d → ℂ) (w : Fin m → Fin d' → ℂ),
      (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
      (∀ i j, M⁻¹ i j = ∑ x, star (w i x) * w j x) →
      let lv (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
      let lw (i : Fin m) (z : Fin d' → ℂ) := ∑ j, star (w i j) * z j
      let gv (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
      let qM (t : ℝ) := (∫ z, gv z * ‖∏ i, lv i z‖^(2*t)) / Real.Gamma (1+t)^m
      let RMinv := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d' → ℂ, (∑ j, ‖z j‖^2) = 1 ∧ ‖∏ i, lw i z‖^2 = r}
      let diag := ∀ i j, i ≠ j → M i j = 0
      ¬diag → ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
        ν (Set.Iio 0) = 0 →
        (∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν ∧ (∫ x, x ^ k ∂ν) = qM k) →
        ν {1 / RMinv} = 0)

theorem lock_real_log_convexity : real_log_convexity = (
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let L (t : ℝ) := Real.log (q t)
    ConvexOn ℝ (Set.Ici 0) L) := rfl

theorem lock_quantitative_curvature : quantitative_curvature = (
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let L (t : ℝ) := Real.log (q t)
    let diag := ∀ i j, i ≠ j → M i j = 0
    let u (i : Fin m) (z : Fin d → ℂ) := ‖l i z‖^2 / (M i i).re
    let δ (s : ℝ) := (s^4+4*s^3-5*s+3)/(12*(s+2)*(s^2+5*s+5))
    let C (s : ℝ) := s/(s+1)/s^2 * min (s/(12*((s+2)/(s+1)))) (δ s)
    let w (s : ℝ) (z : Fin d → ℂ) := g z * ‖f z‖^(2*s)
    let D (i : Fin m) (s : ℝ) := 1-s*((∫ z, w s z / u i z) / (∫ z, w s z))
    let total (s : ℝ) := ∑ i, D i s
    ContinuousOn L (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) L ∧
    ContDiffOn ℝ ⊤ L (Set.Ioi 0) ∧
    (diag → ∀ s : ℝ, 0 ≤ s → L s = s * Real.log M.permanent.re) ∧
    Tendsto C (𝓝[>] 0) (𝓝 (1/24)) ∧
    ∀ s : ℝ, 0 < s →
      (∀ i, Integrable (fun z => w s z / u i z) ∧ 0 ≤ D i s ∧
        (0 < D i s ↔ ∃ j, i ≠ j ∧ M i j ≠ 0)) ∧
      (s < 1 → 0 < δ s ∧ 0 < C s) ∧
      let K := if s < 1 then C s else 1/(12*s^2)
      0 ≤ K * total s ∧ K * total s ≤ iteratedDeriv 2 L s ∧
      (¬ diag → 0 < K * total s ∧ K * total s < iteratedDeriv 2 L s)) := rfl

theorem lock_pate_all_orders : pate_all_orders = (
  ∀ m : ℕ, 0 < m → ∀ M : Matrix (Fin m) (Fin m) ℂ, M.PosSemidef →
    let F (k : ℕ) := ((fun _ _ => 1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M).permanent.re
    let Q (k : ℕ) := F k / (k.factorial:ℝ)^m
    let P := M.permanent.re
    let diag := ∀ i j, i ≠ j → M i j = 0
    let pd := ∀ i, 0 < (M i i).re
    ∀ k : ℕ, 1 ≤ k →
      (k.factorial:ℝ)^m * P^k ≤ F k ∧ Q k^2 ≤ Q (k-1)*Q (k+1) ∧
      ((k.factorial:ℝ)^m * P^k < F k ↔ pd ∧ ¬diag ∧ 1 < k) ∧
      (Q k^2 < Q (k-1)*Q (k+1) ↔ pd ∧ ¬diag)) := rfl

theorem lock_yuan_parrilo : yuan_parrilo = (
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let P := M.permanent.re
    let R := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ,
      (∑ j, ‖z j‖^2) = 1 ∧ ‖f z‖^2 = r}
    let F (k : ℕ) := ((fun _ _ => 1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M).permanent.re
    let Q (k : ℕ) := F k / (k.factorial:ℝ)^m
    let diag := ∀ i j, i ≠ j → M i j = 0
    (m.factorial:ℝ)/(m:ℝ)^m * R ≤ P ∧ P ≤ R ∧
    ((∀ i, 0 < (M i i).re) →
      ((m.factorial:ℝ)/(m:ℝ)^m * R = P ↔ M.rank = 1) ∧
      P ≤ Q 2/P ∧ Q 2/P ≤ R ∧ (P < Q 2/P ↔ ¬diag) ∧ (Q 2/P < R ↔ ¬diag))) := rfl

theorem lock_real_comparisons : real_comparisons = (
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let L (t : ℝ) := Real.log (q t)
    let P := M.permanent.re
    let R := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ,
      (∑ j, ‖z j‖^2) = 1 ∧ ‖f z‖^2 = r}
    let F (k : ℕ) := ((fun _ _ => 1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M).permanent.re
    let Q (k : ℕ) := F k / (k.factorial:ℝ)^m
    let diag := ∀ i j, i ≠ j → M i j = 0
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → q x * q y ≤ q (x+y) ∧
      (q x * q y < q (x+y) ↔ ¬diag ∧ 0 < x ∧ 0 < y)) ∧
    (∀ s : ℝ, 0 ≤ s → P * q s ≤ q (s+1) ∧
      (P * q s < q (s+1) ↔ ¬diag ∧ 0 < s)) ∧
    (∀ t : ℝ, 1 ≤ t → P^t ≤ q t ∧ (P^t < q t ↔ ¬diag ∧ 1 < t)) ∧
    (∀ s : ℝ, 1 ≤ s → Q 2/P ≤ q (s+1)/q s ∧
      (Q 2/P < q (s+1)/q s ↔ ¬diag ∧ 1 < s)) ∧
    (∀ x y : ℝ, 0 ≤ x → x ≤ y → q y ≤ R^(y-x) * q x ∧
      (q y < R^(y-x) * q x ↔ ¬diag ∧ x < y)) ∧
    (∀ s : ℝ, 0 < s → deriv L s ≤ Real.log R ∧ (¬diag → deriv L s < Real.log R)) ∧
    P ≤ Q 2/P ∧ Q 2/P ≤ R ∧ (P < Q 2/P ↔ ¬diag) ∧ (Q 2/P < R ↔ ¬diag)) := rfl

theorem lock_fixed_positive_rays : fixed_positive_rays = (
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    ∀ α : Fin m → ℝ, (∀ i, 0 < α i) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let w (t : ℝ) (z : Fin d → ℂ) := g z * ∏ i, ‖l i z‖^(2*(t*α i))
    let L (t : ℝ) := Real.log ((∫ z, w t z) / ∏ i, Real.Gamma (1+t*α i))
    let diag := ∀ i j, i ≠ j → M i j = 0
    let u (i : Fin m) (z : Fin d → ℂ) := ‖l i z‖^2 / (M i i).re
    let δ (s : ℝ) := (s^4+4*s^3-5*s+3)/(12*(s+2)*(s^2+5*s+5))
    let C (s : ℝ) := s/(s+1)/s^2 * min (s/(12*((s+2)/(s+1)))) (δ s)
    let D (t : ℝ) (i : Fin m) := 1-t*α i*((∫ z, w t z / u i z) / (∫ z, w t z))
    let K (t : ℝ) (i : Fin m) := if 1 ≤ t*α i then 1/(12*t^2) else (α i)^2*C (t*α i)
    ConvexOn ℝ (Set.Ici 0) L ∧ ∀ t : ℝ, 0 < t →
      (∀ i, 0 ≤ D t i ∧ 0 ≤ K t i*D t i) ∧
      (∑ i, K t i*D t i) ≤ iteratedDeriv 2 L t ∧
      (0 < iteratedDeriv 2 L t ↔ ¬diag) ∧ (diag → iteratedDeriv 2 L t = 0)) := rfl

theorem lock_resolvent_slope : resolvent_slope = (
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let L (t : ℝ) := Real.log (q t)
    let R := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ,
      (∑ j, ‖z j‖^2) = 1 ∧ ‖f z‖^2 = r}
    let diag := ∀ i j, i ≠ j → M i j = 0
    let u (i : Fin m) (z : Fin d → ℂ) := ‖l i z‖^2 / (M i i).re
    let w (s : ℝ) (z : Fin d → ℂ) := g z * ‖f z‖^(2*s)
    let gap (s b : ℝ) := m * ((∫ t in Set.Ioi (0:ℝ), t^s * Real.exp (-t) / (t+b)^2) /
        Real.Gamma (1+s)) -
      ∑ i, (∫ z, w s z / (u i z+b)^2) / (∫ z, w s z)
    (∀ s : ℝ, 0 < s →
      let G := ∫ b in (1:ℝ)..2, gap s b
      (∀ b, 0 < b → 0 ≤ gap s b) ∧ 0 ≤ G ∧ (0 < G ↔ ¬diag) ∧
      1/2 * Real.exp (-4) * (4:ℝ)^(-2*s) * G ≤ Real.log R - deriv L s ∧
      (diag → deriv L s = Real.log R)) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → q b ≤ R^(b-a)*q a ∧
      (a < b → (q b = R^(b-a)*q a ↔ diag)))) := rfl


theorem lock_unified_curvature : unified_curvature = (
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let L (t : ℝ) := Real.log (q t)
    let diag := ∀ i j, i ≠ j → M i j = 0
    let u (i : Fin m) (z : Fin d → ℂ) := ‖l i z‖^2 / (M i i).re
    let w (s : ℝ) (z : Fin d → ℂ) := g z * ‖f z‖^(2*s)
    let D (i : Fin m) (s : ℝ) := 1 - s * ((∫ z, w s z / u i z) / (∫ z, w s z))
    let total (s : ℝ) := ∑ i, D i s
    let κ (s : ℝ) := 1 / (4 * (1 + s + s^2))
    let hC (s : ℝ) := (7 * s - 3) / (24 * (s + 1))
    ContinuousOn L (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) L ∧
    ContDiffOn ℝ ⊤ L (Set.Ioi 0) ∧
    (diag → ∀ s : ℝ, 0 ≤ s → L s = s * Real.log M.permanent.re) ∧
    ∀ s : ℝ, 0 < s →
      (∀ i, Integrable (fun z => w s z / u i z) ∧ 0 ≤ D i s ∧
        (0 < D i s ↔ ∃ j, i ≠ j ∧ M i j ≠ 0)) ∧
      0 ≤ κ s * total s ∧ κ s * total s ≤ iteratedDeriv 2 L s ∧
      (¬ diag → 0 < κ s * total s ∧ κ s * total s < iteratedDeriv 2 L s) ∧
      (1 ≤ s → hC s * total s ≤ s^2 * iteratedDeriv 2 L s ∧
        (¬ diag → hC s * total s < s^2 * iteratedDeriv 2 L s))) := rfl

theorem lock_unified_fixed_positive_rays : unified_fixed_positive_rays = (
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    ∀ α : Fin m → ℝ, (∀ i, 0 < α i) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let w (t : ℝ) (z : Fin d → ℂ) := g z * ∏ i, (‖l i z‖^2)^(t * α i)
    let L (t : ℝ) := Real.log ((∫ z, w t z) / ∏ i, Real.Gamma (1 + t * α i))
    let diag := ∀ i j, i ≠ j → M i j = 0
    let u (i : Fin m) (z : Fin d → ℂ) := ‖l i z‖^2 / (M i i).re
    let D (t : ℝ) (i : Fin m) := 1 - t * α i * ((∫ z, w t z / u i z) / (∫ z, w t z))
    let κ (s : ℝ) := 1 / (4 * (1 + s + s^2))
    ContinuousOn L (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) L ∧
    ContDiffOn ℝ ⊤ L (Set.Ioi 0) ∧
    (diag → ∀ t : ℝ, 0 ≤ t → L t = t * ∑ i, α i * Real.log (M i i).re) ∧
    ∀ t : ℝ, 0 < t →
      let lower := ∑ i, (α i)^2 * κ (t * α i) * D t i
      (∀ i, Integrable (fun z => w t z / u i z) ∧ 0 ≤ D t i ∧
        (0 < D t i ↔ ∃ j, i ≠ j ∧ M i j ≠ 0)) ∧
      0 ≤ lower ∧ lower ≤ iteratedDeriv 2 L t ∧
      (¬ diag → 0 < lower ∧ lower < iteratedDeriv 2 L t)) := rfl

theorem lock_resolvent_slope_triangle : resolvent_slope_triangle = (
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let L (t : ℝ) := Real.log (q t)
    let R := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ,
      (∑ j, ‖z j‖^2) = 1 ∧ ‖f z‖^2 = r}
    let diag := ∀ i j, i ≠ j → M i j = 0
    let u (i : Fin m) (z : Fin d → ℂ) := ‖l i z‖^2 / (M i i).re
    let w (s : ℝ) (z : Fin d → ℂ) := g z * ‖f z‖^(2*s)
    let gap (s b : ℝ) := m * ((∫ t in Set.Ioi (0:ℝ), t^s * Real.exp (-t) / (t+b)^2) /
        Real.Gamma (1+s)) -
      ∑ i, (∫ z, w s z / (u i z+b)^2) / (∫ z, w s z)
    (∀ s : ℝ, 0 < s →
      (∀ b, 0 < b → 0 ≤ gap s b) ∧
      IntegrableOn (fun b => b * gap s b / (2 * s + 2 * b + 1)) (Set.Ioi 0) ∧
      0 ≤ (∫ b in (1:ℝ)..2, gap s b) ∧ ((0 < ∫ b in (1:ℝ)..2, gap s b) ↔ ¬diag) ∧
      0 ≤ (∫ b in Set.Ioi (0:ℝ), b * gap s b / (2 * s + 2 * b + 1)) ∧
      ((0 < ∫ b in Set.Ioi (0:ℝ), b * gap s b / (2 * s + 2 * b + 1)) ↔ ¬diag) ∧
      1 / (2 * s + 3) * (∫ b in (1:ℝ)..2, gap s b) ≤
        (∫ b in Set.Ioi (0:ℝ), b * gap s b / (2 * s + 2 * b + 1)) ∧
      (∫ b in Set.Ioi (0:ℝ), b * gap s b / (2 * s + 2 * b + 1)) ≤ Real.log R - deriv L s ∧
      (diag → deriv L s = Real.log R)) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → q b ≤ R^(b-a)*q a ∧
      (a < b → (q b = R^(b-a)*q a ↔ diag)))) := rfl

theorem lock_weighted_sphere : weighted_sphere = (
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    ∀ α : Fin m → ℝ, (∀ i, 0 < α i) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let A := ∑ i, α i
    let Uα := sSup {r : ℝ | ∃ z : Fin d → ℂ, (∑ j, ‖z j‖^2) = 1 ∧ (∏ i, (‖l i z‖^2)^(α i)) = r}
    let Rα := (A ^ A / ∏ i, (α i) ^ (α i)) * Uα
    let Qα (t : ℝ) := (∫ z, g z * ∏ i, (‖l i z‖^2)^(t * α i)) / ∏ i, Real.Gamma (1 + t * α i)
    let lower := (Real.Gamma (1 + A) / A ^ A) * (∏ i, (α i) ^ (α i) / Real.Gamma (1 + α i)) * Rα
    let diag := ∀ i j, i ≠ j → M i j = 0
    IsGreatest {r : ℝ | ∃ z : Fin d → ℂ, (∑ j, ‖z j‖^2) = A ∧ (∏ i, (‖l i z‖^2 / α i)^(α i)) = r} Rα ∧
    lower ≤ Qα 1 ∧ (lower = Qα 1 ↔ M.rank = 1) ∧
    Qα 1 ≤ Rα ∧ (Qα 1 = Rα ↔ diag) ∧
    ∀ a b : ℝ, 0 ≤ a → a < b →
      Qα b ≤ Rα ^ (b - a) * Qα a ∧ (Qα b = Rα ^ (b - a) * Qα a ↔ diag)) := rfl

theorem lock_conditional_centering : conditional_centering = (
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let diag := ∀ i j, i ≠ j → M i j = 0
    let rS (S : Finset (Fin m)) := Module.finrank ℂ (Submodule.span ℂ (v '' (S : Set (Fin m))))
    let inDom (p : Fin m → ℝ) := (∀ i, 0 < p i) ∧ ∀ S : Finset (Fin m), S.Nonempty → ∑ i ∈ S, p i < (rS S : ℝ)
    let H (y : Fin m → ℝ) := ((1 + ∑ i, (Real.exp (y i) : ℂ) • Matrix.vecMulVec (v i) (star (v i))).det).re
    let Z (p : Fin m → ℝ) := ∫ y : Fin m → ℝ, Real.exp (∑ i, p i * y i) / H y
    let calL (p : Fin m → ℝ) := Real.log (Z p) - ∑ i, Real.log (Real.Gamma (p i) * Real.Gamma (1 - p i))
    (∀ p : Fin m → ℝ, (∀ i, 0 < p i) →
      (Integrable (fun z : Fin d → ℂ => g z * ∏ i, (‖l i z‖^2)^(-p i)) ↔ inDom p)) ∧
    (∀ p : Fin m → ℝ, inDom p →
      (∏ i, Real.Gamma (p i)) * (∫ z : Fin d → ℂ, g z * ∏ i, (‖l i z‖^2)^(-p i)) = Z p ∧
      ∀ h : Fin m → ℝ, (∀ i, 0 ≤ h i) →
        0 ≤ iteratedDeriv 2 (fun t : ℝ => calL (fun i => p i + t * h i)) 0 ∧
        ((∀ i, 0 < h i) → ¬diag →
          0 < iteratedDeriv 2 (fun t : ℝ => calL (fun i => p i + t * h i)) 0))) := rfl

theorem lock_origin_curvature_formula : origin_curvature_formula = (
  ∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    ∀ α : Fin m → ℝ, (∀ i, 0 < α i) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let L (t : ℝ) := Real.log ((∫ z, g z * ∏ i, (‖l i z‖^2)^(t * α i)) / ∏ i, Real.Gamma (1 + t * α i))
    let diag := ∀ i j, i ≠ j → M i j = 0
    deriv L 0 = ∑ i, α i * Real.log (M i i).re ∧
    iteratedDeriv 2 L 0 =
      ∑ i, ∑ j ∈ Finset.univ.erase i, α i * α j *
        ∑' k : ℕ, (‖M i j‖^2 / ((M i i).re * (M j j).re))^(k + 1) / ((k + 1 : ℝ)^2) ∧
    0 ≤ iteratedDeriv 2 L 0 ∧
    (¬diag → 0 < iteratedDeriv 2 L 0)) := rfl

theorem lock_negative_powers_and_inversion : negative_powers_and_inversion = (
  (∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    ∀ α : Fin m → ℝ, (∀ i, 0 < α i) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let w (t : ℝ) (z : Fin d → ℂ) := g z * ∏ i, (‖l i z‖^2)^(t * α i)
    let L (t : ℝ) := Real.log ((∫ z, w t z) / ∏ i, Real.Gamma (1 + t * α i))
    let diag := ∀ i j, i ≠ j → M i j = 0
    let rS (S : Finset (Fin m)) := Module.finrank ℂ (Submodule.span ℂ (v '' (S : Set (Fin m))))
    ∃ tStar : ℝ, 0 < tStar ∧
      (∀ S : Finset (Fin m), S.Nonempty → tStar ≤ (rS S : ℝ) / ∑ i ∈ S, α i) ∧
      (∃ S : Finset (Fin m), S.Nonempty ∧ tStar = (rS S : ℝ) / ∑ i ∈ S, α i) ∧
      (∀ t : ℝ, Integrable (w t) ↔ -tStar < t) ∧
      AnalyticOnNhd ℝ L (Set.Ioi (-tStar)) ∧
      ConvexOn ℝ (Set.Ioi (-tStar)) L ∧
      (∀ t : ℝ, -tStar < t →
        0 ≤ iteratedDeriv 2 L t ∧ (¬diag → 0 < iteratedDeriv 2 L t)) ∧
      (diag → ∀ t : ℝ, -tStar < t → L t = t * ∑ i, α i * Real.log (M i i).re)) ∧
  (∀ m d d' : ℕ, 0 < m → 0 < d → 0 < d' →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ), M.PosDef →
      ∀ (v : Fin m → Fin d → ℂ) (w : Fin m → Fin d' → ℂ),
      (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
      (∀ i j, M⁻¹ i j = ∑ x, star (w i x) * w j x) →
      let lv (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
      let lw (i : Fin m) (z : Fin d' → ℂ) := ∑ j, star (w i j) * z j
      let gv (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
      let gw (z : Fin d' → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
      let qM (t : ℝ) := (∫ z, gv z * ‖∏ i, lv i z‖^(2*t)) / Real.Gamma (1+t)^m
      let qMinv (t : ℝ) := (∫ z, gw z * ‖∏ i, lw i z‖^(2*t)) / Real.Gamma (1+t)^m
      let diag := ∀ i j, i ≠ j → M i j = 0
      ∃ F_M F_Minv : ℂ → ℂ,
        Differentiable ℂ F_M ∧ Differentiable ℂ F_Minv ∧
        (∀ s : ℂ, F_M s = (M.det)⁻¹ * F_Minv (-1 - s)) ∧
        (∀ s : ℝ, -1 < s → F_M (s : ℂ) = (qM s : ℂ)) ∧
        (∀ s : ℝ, -1 < s → F_Minv (s : ℂ) = (qMinv s : ℂ)) ∧
        (∀ s : ℝ, 0 < (F_M (s : ℂ)).re ∧ (F_M (s : ℂ)).im = 0) ∧
        (∀ s : ℝ, (F_M (s : ℂ)).re = ((M.det).re)⁻¹ * (F_Minv ((-1 - s : ℝ) : ℂ)).re) ∧
        let L_full (s : ℝ) := Real.log (F_M (s : ℂ)).re
        AnalyticOnNhd ℝ L_full Set.univ ∧
        ConvexOn ℝ Set.univ L_full ∧
        (∀ s : ℝ, 0 ≤ iteratedDeriv 2 L_full s ∧ (¬diag → 0 < iteratedDeriv 2 L_full s)) ∧
        (diag → ∀ s : ℝ, L_full s = s * Real.log M.permanent.re))) := rfl

theorem lock_reciprocal_representation : reciprocal_representation = (
  (∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let R := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ, (∑ j, ‖z j‖^2) = 1 ∧ ‖f z‖^2 = r}
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ν (Set.Iio 0) = 0 →
      (∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν ∧ (∫ x, x ^ k ∂ν) = q k) →
      (∀ s : ℝ, 0 < s → Integrable (fun x : ℝ => x ^ s) ν ∧ (∫ x, x ^ s ∂ν) = q s) ∧
      (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
        μ (Set.Iio 0) = 0 →
        (∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ ∧ (∫ x, x ^ k ∂μ) = q k) →
        μ = ν) ∧
      ((∀ i, 0 < (M i i).re) →
        ν {0} = 0 ∧ ν (Set.Ioi R) = 0 ∧ ∀ ε > 0, 0 < ν (Set.Ioc (R - ε) R))) ∧
  (∀ m d d' : ℕ, 0 < m → 0 < d → 0 < d' →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ), M.PosDef →
      ∀ (v : Fin m → Fin d → ℂ) (w : Fin m → Fin d' → ℂ),
      (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
      (∀ i j, M⁻¹ i j = ∑ x, star (w i x) * w j x) →
      let lv (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
      let lw (i : Fin m) (z : Fin d' → ℂ) := ∑ j, star (w i j) * z j
      let gv (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
      let gw (z : Fin d' → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
      let qM (t : ℝ) := (∫ z, gv z * ‖∏ i, lv i z‖^(2*t)) / Real.Gamma (1+t)^m
      let qMinv (t : ℝ) := (∫ z, gw z * ‖∏ i, lw i z‖^(2*t)) / Real.Gamma (1+t)^m
      let RM := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ, (∑ j, ‖z j‖^2) = 1 ∧ ‖∏ i, lv i z‖^2 = r}
      let RMinv := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d' → ℂ, (∑ j, ‖z j‖^2) = 1 ∧ ‖∏ i, lw i z‖^2 = r}
      (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
        ν (Set.Iio 0) = 0 →
        (∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν ∧ (∫ x, x ^ k ∂ν) = qM k) →
        (∀ s : ℝ, 0 < s → Integrable (fun x : ℝ => x ^ s) ν ∧ (∫ x, x ^ s ∂ν) = qM s) ∧
        (∃ F_M : ℂ → ℂ, Differentiable ℂ F_M ∧
          (∀ s : ℝ, -1 < s → F_M (s : ℂ) = (qM s : ℂ)) ∧
          ∀ r : ℝ, 0 < r → Integrable (fun x : ℝ => x ^ (-r)) ν ∧
            (∫ x, x ^ (-r) ∂ν) = (F_M ((-r : ℝ) : ℂ)).re) ∧
        (∃! ν_inv : Measure ℝ,
          IsProbabilityMeasure ν_inv ∧
          ν_inv (Set.Iio 0) = 0 ∧
          (∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) ν_inv ∧ (∫ y, y ^ k ∂ν_inv) = qMinv k) ∧
          (∀ (φ : ℝ → ℝ) (C : ℝ), Measurable φ → (∀ y, ‖φ y‖ ≤ C) →
            (∫ y, φ y ∂ν_inv) = (M.det).re * ∫ x, φ x⁻¹ * x⁻¹ ∂ν)) ∧
        (0 < RM ∧ 0 < RMinv ∧
          ν (Set.Iio (1 / RMinv)) = 0 ∧
          (∀ ε > 0, 0 < ν (Set.Ico (1 / RMinv) (1 / RMinv + ε))) ∧
          ν (Set.Ioi RM) = 0 ∧
          (∀ ε > 0, 0 < ν (Set.Ioc (RM - ε) RM)))) ∧
      ((∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Set.Iio 0) = 0 ∧
          ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν ∧ (∫ x, x ^ k ∂ν) = qM k) ↔
       (∃ ν_inv : Measure ℝ, IsProbabilityMeasure ν_inv ∧ ν_inv (Set.Iio 0) = 0 ∧
          ∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) ν_inv ∧ (∫ y, y ^ k ∂ν_inv) = qMinv k)))) := rfl

theorem lock_sphere_maximum_decay : sphere_maximum_decay = (
  (∀ m d : ℕ, 0 < m → 0 < d →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin d → ℂ),
    (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
    (∀ i, 0 < (M i i).re) →
    let l (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
    let f (z : Fin d → ℂ) := ∏ i, l i z
    let g (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
    let q (t : ℝ) := (∫ z, g z * ‖f z‖^(2*t)) / Real.Gamma (1+t)^m
    let L (t : ℝ) := Real.log (q t)
    let R := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ, (∑ j, ‖z j‖^2) = 1 ∧ ‖f z‖^2 = r}
    let diag := ∀ i j, i ≠ j → M i j = 0
    let cM := (7 / 24 : ℝ) * (1 - (∏ i, (M i i).re) / R)
    0 ≤ cM ∧
    (¬diag → 0 < cM) ∧
    (cM : EReal) ≤ Filter.liminf (fun s : ℝ => (s^2 * iteratedDeriv 2 L s : EReal)) atTop ∧
    (∀ ε > 0, ∀ᶠ s : ℝ in atTop, cM - ε ≤ s^2 * iteratedDeriv 2 L s) ∧
    (∃ C > 0, ∀ s : ℝ, 2 ≤ s → q s / R^s ≤ C * s^(-cM)) ∧
    Asymptotics.IsBigO atTop (fun s : ℝ => q s / R^s) (fun s : ℝ => s^(-cM)) ∧
    (¬diag → ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ν (Set.Iio 0) = 0 →
      (∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν ∧ (∫ x, x ^ k ∂ν) = q k) →
      ν {R} = 0)) ∧
  (∀ m d d' : ℕ, 0 < m → 0 < d → 0 < d' →
    ∀ (M : Matrix (Fin m) (Fin m) ℂ), M.PosDef →
      ∀ (v : Fin m → Fin d → ℂ) (w : Fin m → Fin d' → ℂ),
      (∀ i j, M i j = ∑ x, star (v i x) * v j x) →
      (∀ i j, M⁻¹ i j = ∑ x, star (w i x) * w j x) →
      let lv (i : Fin m) (z : Fin d → ℂ) := ∑ j, star (v i j) * z j
      let lw (i : Fin m) (z : Fin d' → ℂ) := ∑ j, star (w i j) * z j
      let gv (z : Fin d → ℂ) := ∏ j, Real.exp (-(‖z j‖^2)) / π
      let qM (t : ℝ) := (∫ z, gv z * ‖∏ i, lv i z‖^(2*t)) / Real.Gamma (1+t)^m
      let RMinv := (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d' → ℂ, (∑ j, ‖z j‖^2) = 1 ∧ ‖∏ i, lw i z‖^2 = r}
      let diag := ∀ i j, i ≠ j → M i j = 0
      ¬diag → ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
        ν (Set.Iio 0) = 0 →
        (∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν ∧ (∫ x, x ^ k ∂ν) = qM k) →
        ν {1 / RMinv} = 0)) := rfl

end PateAllOrders.SpecGate

end
