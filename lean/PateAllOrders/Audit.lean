module

public import PateAllOrders.Main

@[expose] public section

noncomputable section

namespace PateAllOrders.Audit

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

theorem spec_gate_real_log_convexity : SpecGate.real_log_convexity = (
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

theorem spec_gate_quantitative_curvature : SpecGate.quantitative_curvature = (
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

theorem spec_gate_pate_all_orders : SpecGate.pate_all_orders = (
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

theorem spec_gate_yuan_parrilo : SpecGate.yuan_parrilo = (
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

theorem spec_gate_real_comparisons : SpecGate.real_comparisons = (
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

theorem spec_gate_fixed_positive_rays : SpecGate.fixed_positive_rays = (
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

theorem spec_gate_resolvent_slope : SpecGate.resolvent_slope = (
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

theorem spec_gate_monomial_pairing : SpecGate.monomial_pairing = (
  ∀ d : ℕ, ∀ a b : Fin d → ℕ,
    (∫ z : Fin d → ℂ, (∏ j, ((Real.exp (-(‖z j‖^2)) / π : ℝ) : ℂ)) *
      (∏ j, z j ^ a j) * star (∏ j, z j ^ b j)) =
      if a = b then ((∏ j, (a j).factorial : ℕ) : ℂ) else 0) := rfl

theorem spec_gate_gaussian_matching : SpecGate.gaussian_matching = (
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
      (((fun _ _ => 1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M).permanent.im = 0)) := rfl

theorem spec_gate_sphere_limit_and_equality : SpecGate.sphere_limit_and_equality = (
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
    ((∀ k, 1 ≤ k → P^k ≤ Q k) → P ≤ R)) := rfl

theorem spec_gate_polar_integration : SpecGate.polar_integration = (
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
      (𝓝 (sSup {r : ℝ | ∃ z : Fin d → ℂ, (∑ j, ‖z j‖^2) = 1 ∧ ‖f z‖^2 = r}))) := rfl

theorem spec_gate_first_center : SpecGate.first_center = (
  ∀ m : ℕ, 0 < m → ∀ M : Matrix (Fin m) (Fin m) ℂ, M.PosSemidef →
    let F (k : ℕ) := ((fun _ _ => 1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M).permanent.re
    let Q (k : ℕ) := F k / (k.factorial:ℝ)^m
    let P := M.permanent.re
    let diag := ∀ i j, i ≠ j → M i j = 0
    P^2 ≤ Q 2 ∧ (Q 2 = P^2 ↔ diag ∨ ∃ i, M i i = 0)) := rfl

theorem spec_gate_zero_entry_case : SpecGate.zero_entry_case = (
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
    (∀ k : ℕ, 1 ≤ k → F k = 0 ∧ Q k = 0)) := rfl

theorem spec_gate_extreme_grams : SpecGate.extreme_grams = (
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
      q s = (∏ i, (M i i).re)^s * Real.Gamma (1+m*s) / Real.Gamma (1+s)^m)) := rfl

theorem spec_gate_log_variance : SpecGate.log_variance = (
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
          m * iteratedDeriv 2 (fun t => Real.log (Real.Gamma (1+t))) s) := rfl

theorem spec_gate_unconditional_power_ranges : SpecGate.unconditional_power_ranges = (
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
    ((∀ i, 0 < (M i i).re) → ¬diag → P < R ∧ ∀ k : ℕ, 2 ≤ k → P^k < Q k)) := rfl

theorem spec_gate_small_rank_convexity : SpecGate.small_rank_convexity = (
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
    ConvexOn ℝ (Set.Ici 0) L ∧ (¬diag → StrictConvexOn ℝ (Set.Ici 0) L)) := rfl

theorem spec_gate_low_rank_midpoints : SpecGate.low_rank_midpoints = (
  ∀ m : ℕ, 0 < m → ∀ M : Matrix (Fin m) (Fin m) ℂ, M.PosSemidef →
    (∀ i, 0 < (M i i).re) →
    let F (k : ℕ) := ((fun _ _ => 1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M).permanent.re
    let Q (k : ℕ) := F k / (k.factorial:ℝ)^m
    2*M.rank ≤ m+2 → (∀ k, Q (k+1)^2 ≤ Q k * Q (k+2)) ∧
      (∀ i j, Q i * Q j ≤ Q (i+j))) := rfl

theorem spec_gate_growth_from_convexity : SpecGate.growth_from_convexity = (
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
    P ≤ Q 2/P ∧ Q 2/P ≤ R ∧ (P < Q 2/P ↔ ¬diag) ∧ (Q 2/P < R ↔ ¬diag)) := rfl

theorem spec_gate_curvature_coefficient : SpecGate.curvature_coefficient = (
    let δ (s : ℝ) := (s^4+4*s^3-5*s+3)/(12*(s+2)*(s^2+5*s+5))
    let C (s : ℝ) := s/(s+1)/s^2 * min (s/(12*((s+2)/(s+1)))) (δ s)
    Tendsto C (𝓝[>] 0) (𝓝 (1/24)) ∧ ∀ s : ℝ, 0 < s →
      (s < 1 → 0 < δ s ∧ 0 < C s) ∧ 0 < (if s < 1 then C s else 1/(12*s^2))) := rfl

theorem spec_gate_scalar_margin : SpecGate.scalar_margin = (
    let δ (s : ℝ) := (s^4+4*s^3-5*s+3)/(12*(s+2)*(s^2+5*s+5))
    let C (s : ℝ) := s/(s+1)/s^2 * min (s/(12*((s+2)/(s+1)))) (δ s)
    ∀ s u a b : ℝ, 0 < s → 0 < u →
      let ρ := s/(s+1)
      let τ := (s+2)/(s+1)
      let E := if u < τ then ρ*(s-u)/(12*τ) else -ρ*(1+(1-s)/u)/12
      0 < a → a < ρ → 0 < b → b < a → (1/2 < a → u < s) →
      ρ*u/((s+2)*(2+2*u/(s+3))) ≤ ρ-a-b →
      s^2*(if s < 1 then C s else 1/(12*s^2)) <
        ρ/2 + (a-1/2)*(a+b) + (s-u)*(max (a-1/2) 0)^2 - 2*b*max (a-1/2) 0 + E) := rfl

theorem spec_gate_multiplier_cost : SpecGate.multiplier_cost = (
  ∀ s u a b c : ℝ, 0 < s → 0 < u →
    let ρ := s/(s+1)
    let τ := (s+2)/(s+1)
    0 < a → a ≤ ρ → 0 ≤ b → b ≤ a*(1-a/ρ) → b^2 ≤ 2/7*a*c → c ≤ u*a/(s+2) →
    let q := s * max (1/a-2) 0
    let z := if a < 1/2 then b^2 / (4*u*a^2*(1-a)^2) else 0
    z ≤ 2/21 ∧ s*(1+q*(a/s))^2/(4*(s+q)*(1-z)) ≤
      a*(1-a) + (max (a-1/2) 0)^2 + ρ/(12*max u τ)) := rfl

theorem spec_gate_inverse_integer : SpecGate.inverse_integer = (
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
        (0 < D ↔ ∃ j, i ≠ j ∧ M i j ≠ 0)) := rfl

theorem spec_gate_gamma_kernel : SpecGate.gamma_kernel = (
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
      -v*deriv H v ≤ Real.sqrt (2/7)*Real.sqrt v*H v) := rfl

theorem spec_gate_radial_bounds : SpecGate.radial_bounds = (
    let k (v : ℝ) := ∫ t in Set.Ioi (0:ℝ), Real.exp (-t)/(t+v)
    let H (v : ℝ) := 1-v*k v
    ∀ s u : ℝ, 0 < s → 0 < u →
      let ρ := s/(s+1)
      let a (x : ℝ) := ∫ y in Set.Ioo (0:ℝ) 1, s*(1-y)^s * H (x*y)
      let b := ∫ y in Set.Ioo (0:ℝ) 1, s*(1-y)^s * (1-(1+u*y)*H (u*y))
      let c := ∫ y in Set.Ioo (0:ℝ) 1, u*y*(s*(1-y)^s * H (u*y))
      HasDerivAt a (-b/u) u ∧ b = -u * deriv a u ∧ c = ρ-a u-b ∧
      0 < a u ∧ a u < ρ ∧ 0 < b ∧ b ≤ a u*(1-a u/ρ) ∧ (1/2 < a u → u < s) ∧
      b^2 ≤ 2/7*a u*c ∧ ρ*u/((s+2)*(2+2*u/(s+3))) ≤ c ∧ c ≤ u*a u/(s+2)) := rfl

theorem spec_gate_integrated_margin : SpecGate.integrated_margin = (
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
        ρ/2 + (a u-1/2)*(a u+b) + (s-u)*(max (a u-1/2) 0)^2 - 2*b*max (a u-1/2) 0 + E) := rfl

theorem spec_gate_inverse_real_exponents : SpecGate.inverse_real_exponents = (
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
      (diag → D = 0) ∧ (M.rank = 1 → D = 1-1/(m:ℝ))) := rfl

theorem spec_gate_ray_deficits : SpecGate.ray_deficits = (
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
        (diag → D t i = 0) ∧ (M.rank = 1 → D t i = 1-α i/(∑ j, α j))) := rfl

theorem spec_gate_ray_variance_identity : SpecGate.ray_variance_identity = (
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
        ∑ i, (α i)^2 * iteratedDeriv 2 (fun x => Real.log (Real.Gamma (1+x))) (t*α i)) := rfl

theorem spec_gate_resolvent_integration : SpecGate.resolvent_integration = (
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
        ∫ a in Set.Ioi (0:ℝ), B a)) := rfl

theorem spec_gate_hilbert_variance_test : SpecGate.hilbert_variance_test = (
  ∀ (V E G X I J : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [Fintype I] [Fintype J],
    ∀ (j : V →L[ℂ] E) (f : J → E) (Y : G) (W : X → V) (T : X → G)
      (D : X → I → I → E), DenseRange W →
    (∀ x, (inner ℂ Y (T x)).re = (inner ℂ (∑ i, f i) (j (W x))).re) →
    (∀ x, ‖T x‖^2 = ‖j (W x)‖^2 + ∑ i, ∑ k, (inner ℂ (D x i k) (D x k i)).re) →
    (∀ x, ‖W x‖^2 = ‖j (W x)‖^2 + ∑ i, ∑ k, ‖D x i k‖^2) →
    (∑ i, (inner ℂ (∑ k, f k) (j (ContinuousLinearMap.adjoint j (f i)))).re) ≤ ‖Y‖^2) := rfl

theorem spec_gate_variance_criterion : SpecGate.variance_criterion = (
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
      ConvexOn ℝ (Set.Ici 0) L)) := rfl

theorem spec_gate_isolated_factor : SpecGate.isolated_factor = (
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
      (∫ t in Set.Ioi (0:ℝ), t^(p i)*Real.exp (-t)/(t+b)^2)/Real.Gamma (1+p i)) := rfl

theorem spec_gate_successive_ratios : SpecGate.successive_ratios = (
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
      (M.rank < m → Q (j+1)^2 < Q j*Q (j+2) ∧ Q (j+1)/Q j < R)) := rfl

theorem spec_gate_diagonal_limits : SpecGate.diagonal_limits = (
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
        ConvexOn ℝ (Set.Ici 0) Lα ∧ ∀ t : ℝ, 0 < t → iteratedDeriv 2 Lα t = 0)) := rfl


theorem spec_gate_unified_curvature : SpecGate.unified_curvature = (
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

theorem spec_gate_unified_fixed_positive_rays : SpecGate.unified_fixed_positive_rays = (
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

theorem spec_gate_resolvent_slope_triangle : SpecGate.resolvent_slope_triangle = (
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

theorem spec_gate_weighted_sphere : SpecGate.weighted_sphere = (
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

theorem spec_gate_conditional_centering : SpecGate.conditional_centering = (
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

theorem spec_gate_origin_curvature_formula : SpecGate.origin_curvature_formula = (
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

theorem spec_gate_negative_powers_and_inversion : SpecGate.negative_powers_and_inversion = (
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

theorem spec_gate_reciprocal_representation : SpecGate.reciprocal_representation = (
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

theorem spec_gate_sphere_maximum_decay : SpecGate.sphere_maximum_decay = (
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

theorem verified_bundle :
  SpecGate.monomial_pairing ∧
  SpecGate.gaussian_matching ∧
  SpecGate.sphere_limit_and_equality ∧
  SpecGate.polar_integration ∧
  SpecGate.first_center ∧
  SpecGate.zero_entry_case ∧
  SpecGate.extreme_grams ∧
  SpecGate.log_variance ∧
  SpecGate.unconditional_power_ranges ∧
  SpecGate.small_rank_convexity ∧
  SpecGate.low_rank_midpoints ∧
  SpecGate.growth_from_convexity ∧
  SpecGate.curvature_coefficient ∧
  SpecGate.scalar_margin ∧
  SpecGate.multiplier_cost ∧
  SpecGate.inverse_integer ∧
  SpecGate.gamma_kernel ∧
  SpecGate.radial_bounds ∧
  SpecGate.integrated_margin ∧
  SpecGate.inverse_real_exponents ∧
  SpecGate.ray_deficits ∧
  SpecGate.ray_variance_identity ∧
  SpecGate.resolvent_integration ∧
  SpecGate.hilbert_variance_test ∧
  SpecGate.variance_criterion ∧
  SpecGate.isolated_factor ∧
  SpecGate.successive_ratios ∧
  SpecGate.diagonal_limits ∧
  SpecGate.fixed_positive_rays ∧
  SpecGate.quantitative_curvature ∧
  SpecGate.real_log_convexity ∧
  SpecGate.pate_all_orders ∧
  SpecGate.yuan_parrilo ∧
  SpecGate.real_comparisons ∧
  SpecGate.resolvent_slope ∧
  SpecGate.unified_curvature ∧
  SpecGate.unified_fixed_positive_rays ∧
  SpecGate.resolvent_slope_triangle ∧
  SpecGate.weighted_sphere ∧
  SpecGate.conditional_centering ∧
  SpecGate.origin_curvature_formula ∧
  SpecGate.negative_powers_and_inversion ∧
  SpecGate.reciprocal_representation ∧
  SpecGate.sphere_maximum_decay :=
  ⟨PateAllOrders.monomial_pairing,
   PateAllOrders.gaussian_matching,
   PateAllOrders.sphere_limit_and_equality,
   PateAllOrders.polar_integration,
   PateAllOrders.first_center,
   PateAllOrders.zero_entry_case,
   PateAllOrders.extreme_grams,
   PateAllOrders.log_variance,
   PateAllOrders.unconditional_power_ranges,
   PateAllOrders.small_rank_convexity,
   PateAllOrders.low_rank_midpoints,
   PateAllOrders.growth_from_convexity,
   PateAllOrders.curvature_coefficient,
   PateAllOrders.scalar_margin,
   PateAllOrders.multiplier_cost,
   PateAllOrders.inverse_integer,
   PateAllOrders.gamma_kernel,
   PateAllOrders.radial_bounds,
   PateAllOrders.integrated_margin,
   PateAllOrders.inverse_real_exponents,
   PateAllOrders.ray_deficits,
   PateAllOrders.ray_variance_identity,
   PateAllOrders.resolvent_integration,
   PateAllOrders.hilbert_variance_test,
   PateAllOrders.variance_criterion,
   PateAllOrders.isolated_factor,
   PateAllOrders.successive_ratios,
   PateAllOrders.diagonal_limits,
   PateAllOrders.fixed_positive_rays,
   PateAllOrders.quantitative_curvature,
   PateAllOrders.real_log_convexity,
   PateAllOrders.pate_all_orders,
   PateAllOrders.yuan_parrilo,
   PateAllOrders.real_comparisons,
   PateAllOrders.resolvent_slope,
   PateAllOrders.unified_curvature,
   PateAllOrders.unified_fixed_positive_rays,
   PateAllOrders.resolvent_slope_triangle,
   PateAllOrders.weighted_sphere,
   PateAllOrders.conditional_centering,
   PateAllOrders.origin_curvature_formula,
   PateAllOrders.negative_powers_and_inversion,
   PateAllOrders.reciprocal_representation,
   PateAllOrders.sphere_maximum_decay⟩

end PateAllOrders.Audit

end

#print axioms PateAllOrders.Audit.spec_gate_conditional_centering
#print axioms PateAllOrders.Audit.spec_gate_curvature_coefficient
#print axioms PateAllOrders.Audit.spec_gate_diagonal_limits
#print axioms PateAllOrders.Audit.spec_gate_extreme_grams
#print axioms PateAllOrders.Audit.spec_gate_first_center
#print axioms PateAllOrders.Audit.spec_gate_fixed_positive_rays
#print axioms PateAllOrders.Audit.spec_gate_gamma_kernel
#print axioms PateAllOrders.Audit.spec_gate_gaussian_matching
#print axioms PateAllOrders.Audit.spec_gate_growth_from_convexity
#print axioms PateAllOrders.Audit.spec_gate_hilbert_variance_test
#print axioms PateAllOrders.Audit.spec_gate_integrated_margin
#print axioms PateAllOrders.Audit.spec_gate_inverse_integer
#print axioms PateAllOrders.Audit.spec_gate_inverse_real_exponents
#print axioms PateAllOrders.Audit.spec_gate_isolated_factor
#print axioms PateAllOrders.Audit.spec_gate_log_variance
#print axioms PateAllOrders.Audit.spec_gate_low_rank_midpoints
#print axioms PateAllOrders.Audit.spec_gate_monomial_pairing
#print axioms PateAllOrders.Audit.spec_gate_multiplier_cost
#print axioms PateAllOrders.Audit.spec_gate_negative_powers_and_inversion
#print axioms PateAllOrders.Audit.spec_gate_origin_curvature_formula
#print axioms PateAllOrders.Audit.spec_gate_pate_all_orders
#print axioms PateAllOrders.Audit.spec_gate_polar_integration
#print axioms PateAllOrders.Audit.spec_gate_quantitative_curvature
#print axioms PateAllOrders.Audit.spec_gate_radial_bounds
#print axioms PateAllOrders.Audit.spec_gate_ray_deficits
#print axioms PateAllOrders.Audit.spec_gate_ray_variance_identity
#print axioms PateAllOrders.Audit.spec_gate_real_comparisons
#print axioms PateAllOrders.Audit.spec_gate_real_log_convexity
#print axioms PateAllOrders.Audit.spec_gate_reciprocal_representation
#print axioms PateAllOrders.Audit.spec_gate_resolvent_integration
#print axioms PateAllOrders.Audit.spec_gate_resolvent_slope
#print axioms PateAllOrders.Audit.spec_gate_resolvent_slope_triangle
#print axioms PateAllOrders.Audit.spec_gate_scalar_margin
#print axioms PateAllOrders.Audit.spec_gate_small_rank_convexity
#print axioms PateAllOrders.Audit.spec_gate_sphere_limit_and_equality
#print axioms PateAllOrders.Audit.spec_gate_sphere_maximum_decay
#print axioms PateAllOrders.Audit.spec_gate_successive_ratios
#print axioms PateAllOrders.Audit.spec_gate_unconditional_power_ranges
#print axioms PateAllOrders.Audit.spec_gate_unified_curvature
#print axioms PateAllOrders.Audit.spec_gate_unified_fixed_positive_rays
#print axioms PateAllOrders.Audit.spec_gate_variance_criterion
#print axioms PateAllOrders.Audit.spec_gate_weighted_sphere
#print axioms PateAllOrders.Audit.spec_gate_yuan_parrilo
#print axioms PateAllOrders.Audit.spec_gate_zero_entry_case
#print axioms PateAllOrders.Audit.verified_bundle
#print axioms PateAllOrders.Bargmann.F_pos
#print axioms PateAllOrders.Bargmann.K_X
#print axioms PateAllOrders.Bargmann.K_X_zero
#print axioms PateAllOrders.Bargmann.K_add
#print axioms PateAllOrders.Bargmann.K_empty
#print axioms PateAllOrders.Bargmann.K_line
#print axioms PateAllOrders.Bargmann.K_linear
#print axioms PateAllOrders.Bargmann.K_next
#print axioms PateAllOrders.Bargmann.K_nn
#print axioms PateAllOrders.Bargmann.K_one
#print axioms PateAllOrders.Bargmann.K_scale
#print axioms PateAllOrders.Bargmann.K_succ
#print axioms PateAllOrders.Bargmann.K_sum
#print axioms PateAllOrders.Bargmann.K_sum_g
#print axioms PateAllOrders.Bargmann.K_sum_p
#print axioms PateAllOrders.Bargmann.K_top
#print axioms PateAllOrders.Bargmann.K_two
#print axioms PateAllOrders.Bargmann.K_unit
#print axioms PateAllOrders.Bargmann.K_zero
#print axioms PateAllOrders.Bargmann.K_zero'
#print axioms PateAllOrders.Bargmann.W_floor
#print axioms PateAllOrders.Bargmann.W_next
#print axioms PateAllOrders.Bargmann.W_symm
#print axioms PateAllOrders.Bargmann.W_top
#print axioms PateAllOrders.Bargmann.along_factor
#print axioms PateAllOrders.Bargmann.apply_ann
#print axioms PateAllOrders.Bargmann.apply_ann'
#print axioms PateAllOrders.Bargmann.arrow_sum
#print axioms PateAllOrders.Bargmann.center_one
#print axioms PateAllOrders.Bargmann.centered
#print axioms PateAllOrders.Bargmann.centered_size
#print axioms PateAllOrders.Bargmann.constant_of
#print axioms PateAllOrders.Bargmann.coordinate_bound
#print axioms PateAllOrders.Bargmann.coordinate_energy
#print axioms PateAllOrders.Bargmann.coordinate_ip
#print axioms PateAllOrders.Bargmann.cross_center
#print axioms PateAllOrders.Bargmann.cross_comm
#print axioms PateAllOrders.Bargmann.cross_cs
#print axioms PateAllOrders.Bargmann.cross_one
#print axioms PateAllOrders.Bargmann.cross_self
#print axioms PateAllOrders.Bargmann.cross_sub
#print axioms PateAllOrders.Bargmann.cs
#print axioms PateAllOrders.Bargmann.d_hom
#print axioms PateAllOrders.Bargmann.d_line
#print axioms PateAllOrders.Bargmann.d_line_prod
#print axioms PateAllOrders.Bargmann.defect_zero
#print axioms PateAllOrders.Bargmann.deficit_integer
#print axioms PateAllOrders.Bargmann.degree_ip
#print axioms PateAllOrders.Bargmann.diff_add
#print axioms PateAllOrders.Bargmann.diff_bound
#print axioms PateAllOrders.Bargmann.diff_const
#print axioms PateAllOrders.Bargmann.diff_hom
#print axioms PateAllOrders.Bargmann.diff_line
#print axioms PateAllOrders.Bargmann.diff_mul
#print axioms PateAllOrders.Bargmann.diff_part
#print axioms PateAllOrders.Bargmann.diff_powers
#print axioms PateAllOrders.Bargmann.diff_prod
#print axioms PateAllOrders.Bargmann.diff_raised
#print axioms PateAllOrders.Bargmann.diff_scale
#print axioms PateAllOrders.Bargmann.energy_eq
#print axioms PateAllOrders.Bargmann.entry_self
#print axioms PateAllOrders.Bargmann.erased
#print axioms PateAllOrders.Bargmann.euler_eq
#print axioms PateAllOrders.Bargmann.exists_ann
#print axioms PateAllOrders.Bargmann.factor_rigidity
#print axioms PateAllOrders.Bargmann.five_arith
#print axioms PateAllOrders.Bargmann.five_cross
#print axioms PateAllOrders.Bargmann.five_projection
#print axioms PateAllOrders.Bargmann.five_start
#print axioms PateAllOrders.Bargmann.flip
#print axioms PateAllOrders.Bargmann.four_arith
#print axioms PateAllOrders.Bargmann.four_cross
#print axioms PateAllOrders.Bargmann.four_projection
#print axioms PateAllOrders.Bargmann.four_start
#print axioms PateAllOrders.Bargmann.gamma_bound
#print axioms PateAllOrders.Bargmann.gamma_diag
#print axioms PateAllOrders.Bargmann.gamma_eq
#print axioms PateAllOrders.Bargmann.gamma_symm
#print axioms PateAllOrders.Bargmann.gamma_trace
#print axioms PateAllOrders.Bargmann.grad_eval
#print axioms PateAllOrders.Bargmann.hits_purity
#print axioms PateAllOrders.Bargmann.insert_other
#print axioms PateAllOrders.Bargmann.insert_self
#print axioms PateAllOrders.Bargmann.inverse_weight
#print axioms PateAllOrders.Bargmann.ip_add
#print axioms PateAllOrders.Bargmann.ip_gram
#print axioms PateAllOrders.Bargmann.ip_integral
#print axioms PateAllOrders.Bargmann.ip_nat
#print axioms PateAllOrders.Bargmann.ip_nat'
#print axioms PateAllOrders.Bargmann.ip_one
#print axioms PateAllOrders.Bargmann.ip_prod_aux
#print axioms PateAllOrders.Bargmann.ip_scale
#print axioms PateAllOrders.Bargmann.ip_scale'
#print axioms PateAllOrders.Bargmann.ip_sub
#print axioms PateAllOrders.Bargmann.ip_sum
#print axioms PateAllOrders.Bargmann.ip_sum'
#print axioms PateAllOrders.Bargmann.ip_zero
#print axioms PateAllOrders.Bargmann.isotropic
#print axioms PateAllOrders.Bargmann.lift_d
#print axioms PateAllOrders.Bargmann.lift_eval
#print axioms PateAllOrders.Bargmann.lift_free
#print axioms PateAllOrders.Bargmann.lin_hom
#print axioms PateAllOrders.Bargmann.lin_remove
#print axioms PateAllOrders.Bargmann.line_adj
#print axioms PateAllOrders.Bargmann.line_norm
#print axioms PateAllOrders.Bargmann.lower
#print axioms PateAllOrders.Bargmann.many_cs
#print axioms PateAllOrders.Bargmann.markTwo_mono
#print axioms PateAllOrders.Bargmann.marked_wick_aux
#print axioms PateAllOrders.Bargmann.mass_eq
#print axioms PateAllOrders.Bargmann.multiple_norm
#print axioms PateAllOrders.Bargmann.norm_powers
#print axioms PateAllOrders.Bargmann.part_all
#print axioms PateAllOrders.Bargmann.part_mul
#print axioms PateAllOrders.Bargmann.part_remove
#print axioms PateAllOrders.Bargmann.part_step
#print axioms PateAllOrders.Bargmann.polynomial_weight
#print axioms PateAllOrders.Bargmann.power_criterion
#print axioms PateAllOrders.Bargmann.power_ip
#print axioms PateAllOrders.Bargmann.projection_error
#print axioms PateAllOrders.Bargmann.projection_one
#print axioms PateAllOrders.Bargmann.projection_two
#print axioms PateAllOrders.Bargmann.projection_zero
#print axioms PateAllOrders.Bargmann.raise
#print axioms PateAllOrders.Bargmann.raw_ratio
#print axioms PateAllOrders.Bargmann.re_cs
#print axioms PateAllOrders.Bargmann.remainder_sign
#print axioms PateAllOrders.Bargmann.remainder_succ
#print axioms PateAllOrders.Bargmann.remainder_zero
#print axioms PateAllOrders.Bargmann.residual_ip
#print axioms PateAllOrders.Bargmann.residual_norm
#print axioms PateAllOrders.Bargmann.rest_card
#print axioms PateAllOrders.Bargmann.rest_criterion
#print axioms PateAllOrders.Bargmann.size_nn
#print axioms PateAllOrders.Bargmann.sq_cast
#print axioms PateAllOrders.Bargmann.sq_faithful
#print axioms PateAllOrders.Bargmann.sq_nn
#print axioms PateAllOrders.Bargmann.sq_sub
#print axioms PateAllOrders.Bargmann.sum_test
#print axioms PateAllOrders.Bargmann.tr_center
#print axioms PateAllOrders.Bargmann.variational
#print axioms PateAllOrders.Bargmann.weight_factor
#print axioms PateAllOrders.Contractions.B_pos
#print axioms PateAllOrders.Contractions.charge
#print axioms PateAllOrders.Contractions.coeff_bound
#print axioms PateAllOrders.Contractions.column_invariance
#print axioms PateAllOrders.Contractions.eliminate_five
#print axioms PateAllOrders.Contractions.eliminate_four
#print axioms PateAllOrders.Contractions.group_hits
#print axioms PateAllOrders.Contractions.hits_le
#print axioms PateAllOrders.Contractions.hits_swap
#print axioms PateAllOrders.Contractions.hits_total
#print axioms PateAllOrders.Contractions.loss_step
#print axioms PateAllOrders.Contractions.marked_total
#print axioms PateAllOrders.Contractions.normalized_marked
#print axioms PateAllOrders.Contractions.normalized_total
#print axioms PateAllOrders.Contractions.quartic_budget
#print axioms PateAllOrders.Contractions.quartic_ratios
#print axioms PateAllOrders.Contractions.quintic_budget
#print axioms PateAllOrders.Contractions.quintic_step
#print axioms PateAllOrders.Contractions.square_completion
#print axioms PateAllOrders.Contractions.tail_step
#print axioms PateAllOrders.Contractions.unmarked_total
#print axioms PateAllOrders.Cuts.choices_card
#print axioms PateAllOrders.Cuts.cut_diagonal
#print axioms PateAllOrders.Cuts.cut_trace
#print axioms PateAllOrders.Cuts.excess_nonneg
#print axioms PateAllOrders.Cuts.first_block
#print axioms PateAllOrders.Cuts.glue_injective
#print axioms PateAllOrders.Cuts.glue_left
#print axioms PateAllOrders.Cuts.laplace
#print axioms PateAllOrders.Cuts.mixed_words
#print axioms PateAllOrders.Cuts.permanent_two
#print axioms PateAllOrders.Cuts.product_trace_bound
#print axioms PateAllOrders.Cuts.purity
#print axioms PateAllOrders.Cuts.route_inl
#print axioms PateAllOrders.Cuts.route_inr
#print axioms PateAllOrders.Cuts.route_l
#print axioms PateAllOrders.Cuts.route_prod_left
#print axioms PateAllOrders.Cuts.route_prod_right
#print axioms PateAllOrders.Cuts.route_r
#print axioms PateAllOrders.Cuts.route_sep
#print axioms PateAllOrders.Cuts.second_block
#print axioms PateAllOrders.Cuts.size
#print axioms PateAllOrders.Cuts.slice_card
#print axioms PateAllOrders.Cuts.splice_self
#print axioms PateAllOrders.Cuts.splice_wick
#print axioms PateAllOrders.Cuts.split_left
#print axioms PateAllOrders.Cuts.split_sep
#print axioms PateAllOrders.Cuts.trace_square
#print axioms PateAllOrders.Cuts.twoBlocks_permanent
#print axioms PateAllOrders.Cuts.two_copy_permanent
#print axioms PateAllOrders.Cuts.two_copy_trace
#print axioms PateAllOrders.Cuts.two_site_difference
#print axioms PateAllOrders.Cuts.two_site_expansion
#print axioms PateAllOrders.Cuts.two_site_tensor
#print axioms PateAllOrders.Cuts.wick_rank
#print axioms PateAllOrders.Cuts.wick_reverse
#print axioms PateAllOrders.D_cast
#print axioms PateAllOrders.F_blocks
#print axioms PateAllOrders.F_one
#print axioms PateAllOrders.F_zero
#print axioms PateAllOrders.Fock.Hdet_continuous
#print axioms PateAllOrders.Fock.Hdet_eq_gram
#print axioms PateAllOrders.Fock.Hdet_exponential_decay
#print axioms PateAllOrders.Fock.Hdet_lower_of_indep
#print axioms PateAllOrders.Fock.Hdet_pos
#print axioms PateAllOrders.Fock.Hdet_upper_on_box
#print axioms PateAllOrders.Fock.Hmat_posDef
#print axioms PateAllOrders.Fock.Hmat_quad
#print axioms PateAllOrders.Fock.Q_ray_pos
#print axioms PateAllOrders.Fock.Q_ray_zero
#print axioms PateAllOrders.Fock.R_ray_isGreatest
#print axioms PateAllOrders.Fock.R_ray_pos
#print axioms PateAllOrders.Fock.U_nonneg
#print axioms PateAllOrders.Fock.U_ray_ge
#print axioms PateAllOrders.Fock.U_ray_pos
#print axioms PateAllOrders.Fock.affine_positive
#print axioms PateAllOrders.Fock.align_gram
#print axioms PateAllOrders.Fock.align_pair
#print axioms PateAllOrders.Fock.all_nonzero
#print axioms PateAllOrders.Fock.angular_limit
#print axioms PateAllOrders.Fock.angular_ray_limit
#print axioms PateAllOrders.Fock.area_open_pos
#print axioms PateAllOrders.Fock.area_pos
#print axioms PateAllOrders.Fock.asymptotic_slope
#print axioms PateAllOrders.Fock.bump_degree
#print axioms PateAllOrders.Fock.bump_kernel
#print axioms PateAllOrders.Fock.bump_mon
#print axioms PateAllOrders.Fock.bump_weight
#print axioms PateAllOrders.Fock.circle_avg_log_norm
#print axioms PateAllOrders.Fock.circle_avg_prod_ge
#print axioms PateAllOrders.Fock.coherent_pair
#print axioms PateAllOrders.Fock.conditional_centering
#print axioms PateAllOrders.Fock.conjugate_shift
#print axioms PateAllOrders.Fock.constant_variance
#print axioms PateAllOrders.Fock.continuous_log
#print axioms PateAllOrders.Fock.continuous_log_convexity
#print axioms PateAllOrders.Fock.continuous_rank
#print axioms PateAllOrders.Fock.convex_by_second
#print axioms PateAllOrders.Fock.convex_mass
#print axioms PateAllOrders.Fock.convex_ray
#print axioms PateAllOrders.Fock.copy_power
#print axioms PateAllOrders.Fock.count_pairs
#print axioms PateAllOrders.Fock.cov_log_pair
#print axioms PateAllOrders.Fock.curvature_assembly
#print axioms PateAllOrders.Fock.curvature_identity
#print axioms PateAllOrders.Fock.curvature_theorem
#print axioms PateAllOrders.Fock.deficit_diagonal
#print axioms PateAllOrders.Fock.deficit_isolated
#print axioms PateAllOrders.Fock.deficit_rank_one
#print axioms PateAllOrders.Fock.deficit_real
#print axioms PateAllOrders.Fock.degree_word
#print axioms PateAllOrders.Fock.density_expansion
#print axioms PateAllOrders.Fock.density_integral_one
#print axioms PateAllOrders.Fock.detZ_integrable_of_rankDomain
#print axioms PateAllOrders.Fock.detZ_poly_integrable_of_rankDomain
#print axioms PateAllOrders.Fock.detZ_pos_of_rankDomain
#print axioms PateAllOrders.Fock.diagonal_integral
#print axioms PateAllOrders.Fock.diagonal_kernel
#print axioms PateAllOrders.Fock.diagonal_log
#print axioms PateAllOrders.Fock.diagonal_ray
#print axioms PateAllOrders.Fock.diagonal_resolvent
#print axioms PateAllOrders.Fock.diagonal_slope
#print axioms PateAllOrders.Fock.entire_reciprocity_theorem
#print axioms PateAllOrders.Fock.equal_weight_sphere_lower
#print axioms PateAllOrders.Fock.equality_polynomial
#print axioms PateAllOrders.Fock.evaluation
#print axioms PateAllOrders.Fock.exists_unit
#print axioms PateAllOrders.Fock.extend_bijective
#print axioms PateAllOrders.Fock.factorial_lower
#print axioms PateAllOrders.Fock.finrank_ballSpace
#print axioms PateAllOrders.Fock.form_ae
#print axioms PateAllOrders.Fock.form_pos
#print axioms PateAllOrders.Fock.functional_gram
#print axioms PateAllOrders.Fock.functional_iso
#print axioms PateAllOrders.Fock.gamma_factor
#print axioms PateAllOrders.Fock.gamma_model
#print axioms PateAllOrders.Fock.gamma_scale
#print axioms PateAllOrders.Fock.gauss_exp
#print axioms PateAllOrders.Fock.gauss_join
#print axioms PateAllOrders.Fock.gauss_nonneg
#print axioms PateAllOrders.Fock.gauss_radius
#print axioms PateAllOrders.Fock.gauss_total
#print axioms PateAllOrders.Fock.gaussian_identity
#print axioms PateAllOrders.Fock.herm_diag
#print axioms PateAllOrders.Fock.herm_integral
#print axioms PateAllOrders.Fock.herm_join
#print axioms PateAllOrders.Fock.herm_self
#print axioms PateAllOrders.Fock.herm_smul_left
#print axioms PateAllOrders.Fock.herm_smul_right
#print axioms PateAllOrders.Fock.herm_star
#print axioms PateAllOrders.Fock.herm_sub
#print axioms PateAllOrders.Fock.herm_sub_right
#print axioms PateAllOrders.Fock.high_curvature_lower
#print axioms PateAllOrders.Fock.homogeneous
#print axioms PateAllOrders.Fock.homogeneous_bound
#print axioms PateAllOrders.Fock.integrable_exp_neg_abs
#print axioms PateAllOrders.Fock.integrable_prod_exp_neg_abs
#print axioms PateAllOrders.Fock.integral_density_scale
#print axioms PateAllOrders.Fock.integral_join
#print axioms PateAllOrders.Fock.integrated_value
#print axioms PateAllOrders.Fock.interior_Y
#print axioms PateAllOrders.Fock.inverse_identity
#print axioms PateAllOrders.Fock.inverse_real
#print axioms PateAllOrders.Fock.isolated_resolvent
#print axioms PateAllOrders.Fock.kernel_eval
#print axioms PateAllOrders.Fock.kernel_integrable
#print axioms PateAllOrders.Fock.kernel_integral
#print axioms PateAllOrders.Fock.kronecker_copies
#print axioms PateAllOrders.Fock.law_integral
#print axioms PateAllOrders.Fock.line_ae
#print axioms PateAllOrders.Fock.logGamma_analytic
#print axioms PateAllOrders.Fock.logMoment_eq
#print axioms PateAllOrders.Fock.log_affine
#print axioms PateAllOrders.Fock.log_smooth_all
#print axioms PateAllOrders.Fock.lower_equality
#print axioms PateAllOrders.Fock.lower_forces_rank
#print axioms PateAllOrders.Fock.marker_psd
#print axioms PateAllOrders.Fock.mass_exp
#print axioms PateAllOrders.Fock.mass_gram
#print axioms PateAllOrders.Fock.mass_isometry
#print axioms PateAllOrders.Fock.mass_left
#print axioms PateAllOrders.Fock.mass_log
#print axioms PateAllOrders.Fock.mass_pos
#print axioms PateAllOrders.Fock.mass_right
#print axioms PateAllOrders.Fock.mass_succ
#print axioms PateAllOrders.Fock.mass_zero_weight
#print axioms PateAllOrders.Fock.matching
#print axioms PateAllOrders.Fock.mellin_determinant_ennreal
#print axioms PateAllOrders.Fock.mellin_determinant_eq
#print axioms PateAllOrders.Fock.mellin_gamma_real
#print axioms PateAllOrders.Fock.mgf_mass
#print axioms PateAllOrders.Fock.mgf_ray
#print axioms PateAllOrders.Fock.midpoint
#print axioms PateAllOrders.Fock.mixed_const
#print axioms PateAllOrders.Fock.mixed_continuous
#print axioms PateAllOrders.Fock.mixed_diagonal
#print axioms PateAllOrders.Fock.mixed_gram
#print axioms PateAllOrders.Fock.mixed_integrable
#print axioms PateAllOrders.Fock.mixed_measurable
#print axioms PateAllOrders.Fock.mixed_nonneg
#print axioms PateAllOrders.Fock.mixed_pos
#print axioms PateAllOrders.Fock.mixed_rank_one
#print axioms PateAllOrders.Fock.moment_limit
#print axioms PateAllOrders.Fock.mon_word
#print axioms PateAllOrders.Fock.normalized_limit
#print axioms PateAllOrders.Fock.normalized_mass
#print axioms PateAllOrders.Fock.normalized_nat
#print axioms PateAllOrders.Fock.normalized_nonneg
#print axioms PateAllOrders.Fock.normalized_one
#print axioms PateAllOrders.Fock.normalized_pos
#print axioms PateAllOrders.Fock.normalized_zero
#print axioms PateAllOrders.Fock.not_integrable_of_not_rankDomain
#print axioms PateAllOrders.Fock.off_diagonal_integral
#print axioms PateAllOrders.Fock.origin
#print axioms PateAllOrders.Fock.origin_curvature
#print axioms PateAllOrders.Fock.orthogonal_moment
#print axioms PateAllOrders.Fock.pairing_self
#print axioms PateAllOrders.Fock.pairing_single
#print axioms PateAllOrders.Fock.polar_moment
#print axioms PateAllOrders.Fock.polar_ray_moment
#print axioms PateAllOrders.Fock.polar_separate
#print axioms PateAllOrders.Fock.posDef_det_eq_ofReal
#print axioms PateAllOrders.Fock.posDef_det_mono
#print axioms PateAllOrders.Fock.posDef_det_rank_one_update
#print axioms PateAllOrders.Fock.posDef_det_real_pos
#print axioms PateAllOrders.Fock.posDef_gaussian_integral
#print axioms PateAllOrders.Fock.posDef_gram_of_linIndep
#print axioms PateAllOrders.Fock.posDef_vecMulVec_psd
#print axioms PateAllOrders.Fock.positive_integral
#print axioms PateAllOrders.Fock.pow_sum_abs_mul_exp_bound
#print axioms PateAllOrders.Fock.power_evaluation
#print axioms PateAllOrders.Fock.powers
#print axioms PateAllOrders.Fock.product_integrable
#print axioms PateAllOrders.Fock.psd_sum
#print axioms PateAllOrders.Fock.radial_continuous
#print axioms PateAllOrders.Fock.radial_cs
#print axioms PateAllOrders.Fock.radial_exp
#print axioms PateAllOrders.Fock.radial_integrable
#print axioms PateAllOrders.Fock.radial_integral
#print axioms PateAllOrders.Fock.radial_interpolate
#print axioms PateAllOrders.Fock.radial_law
#print axioms PateAllOrders.Fock.radial_moments
#print axioms PateAllOrders.Fock.radial_nat
#print axioms PateAllOrders.Fock.radial_nonneg
#print axioms PateAllOrders.Fock.radial_product_integral
#print axioms PateAllOrders.Fock.radial_step
#print axioms PateAllOrders.Fock.radial_upper
#print axioms PateAllOrders.Fock.radius_exp
#print axioms PateAllOrders.Fock.radius_moment
#print axioms PateAllOrders.Fock.radius_rpow_moment
#print axioms PateAllOrders.Fock.rankDomain_exists_margin
#print axioms PateAllOrders.Fock.rankDomain_lt_one
#print axioms PateAllOrders.Fock.rankDomain_ray_iff
#print axioms PateAllOrders.Fock.rank_one_moment
#print axioms PateAllOrders.Fock.ratio_growth
#print axioms PateAllOrders.Fock.rayLog_div_limit
#print axioms PateAllOrders.Fock.rayLog_eq_log_Q_ray
#print axioms PateAllOrders.Fock.rayLog_neg_curvature
#print axioms PateAllOrders.Fock.rayProd_continuous
#print axioms PateAllOrders.Fock.rayProd_nonneg
#print axioms PateAllOrders.Fock.rayProd_scale
#print axioms PateAllOrders.Fock.ray_cgf
#print axioms PateAllOrders.Fock.ray_coeff
#print axioms PateAllOrders.Fock.ray_conclusion
#print axioms PateAllOrders.Fock.ray_constant
#print axioms PateAllOrders.Fock.ray_continuous
#print axioms PateAllOrders.Fock.ray_diagonal
#print axioms PateAllOrders.Fock.ray_gain_nonneg
#print axioms PateAllOrders.Fock.ray_integrable_iff
#print axioms PateAllOrders.Fock.ray_interior
#print axioms PateAllOrders.Fock.ray_lower
#print axioms PateAllOrders.Fock.ray_negative_theorem
#print axioms PateAllOrders.Fock.ray_pos
#print axioms PateAllOrders.Fock.ray_smooth
#print axioms PateAllOrders.Fock.ray_sphere_max
#print axioms PateAllOrders.Fock.ray_variance
#print axioms PateAllOrders.Fock.ray_weight_eq
#print axioms PateAllOrders.Fock.real_power
#print axioms PateAllOrders.Fock.real_super
#print axioms PateAllOrders.Fock.reciprocal_representation_theorem
#print axioms PateAllOrders.Fock.reflectAlong_inner
#print axioms PateAllOrders.Fock.removed_psd
#print axioms PateAllOrders.Fock.representing_general_psd
#print axioms PateAllOrders.Fock.representing_positive_real_moments
#print axioms PateAllOrders.Fock.resolved
#print axioms PateAllOrders.Fock.resolved_growth
#print axioms PateAllOrders.Fock.resolved_strict
#print axioms PateAllOrders.Fock.resolved_triangle
#print axioms PateAllOrders.Fock.rising_lower
#print axioms PateAllOrders.Fock.scalar_gamma
#print axioms PateAllOrders.Fock.scaled_radius
#print axioms PateAllOrders.Fock.separated
#print axioms PateAllOrders.Fock.shift_gamma
#print axioms PateAllOrders.Fock.shift_prod
#print axioms PateAllOrders.Fock.shift_sum
#print axioms PateAllOrders.Fock.shifted_gamma
#print axioms PateAllOrders.Fock.shifted_integrable
#print axioms PateAllOrders.Fock.single_integrable
#print axioms PateAllOrders.Fock.slope_bound
#print axioms PateAllOrders.Fock.small_rank_or_diagonal
#print axioms PateAllOrders.Fock.smooth_log
#print axioms PateAllOrders.Fock.spanRank_eq_card_of_posDef
#print axioms PateAllOrders.Fock.spanRank_eq_submatrix_rank
#print axioms PateAllOrders.Fock.spanRank_pos_of_nonempty
#print axioms PateAllOrders.Fock.spanRank_singleton_of_ne_zero
#print axioms PateAllOrders.Fock.sphere_lower
#print axioms PateAllOrders.Fock.sphere_max
#print axioms PateAllOrders.Fock.sphere_maximum_decay_theorem
#print axioms PateAllOrders.Fock.sphere_minimum_no_atom
#print axioms PateAllOrders.Fock.sphere_of_eq_powers
#print axioms PateAllOrders.Fock.sphere_of_power
#print axioms PateAllOrders.Fock.sphere_pos
#print axioms PateAllOrders.Fock.sphere_radius
#print axioms PateAllOrders.Fock.spherical_lc
#print axioms PateAllOrders.Fock.spherical_ratio
#print axioms PateAllOrders.Fock.split_pairing
#print axioms PateAllOrders.Fock.step_compare
#print axioms PateAllOrders.Fock.strict_log
#print axioms PateAllOrders.Fock.strong_sphere
#print axioms PateAllOrders.Fock.sum_pairs
#print axioms PateAllOrders.Fock.sym_norm
#print axioms PateAllOrders.Fock.sym_pair
#print axioms PateAllOrders.Fock.tStar_eq_one_of_posDef
#print axioms PateAllOrders.Fock.tStar_pos
#print axioms PateAllOrders.Fock.unified_curvature_theorem
#print axioms PateAllOrders.Fock.unified_ray_lower
#print axioms PateAllOrders.Fock.unified_ray_theorem
#print axioms PateAllOrders.Fock.unit_law
#print axioms PateAllOrders.Fock.unit_radius
#print axioms PateAllOrders.Fock.unit_step
#print axioms PateAllOrders.Fock.upper_growth
#print axioms PateAllOrders.Fock.value_exp
#print axioms PateAllOrders.Fock.value_expansion
#print axioms PateAllOrders.Fock.value_join
#print axioms PateAllOrders.Fock.values_bdd
#print axioms PateAllOrders.Fock.vanishing
#print axioms PateAllOrders.Fock.variance_convex
#print axioms PateAllOrders.Fock.volumeIoiPow_integral
#print axioms PateAllOrders.Fock.weighted_integrable
#print axioms PateAllOrders.Fock.weighted_integral
#print axioms PateAllOrders.Fock.weighted_off
#print axioms PateAllOrders.Fock.weighted_sphere_corollary
#print axioms PateAllOrders.Fock.weighted_sphere_lower
#print axioms PateAllOrders.Fock.weighted_sphere_upper
#print axioms PateAllOrders.Fock.weighted_step
#print axioms PateAllOrders.Fock.wick_gram
#print axioms PateAllOrders.Fock.wick_permanent
#print axioms PateAllOrders.Fock.wick_put
#print axioms PateAllOrders.Fock.word_permanent
#print axioms PateAllOrders.Fock.zero_case
#print axioms PateAllOrders.Fock.zero_form
#print axioms PateAllOrders.Forms.contraction
#print axioms PateAllOrders.Forms.curl
#print axioms PateAllOrders.Forms.curl_contraction
#print axioms PateAllOrders.Forms.dense_variance
#print axioms PateAllOrders.Forms.energy
#print axioms PateAllOrders.Forms.family_resolvent
#print axioms PateAllOrders.Forms.family_variance
#print axioms PateAllOrders.Forms.residual_test
#print axioms PateAllOrders.Forms.riesz
#print axioms PateAllOrders.Forms.symmetry
#print axioms PateAllOrders.Forms.variance_test
#print axioms PateAllOrders.Forms.weak_cost
#print axioms PateAllOrders.GammaAsymp.gamma_ratio_log_bound
#print axioms PateAllOrders.GammaAsymp.log_Gamma_mono
#print axioms PateAllOrders.GammaAsymp.log_Gamma_stirling_bounds
#print axioms PateAllOrders.GammaAsymp.log_stirlingSeq_bounds
#print axioms PateAllOrders.GammaAsymp.tendsto_log_Gamma_linear
#print axioms PateAllOrders.GammaAsymp.tendsto_log_Gamma_prefactor
#print axioms PateAllOrders.GammaAsymp.xlogx_sub_mono
#print axioms PateAllOrders.GammaAsymp.xlogx_sub_step
#print axioms PateAllOrders.GammaBlocks.convex_block
#print axioms PateAllOrders.GammaBlocks.convex_offset
#print axioms PateAllOrders.GammaBlocks.first_deriv
#print axioms PateAllOrders.GammaBlocks.normalize
#print axioms PateAllOrders.GammaBlocks.reciprocal_pair
#print axioms PateAllOrders.GammaBlocks.second_sum
#print axioms PateAllOrders.GammaBlocks.shift_deriv
#print axioms PateAllOrders.GammaBlocks.shift_pos
#print axioms PateAllOrders.GammaBlocks.term_deriv
#print axioms PateAllOrders.H1
#print axioms PateAllOrders.H2_log
#print axioms PateAllOrders.H2_scale
#print axioms PateAllOrders.L_floor
#print axioms PateAllOrders.L_strict
#print axioms PateAllOrders.L_test
#print axioms PateAllOrders.P_blocks
#print axioms PateAllOrders.P_cast
#print axioms PateAllOrders.P_diag
#print axioms PateAllOrders.P_pos
#print axioms PateAllOrders.Q_blocks
#print axioms PateAllOrders.Q_nonneg
#print axioms PateAllOrders.Q_one
#print axioms PateAllOrders.Q_pos
#print axioms PateAllOrders.Q_zero
#print axioms PateAllOrders.Radial.H_above
#print axioms PateAllOrders.Radial.H_anti
#print axioms PateAllOrders.Radial.H_below
#print axioms PateAllOrders.Radial.H_bounds
#print axioms PateAllOrders.Radial.H_cont
#print axioms PateAllOrders.Radial.H_deriv
#print axioms PateAllOrders.Radial.H_integral
#print axioms PateAllOrders.Radial.H_meas
#print axioms PateAllOrders.Radial.H_minorant
#print axioms PateAllOrders.Radial.H_tangent
#print axioms PateAllOrders.Radial.H_unit
#print axioms PateAllOrders.Radial.H_zero
#print axioms PateAllOrders.Radial.UnitBound.boundH
#print axioms PateAllOrders.Radial.UnitBound.boundK
#print axioms PateAllOrders.Radial.UnitBound.contH
#print axioms PateAllOrders.Radial.UnitBound.derivK
#print axioms PateAllOrders.Radial.UnitBound.intH
#print axioms PateAllOrders.Radial.UnitBound.intK
#print axioms PateAllOrders.Radial.UnitBound.int_mul
#print axioms PateAllOrders.Radial.UnitBound.meas
#print axioms PateAllOrders.Radial.UnitBound.smoothK
#print axioms PateAllOrders.Radial.ab_order
#print axioms PateAllOrders.Radial.abc_pos
#print axioms PateAllOrders.Radial.aval_decreasing
#print axioms PateAllOrders.Radial.aval_deriv
#print axioms PateAllOrders.Radial.aval_half
#print axioms PateAllOrders.Radial.aval_meas
#print axioms PateAllOrders.Radial.aval_smooth
#print axioms PateAllOrders.Radial.aval_threshold
#print axioms PateAllOrders.Radial.aw_integrable
#print axioms PateAllOrders.Radial.aw_pos
#print axioms PateAllOrders.Radial.barrier
#print axioms PateAllOrders.Radial.base_bounds
#print axioms PateAllOrders.Radial.base_deriv
#print axioms PateAllOrders.Radial.base_smooth
#print axioms PateAllOrders.Radial.beta_const
#print axioms PateAllOrders.Radial.beta_deriv
#print axioms PateAllOrders.Radial.beta_integral
#print axioms PateAllOrders.Radial.beta_log
#print axioms PateAllOrders.Radial.beta_meas
#print axioms PateAllOrders.Radial.beta_recurrence
#print axioms PateAllOrders.Radial.beta_shape
#print axioms PateAllOrders.Radial.beta_smooth
#print axioms PateAllOrders.Radial.bonusFor_eq_add
#print axioms PateAllOrders.Radial.bonusFor_meas
#print axioms PateAllOrders.Radial.bonusHigh_pos
#print axioms PateAllOrders.Radial.bonusUnif_pos
#print axioms PateAllOrders.Radial.bonus_meas
#print axioms PateAllOrders.Radial.bonus_pos
#print axioms PateAllOrders.Radial.bval_cont
#print axioms PateAllOrders.Radial.bval_meas
#print axioms PateAllOrders.Radial.bval_sq
#print axioms PateAllOrders.Radial.bval_tangent
#print axioms PateAllOrders.Radial.bw_eq
#print axioms PateAllOrders.Radial.bw_integrable
#print axioms PateAllOrders.Radial.cancel_gamma
#print axioms PateAllOrders.Radial.capR_one
#print axioms PateAllOrders.Radial.cap_bounds
#print axioms PateAllOrders.Radial.cap_correction
#print axioms PateAllOrders.Radial.cap_deriv
#print axioms PateAllOrders.Radial.cap_smooth
#print axioms PateAllOrders.Radial.chord
#print axioms PateAllOrders.Radial.coeff_limit
#print axioms PateAllOrders.Radial.coeff_pos
#print axioms PateAllOrders.Radial.cost_bounds
#print axioms PateAllOrders.Radial.cost_limits
#print axioms PateAllOrders.Radial.cost_meas
#print axioms PateAllOrders.Radial.cval_eq
#print axioms PateAllOrders.Radial.cval_lower
#print axioms PateAllOrders.Radial.cval_upper
#print axioms PateAllOrders.Radial.cw_integrable
#print axioms PateAllOrders.Radial.delta_pos
#print axioms PateAllOrders.Radial.derivative_bounds
#print axioms PateAllOrders.Radial.ell_bound
#print axioms PateAllOrders.Radial.ell_deriv
#print axioms PateAllOrders.Radial.ell_eq
#print axioms PateAllOrders.Radial.ell_meas
#print axioms PateAllOrders.Radial.ell_ode
#print axioms PateAllOrders.Radial.ell_shape
#print axioms PateAllOrders.Radial.ell_smooth
#print axioms PateAllOrders.Radial.ell_smooth_two
#print axioms PateAllOrders.Radial.endpoints
#print axioms PateAllOrders.Radial.envelope
#print axioms PateAllOrders.Radial.excess_bounds
#print axioms PateAllOrders.Radial.exp_max
#print axioms PateAllOrders.Radial.fee_meas
#print axioms PateAllOrders.Radial.flux_deriv
#print axioms PateAllOrders.Radial.flux_mass
#print axioms PateAllOrders.Radial.flux_one
#print axioms PateAllOrders.Radial.flux_zero
#print axioms PateAllOrders.Radial.gamma_gap
#print axioms PateAllOrders.Radial.gap_integral
#print axioms PateAllOrders.Radial.highCoeff_eq
#print axioms PateAllOrders.Radial.highCoeff_ge_kappaUnif
#print axioms PateAllOrders.Radial.highCoeff_pos
#print axioms PateAllOrders.Radial.hinge_deriv
#print axioms PateAllOrders.Radial.kappaUnif_pos
#print axioms PateAllOrders.Radial.kappa_pos
#print axioms PateAllOrders.Radial.kernel_bound
#print axioms PateAllOrders.Radial.kernel_deriv
#print axioms PateAllOrders.Radial.kernel_integrable
#print axioms PateAllOrders.Radial.kernel_meas
#print axioms PateAllOrders.Radial.kernel_pos
#print axioms PateAllOrders.Radial.kernel_root
#print axioms PateAllOrders.Radial.kernel_second
#print axioms PateAllOrders.Radial.kernel_unit
#print axioms PateAllOrders.Radial.lam_pos
#print axioms PateAllOrders.Radial.lam_sq
#print axioms PateAllOrders.Radial.logBound
#print axioms PateAllOrders.Radial.log_gap
#print axioms PateAllOrders.Radial.log_weight_norm
#print axioms PateAllOrders.Radial.loss_bound
#print axioms PateAllOrders.Radial.margin_high
#print axioms PateAllOrders.Radial.margin_low
#print axioms PateAllOrders.Radial.minorant_deriv
#print axioms PateAllOrders.Radial.mult_bounds
#print axioms PateAllOrders.Radial.mult_deriv
#print axioms PateAllOrders.Radial.mult_gradient
#print axioms PateAllOrders.Radial.mult_limit
#print axioms PateAllOrders.Radial.mult_loss
#print axioms PateAllOrders.Radial.mult_smooth
#print axioms PateAllOrders.Radial.mult_source
#print axioms PateAllOrders.Radial.pointwise_cost
#print axioms PateAllOrders.Radial.powBound
#print axioms PateAllOrders.Radial.price_bound
#print axioms PateAllOrders.Radial.price_le
#print axioms PateAllOrders.Radial.price_limit
#print axioms PateAllOrders.Radial.price_meas
#print axioms PateAllOrders.Radial.price_meas_d
#print axioms PateAllOrders.Radial.primitive_deriv
#print axioms PateAllOrders.Radial.primitive_zero
#print axioms PateAllOrders.Radial.quad_pos
#print axioms PateAllOrders.Radial.ramp_bounds
#print axioms PateAllOrders.Radial.ramp_deriv
#print axioms PateAllOrders.Radial.ramp_eq
#print axioms PateAllOrders.Radial.ramp_limit
#print axioms PateAllOrders.Radial.ramp_lower
#print axioms PateAllOrders.Radial.ramp_smooth
#print axioms PateAllOrders.Radial.ramp_zero
#print axioms PateAllOrders.Radial.rate_deriv
#print axioms PateAllOrders.Radial.rate_loss
#print axioms PateAllOrders.Radial.ratio_pos
#print axioms PateAllOrders.Radial.raw_margin_ge
#print axioms PateAllOrders.Radial.resolvent_subtract
#print axioms PateAllOrders.Radial.rho_lt
#print axioms PateAllOrders.Radial.rho_pos
#print axioms PateAllOrders.Radial.rho_sq_div_three_ge
#print axioms PateAllOrders.Radial.root_mass
#print axioms PateAllOrders.Radial.scale_floor
#print axioms PateAllOrders.Radial.shapePrimitive_cont
#print axioms PateAllOrders.Radial.shapePrimitive_deriv
#print axioms PateAllOrders.Radial.shape_bound
#print axioms PateAllOrders.Radial.shape_deriv
#print axioms PateAllOrders.Radial.shape_deriv_aux
#print axioms PateAllOrders.Radial.shape_eq
#print axioms PateAllOrders.Radial.shape_meas
#print axioms PateAllOrders.Radial.slack_pos
#print axioms PateAllOrders.Radial.small_radii
#print axioms PateAllOrders.Radial.smoothCost_deriv
#print axioms PateAllOrders.Radial.smooth_bounds
#print axioms PateAllOrders.Radial.smooth_of_deriv
#print axioms PateAllOrders.Radial.smooth_one
#print axioms PateAllOrders.Radial.soft_bounds
#print axioms PateAllOrders.Radial.soft_den
#print axioms PateAllOrders.Radial.soft_deriv
#print axioms PateAllOrders.Radial.soft_limit
#print axioms PateAllOrders.Radial.soft_smooth
#print axioms PateAllOrders.Radial.soft_zero
#print axioms PateAllOrders.Radial.square_energy
#print axioms PateAllOrders.Radial.square_source
#print axioms PateAllOrders.Radial.strict_margin
#print axioms PateAllOrders.Radial.strict_unified_margin
#print axioms PateAllOrders.Radial.tau_pos
#print axioms PateAllOrders.Radial.transK_meas
#print axioms PateAllOrders.Radial.unit_ae
#print axioms PateAllOrders.Radial.unit_pos
#print axioms PateAllOrders.Radial.weight_integrable
#print axioms PateAllOrders.Radial.weight_mass
#print axioms PateAllOrders.Radial.weight_pos
#print axioms PateAllOrders.Radial.weight_y
#print axioms PateAllOrders.Radial.weight_y2
#print axioms PateAllOrders.Radial.weight_y_int
#print axioms PateAllOrders.Radial.zeta_bound
#print axioms PateAllOrders.Radial.zeta_lt
#print axioms PateAllOrders.RankCases.all_gains
#print axioms PateAllOrders.RankCases.defect_nonneg
#print axioms PateAllOrders.RankCases.five_estimates
#print axioms PateAllOrders.RankCases.five_small
#print axioms PateAllOrders.RankCases.four_estimates
#print axioms PateAllOrders.RankCases.ordinary
#print axioms PateAllOrders.RankCases.pad_diag
#print axioms PateAllOrders.RankCases.pad_psd
#print axioms PateAllOrders.RankCases.power_trace
#print axioms PateAllOrders.RankCases.quartic
#print axioms PateAllOrders.RankCases.quartic_gain
#print axioms PateAllOrders.RankCases.quintic
#print axioms PateAllOrders.RankCases.ratio_steps
#print axioms PateAllOrders.RankCases.singular_gain
#print axioms PateAllOrders.RankCases.strict_sphere
#print axioms PateAllOrders.RankCases.strict_steps
#print axioms PateAllOrders.RankCases.to_four
#print axioms PateAllOrders.RankCases.unpad
#print axioms PateAllOrders.Resolvent.Frame.action
#print axioms PateAllOrders.Resolvent.Frame.basis_sq
#print axioms PateAllOrders.Resolvent.Frame.coeff_bound
#print axioms PateAllOrders.Resolvent.Frame.coord_inv
#print axioms PateAllOrders.Resolvent.Frame.cs
#print axioms PateAllOrders.Resolvent.Frame.d_eq
#print axioms PateAllOrders.Resolvent.Frame.diag_eq
#print axioms PateAllOrders.Resolvent.Frame.diagonalize
#print axioms PateAllOrders.Resolvent.Frame.expanded
#print axioms PateAllOrders.Resolvent.Frame.extract
#print axioms PateAllOrders.Resolvent.Frame.first_moment
#print axioms PateAllOrders.Resolvent.Frame.isometry
#print axioms PateAllOrders.Resolvent.Frame.k_eq
#print axioms PateAllOrders.Resolvent.Frame.left_radius
#print axioms PateAllOrders.Resolvent.Frame.lift_sq
#print axioms PateAllOrders.Resolvent.Frame.log_domination
#print axioms PateAllOrders.Resolvent.Frame.log_eq
#print axioms PateAllOrders.Resolvent.Frame.log_weight
#print axioms PateAllOrders.Resolvent.Frame.modes_deriv
#print axioms PateAllOrders.Resolvent.Frame.modes_norm
#print axioms PateAllOrders.Resolvent.Frame.modes_zero
#print axioms PateAllOrders.Resolvent.Frame.pair
#print axioms PateAllOrders.Resolvent.Frame.parseval
#print axioms PateAllOrders.Resolvent.Frame.part_integral
#print axioms PateAllOrders.Resolvent.Frame.phi_bounded
#print axioms PateAllOrders.Resolvent.Frame.phi_deriv
#print axioms PateAllOrders.Resolvent.Frame.phi_diff
#print axioms PateAllOrders.Resolvent.Frame.phi_zero
#print axioms PateAllOrders.Resolvent.Frame.point_image
#print axioms PateAllOrders.Resolvent.Frame.quadratic
#print axioms PateAllOrders.Resolvent.Frame.resolve
#print axioms PateAllOrders.Resolvent.Frame.right_product
#print axioms PateAllOrders.Resolvent.Frame.right_radius
#print axioms PateAllOrders.Resolvent.Frame.right_weight
#print axioms PateAllOrders.Resolvent.Frame.square_eq
#print axioms PateAllOrders.Resolvent.Frame.tangent_sum
#print axioms PateAllOrders.Resolvent.Frame.trace_eq
#print axioms PateAllOrders.Resolvent.Frame.undo
#print axioms PateAllOrders.Resolvent.Frame.vector_bound
#print axioms PateAllOrders.Resolvent.Frame.vector_deriv
#print axioms PateAllOrders.Resolvent.Frame.vector_zero
#print axioms PateAllOrders.Resolvent.Frame.zero_coeff
#print axioms PateAllOrders.Resolvent.T_cancel
#print axioms PateAllOrders.Resolvent.T_det
#print axioms PateAllOrders.Resolvent.T_expand
#print axioms PateAllOrders.Resolvent.T_pos
#print axioms PateAllOrders.Resolvent.T_solve
#print axioms PateAllOrders.Resolvent.absolute_log
#print axioms PateAllOrders.Resolvent.adjoint
#print axioms PateAllOrders.Resolvent.column
#print axioms PateAllOrders.Resolvent.decay
#print axioms PateAllOrders.Resolvent.diag_bound
#print axioms PateAllOrders.Resolvent.diag_real
#print axioms PateAllOrders.Resolvent.diffKernel_integral
#print axioms PateAllOrders.Resolvent.field_bound
#print axioms PateAllOrders.Resolvent.field_eq
#print axioms PateAllOrders.Resolvent.field_pair
#print axioms PateAllOrders.Resolvent.field_sq
#print axioms PateAllOrders.Resolvent.forward
#print axioms PateAllOrders.Resolvent.green_bound
#print axioms PateAllOrders.Resolvent.green_ratio
#print axioms PateAllOrders.Resolvent.green_slice_int
#print axioms PateAllOrders.Resolvent.green_slice_lower
#print axioms PateAllOrders.Resolvent.h_bound
#print axioms PateAllOrders.Resolvent.harmonic
#print axioms PateAllOrders.Resolvent.integrated_equation
#print axioms PateAllOrders.Resolvent.inverse_integral
#print axioms PateAllOrders.Resolvent.k_bound
#print axioms PateAllOrders.Resolvent.k_deriv
#print axioms PateAllOrders.Resolvent.k_sum
#print axioms PateAllOrders.Resolvent.kernel_deriv
#print axioms PateAllOrders.Resolvent.kernel_le
#print axioms PateAllOrders.Resolvent.kernel_nn
#print axioms PateAllOrders.Resolvent.meas_det
#print axioms PateAllOrders.Resolvent.meas_inverse
#print axioms PateAllOrders.Resolvent.product_radius
#print axioms PateAllOrders.Resolvent.q_eq
#print axioms PateAllOrders.Resolvent.radius_basis
#print axioms PateAllOrders.Resolvent.radius_one
#print axioms PateAllOrders.Resolvent.ratio_deriv
#print axioms PateAllOrders.Resolvent.ratio_lim
#print axioms PateAllOrders.Resolvent.rectangle
#print axioms PateAllOrders.Resolvent.scale_deriv
#print axioms PateAllOrders.Resolvent.scale_pos
#print axioms PateAllOrders.Resolvent.scaling
#print axioms PateAllOrders.Resolvent.slope_factor
#print axioms PateAllOrders.Resolvent.smooth_det
#print axioms PateAllOrders.Resolvent.smooth_inverse
#print axioms PateAllOrders.Resolvent.smooth_product
#print axioms PateAllOrders.Resolvent.strip_slope
#print axioms PateAllOrders.Resolvent.tangent
#print axioms PateAllOrders.Resolvent.trace_bound
#print axioms PateAllOrders.Resolvent.trace_ineq
#print axioms PateAllOrders.Resolvent.trace_uniform
#print axioms PateAllOrders.Resolvent.triangle_slope_factor
#print axioms PateAllOrders.Secant.linear_lower
#print axioms PateAllOrders.Secant.linear_strict
#print axioms PateAllOrders.Secant.monotone_step
#print axioms PateAllOrders.Secant.strict_of_midpoint
#print axioms PateAllOrders.Secant.strict_step
#print axioms PateAllOrders.Secant.upper
#print axioms PateAllOrders.SpecGate.lock_conditional_centering
#print axioms PateAllOrders.SpecGate.lock_fixed_positive_rays
#print axioms PateAllOrders.SpecGate.lock_negative_powers_and_inversion
#print axioms PateAllOrders.SpecGate.lock_origin_curvature_formula
#print axioms PateAllOrders.SpecGate.lock_pate_all_orders
#print axioms PateAllOrders.SpecGate.lock_quantitative_curvature
#print axioms PateAllOrders.SpecGate.lock_real_comparisons
#print axioms PateAllOrders.SpecGate.lock_real_log_convexity
#print axioms PateAllOrders.SpecGate.lock_reciprocal_representation
#print axioms PateAllOrders.SpecGate.lock_resolvent_slope
#print axioms PateAllOrders.SpecGate.lock_resolvent_slope_triangle
#print axioms PateAllOrders.SpecGate.lock_sphere_maximum_decay
#print axioms PateAllOrders.SpecGate.lock_unified_curvature
#print axioms PateAllOrders.SpecGate.lock_unified_fixed_positive_rays
#print axioms PateAllOrders.SpecGate.lock_weighted_sphere
#print axioms PateAllOrders.SpecGate.lock_yuan_parrilo
#print axioms PateAllOrders.Stoch.BoundedTest.nonneg
#print axioms PateAllOrders.Stoch.average_bound
#print axioms PateAllOrders.Stoch.average_tendsto
#print axioms PateAllOrders.Stoch.average_test
#print axioms PateAllOrders.Stoch.bounded_approx
#print axioms PateAllOrders.Stoch.far_origin
#print axioms PateAllOrders.Stoch.flux_deriv
#print axioms PateAllOrders.Stoch.flux_pos
#print axioms PateAllOrders.Stoch.mass
#print axioms PateAllOrders.Stoch.near_origin
#print axioms PateAllOrders.Stoch.shift_bound
#print axioms PateAllOrders.Stoch.sol_bound
#print axioms PateAllOrders.Stoch.sol_deriv
#print axioms PateAllOrders.Stoch.sol_eq
#print axioms PateAllOrders.Stoch.sol_meas
#print axioms PateAllOrders.Stoch.sol_nonneg
#print axioms PateAllOrders.Stoch.sol_pos
#print axioms PateAllOrders.Stoch.sol_smooth
#print axioms PateAllOrders.Stoch.sol_tendsto
#print axioms PateAllOrders.Stoch.source_bound
#print axioms PateAllOrders.Stoch.source_int
#print axioms PateAllOrders.Stoch.source_meas
#print axioms PateAllOrders.Stoch.source_zero
#print axioms PateAllOrders.Stoch.test_bound
#print axioms PateAllOrders.Stoch.test_int
#print axioms PateAllOrders.Stoch.test_strict
#print axioms PateAllOrders.Stoch.upper_flux
#print axioms PateAllOrders.Stoch.w_deriv
#print axioms PateAllOrders.Stoch.w_int
#print axioms PateAllOrders.Stoch.w_pos
#print axioms PateAllOrders.T9
#print axioms PateAllOrders.Tilt.Model.H_joint
#print axioms PateAllOrders.Tilt.Model.Hscore_cont
#print axioms PateAllOrders.Tilt.Model.Hscore_eq
#print axioms PateAllOrders.Tilt.Model.Hscore_ne
#print axioms PateAllOrders.Tilt.Model.K_bound
#print axioms PateAllOrders.Tilt.Model.K_deriv
#print axioms PateAllOrders.Tilt.Model.L2_A
#print axioms PateAllOrders.Tilt.Model.L2_Hscore
#print axioms PateAllOrders.Tilt.Model.L2_X
#print axioms PateAllOrders.Tilt.Model.L2_Y
#print axioms PateAllOrders.Tilt.Model.L2_centered
#print axioms PateAllOrders.Tilt.Model.L2_coord
#print axioms PateAllOrders.Tilt.Model.L2_drift
#print axioms PateAllOrders.Tilt.Model.L2_grad
#print axioms PateAllOrders.Tilt.Model.L2_inv
#print axioms PateAllOrders.Tilt.Model.L2_line
#print axioms PateAllOrders.Tilt.Model.L2_logline
#print axioms PateAllOrders.Tilt.Model.L2_score
#print axioms PateAllOrders.Tilt.Model.L2_u
#print axioms PateAllOrders.Tilt.Model.R_pos
#print axioms PateAllOrders.Tilt.Model.T_smooth
#print axioms PateAllOrders.Tilt.Model.Test.add
#print axioms PateAllOrders.Tilt.Model.Test.adjoint
#print axioms PateAllOrders.Tilt.Model.Test.adjoint_zero
#print axioms PateAllOrders.Tilt.Model.Test.db
#print axioms PateAllOrders.Tilt.Model.Test.global
#print axioms PateAllOrders.Tilt.Model.Test.lower
#print axioms PateAllOrders.Tilt.Model.Test.mem
#print axioms PateAllOrders.Tilt.Model.Test.mul
#print axioms PateAllOrders.Tilt.Model.Test.restrict
#print axioms PateAllOrders.Tilt.Model.V_inner
#print axioms PateAllOrders.Tilt.Model.V_norm
#print axioms PateAllOrders.Tilt.Model.W_L2
#print axioms PateAllOrders.Tilt.Model.W_smooth
#print axioms PateAllOrders.Tilt.Model.X_axis
#print axioms PateAllOrders.Tilt.Model.X_eq
#print axioms PateAllOrders.Tilt.Model.X_ne
#print axioms PateAllOrders.Tilt.Model.X_ne_iff
#print axioms PateAllOrders.Tilt.Model.Y_int
#print axioms PateAllOrders.Tilt.Model.Y_sum
#print axioms PateAllOrders.Tilt.Model.adjSum_energy
#print axioms PateAllOrders.Tilt.Model.adjSum_pair
#print axioms PateAllOrders.Tilt.Model.adj_support
#print axioms PateAllOrders.Tilt.Model.adj_wave
#print axioms PateAllOrders.Tilt.Model.adjoint_identity
#print axioms PateAllOrders.Tilt.Model.adjoint_pair
#print axioms PateAllOrders.Tilt.Model.ae
#print axioms PateAllOrders.Tilt.Model.ae_original
#print axioms PateAllOrders.Tilt.Model.aeν
#print axioms PateAllOrders.Tilt.Model.average_inverse
#print axioms PateAllOrders.Tilt.Model.balance
#print axioms PateAllOrders.Tilt.Model.bdd_int
#print axioms PateAllOrders.Tilt.Model.beta_integrable
#print axioms PateAllOrders.Tilt.Model.beta_stein
#print axioms PateAllOrders.Tilt.Model.bonusFor_int
#print axioms PateAllOrders.Tilt.Model.bonus_int
#print axioms PateAllOrders.Tilt.Model.bounded_dominance
#print axioms PateAllOrders.Tilt.Model.bump_cross
#print axioms PateAllOrders.Tilt.Model.bump_int
#print axioms PateAllOrders.Tilt.Model.bump_score
#print axioms PateAllOrders.Tilt.Model.bump_weight
#print axioms PateAllOrders.Tilt.Model.center_eq
#print axioms PateAllOrders.Tilt.Model.center_int
#print axioms PateAllOrders.Tilt.Model.center_log
#print axioms PateAllOrders.Tilt.Model.centeredU_eq
#print axioms PateAllOrders.Tilt.Model.centeredU_int
#print axioms PateAllOrders.Tilt.Model.centered_deriv
#print axioms PateAllOrders.Tilt.Model.centered_norm
#print axioms PateAllOrders.Tilt.Model.centered_pair
#print axioms PateAllOrders.Tilt.Model.centered_smooth
#print axioms PateAllOrders.Tilt.Model.circular_deficit
#print axioms PateAllOrders.Tilt.Model.circular_sign
#print axioms PateAllOrders.Tilt.Model.closable
#print axioms PateAllOrders.Tilt.Model.closed_pair
#print axioms PateAllOrders.Tilt.Model.coeff_first_int
#print axioms PateAllOrders.Tilt.Model.coeff_first_shift
#print axioms PateAllOrders.Tilt.Model.coeff_second_int
#print axioms PateAllOrders.Tilt.Model.coeff_second_shift
#print axioms PateAllOrders.Tilt.Model.commutator
#print axioms PateAllOrders.Tilt.Model.compact_cut
#print axioms PateAllOrders.Tilt.Model.compact_cut_mul
#print axioms PateAllOrders.Tilt.Model.compare_test
#print axioms PateAllOrders.Tilt.Model.contribution_bound
#print axioms PateAllOrders.Tilt.Model.contribution_eq
#print axioms PateAllOrders.Tilt.Model.coord_le
#print axioms PateAllOrders.Tilt.Model.core_dense
#print axioms PateAllOrders.Tilt.Model.core_dir
#print axioms PateAllOrders.Tilt.Model.core_mem
#print axioms PateAllOrders.Tilt.Model.cost_eq
#print axioms PateAllOrders.Tilt.Model.cost_int
#print axioms PateAllOrders.Tilt.Model.cost_integrable
#print axioms PateAllOrders.Tilt.Model.cost_measurable
#print axioms PateAllOrders.Tilt.Model.cost_transfer
#print axioms PateAllOrders.Tilt.Model.cross_centered_int
#print axioms PateAllOrders.Tilt.Model.cross_eq
#print axioms PateAllOrders.Tilt.Model.cross_int
#print axioms PateAllOrders.Tilt.Model.cut_eq
#print axioms PateAllOrders.Tilt.Model.cut_eventual
#print axioms PateAllOrders.Tilt.Model.cut_jet_limit
#print axioms PateAllOrders.Tilt.Model.cut_le
#print axioms PateAllOrders.Tilt.Model.cut_nn
#print axioms PateAllOrders.Tilt.Model.dW_eq
#print axioms PateAllOrders.Tilt.Model.dW_int
#print axioms PateAllOrders.Tilt.Model.d_inc
#print axioms PateAllOrders.Tilt.Model.d_smooth
#print axioms PateAllOrders.Tilt.Model.db_Y
#print axioms PateAllOrders.Tilt.Model.db_adj
#print axioms PateAllOrders.Tilt.Model.db_cut
#print axioms PateAllOrders.Tilt.Model.db_cut_bound
#print axioms PateAllOrders.Tilt.Model.db_cut_eventual
#print axioms PateAllOrders.Tilt.Model.db_den
#print axioms PateAllOrders.Tilt.Model.db_gauge
#print axioms PateAllOrders.Tilt.Model.db_gauge_bound
#print axioms PateAllOrders.Tilt.Model.db_logw
#print axioms PateAllOrders.Tilt.Model.db_radial
#print axioms PateAllOrders.Tilt.Model.db_sol
#print axioms PateAllOrders.Tilt.Model.db_sol_L2
#print axioms PateAllOrders.Tilt.Model.db_test
#print axioms PateAllOrders.Tilt.Model.db_u
#print axioms PateAllOrders.Tilt.Model.db_w
#print axioms PateAllOrders.Tilt.Model.defect_L2
#print axioms PateAllOrders.Tilt.Model.deficit_eq
#print axioms PateAllOrders.Tilt.Model.deficit_sign
#print axioms PateAllOrders.Tilt.Model.den_ge
#print axioms PateAllOrders.Tilt.Model.den_pos
#print axioms PateAllOrders.Tilt.Model.dens_bound
#print axioms PateAllOrders.Tilt.Model.dens_eq
#print axioms PateAllOrders.Tilt.Model.dens_int
#print axioms PateAllOrders.Tilt.Model.dense_form
#print axioms PateAllOrders.Tilt.Model.der_timesQ
#print axioms PateAllOrders.Tilt.Model.dh_eq
#print axioms PateAllOrders.Tilt.Model.difference_bound
#print axioms PateAllOrders.Tilt.Model.difference_green
#print axioms PateAllOrders.Tilt.Model.difference_log
#print axioms PateAllOrders.Tilt.Model.difference_ode
#print axioms PateAllOrders.Tilt.Model.difference_slope
#print axioms PateAllOrders.Tilt.Model.difference_triangle
#print axioms PateAllOrders.Tilt.Model.directional_equation
#print axioms PateAllOrders.Tilt.Model.div_re
#print axioms PateAllOrders.Tilt.Model.divergence
#print axioms PateAllOrders.Tilt.Model.dq_L2
#print axioms PateAllOrders.Tilt.Model.dq_eq
#print axioms PateAllOrders.Tilt.Model.dq_solve
#print axioms PateAllOrders.Tilt.Model.drift_along
#print axioms PateAllOrders.Tilt.Model.drift_pair
#print axioms PateAllOrders.Tilt.Model.drop_partner
#print axioms PateAllOrders.Tilt.Model.drop_score
#print axioms PateAllOrders.Tilt.Model.drop_weight
#print axioms PateAllOrders.Tilt.Model.dz_inv
#print axioms PateAllOrders.Tilt.Model.dz_jac
#print axioms PateAllOrders.Tilt.Model.dz_radial
#print axioms PateAllOrders.Tilt.Model.dz_wave
#print axioms PateAllOrders.Tilt.Model.energy_int
#print axioms PateAllOrders.Tilt.Model.ev_inc
#print axioms PateAllOrders.Tilt.Model.ev_norm_le
#print axioms PateAllOrders.Tilt.Model.expand_bonus
#print axioms PateAllOrders.Tilt.Model.expectation_beta
#print axioms PateAllOrders.Tilt.Model.factor_bonus
#print axioms PateAllOrders.Tilt.Model.factor_bonusFor
#print axioms PateAllOrders.Tilt.Model.factor_contribution
#print axioms PateAllOrders.Tilt.Model.factor_contributionFor
#print axioms PateAllOrders.Tilt.Model.factor_gain
#print axioms PateAllOrders.Tilt.Model.factor_gainFor
#print axioms PateAllOrders.Tilt.Model.fee_identity
#print axioms PateAllOrders.Tilt.Model.fee_integrable
#print axioms PateAllOrders.Tilt.Model.field_along
#print axioms PateAllOrders.Tilt.Model.field_coord
#print axioms PateAllOrders.Tilt.Model.field_dir
#print axioms PateAllOrders.Tilt.Model.flow_int
#print axioms PateAllOrders.Tilt.Model.flow_positive
#print axioms PateAllOrders.Tilt.Model.flow_strict
#print axioms PateAllOrders.Tilt.Model.flow_test
#print axioms PateAllOrders.Tilt.Model.form_equation
#print axioms PateAllOrders.Tilt.Model.full
#print axioms PateAllOrders.Tilt.Model.gap_cont
#print axioms PateAllOrders.Tilt.Model.gap_eq
#print axioms PateAllOrders.Tilt.Model.gap_explicit
#print axioms PateAllOrders.Tilt.Model.gap_sign
#print axioms PateAllOrders.Tilt.Model.gap_total
#print axioms PateAllOrders.Tilt.Model.gauge_bound
#print axioms PateAllOrders.Tilt.Model.gauge_cont
#print axioms PateAllOrders.Tilt.Model.gauge_pos
#print axioms PateAllOrders.Tilt.Model.gradQ_norm
#print axioms PateAllOrders.Tilt.Model.grad_axes
#print axioms PateAllOrders.Tilt.Model.grad_axis
#print axioms PateAllOrders.Tilt.Model.grad_pair
#print axioms PateAllOrders.Tilt.Model.gram_joint
#print axioms PateAllOrders.Tilt.Model.graph_add
#print axioms PateAllOrders.Tilt.Model.graph_limit
#print axioms PateAllOrders.Tilt.Model.graph_mul
#print axioms PateAllOrders.Tilt.Model.h_bdd
#print axioms PateAllOrders.Tilt.Model.h_smooth
#print axioms PateAllOrders.Tilt.Model.ibp
#print axioms PateAllOrders.Tilt.Model.ibp_cut
#print axioms PateAllOrders.Tilt.Model.int_u_inv
#print axioms PateAllOrders.Tilt.Model.integrable
#print axioms PateAllOrders.Tilt.Model.integral
#print axioms PateAllOrders.Tilt.Model.integral_dens
#print axioms PateAllOrders.Tilt.Model.integralν
#print axioms PateAllOrders.Tilt.Model.intν
#print axioms PateAllOrders.Tilt.Model.invU_int
#print axioms PateAllOrders.Tilt.Model.inv_bdd
#print axioms PateAllOrders.Tilt.Model.inv_bound
#print axioms PateAllOrders.Tilt.Model.inv_joint
#print axioms PateAllOrders.Tilt.Model.inv_smooth
#print axioms PateAllOrders.Tilt.Model.inv_sol
#print axioms PateAllOrders.Tilt.Model.isOpen
#print axioms PateAllOrders.Tilt.Model.j_inc
#print axioms PateAllOrders.Tilt.Model.jac_L2
#print axioms PateAllOrders.Tilt.Model.jac_apply
#print axioms PateAllOrders.Tilt.Model.jac_diag
#print axioms PateAllOrders.Tilt.Model.jac_grad
#print axioms PateAllOrders.Tilt.Model.jac_hol
#print axioms PateAllOrders.Tilt.Model.jac_meas
#print axioms PateAllOrders.Tilt.Model.jac_original
#print axioms PateAllOrders.Tilt.Model.jac_self
#print axioms PateAllOrders.Tilt.Model.jac_smooth
#print axioms PateAllOrders.Tilt.Model.jac_vec
#print axioms PateAllOrders.Tilt.Model.joint_int
#print axioms PateAllOrders.Tilt.Model.joint_meas
#print axioms PateAllOrders.Tilt.Model.k_int
#print axioms PateAllOrders.Tilt.Model.len_ne
#print axioms PateAllOrders.Tilt.Model.len_pos
#print axioms PateAllOrders.Tilt.Model.len_sq
#print axioms PateAllOrders.Tilt.Model.limiting_cost
#print axioms PateAllOrders.Tilt.Model.linear_integrable
#print axioms PateAllOrders.Tilt.Model.local_price
#print axioms PateAllOrders.Tilt.Model.log_L2
#print axioms PateAllOrders.Tilt.Model.log_int
#print axioms PateAllOrders.Tilt.Model.log_slope
#print axioms PateAllOrders.Tilt.Model.mass
#print axioms PateAllOrders.Tilt.Model.mass_pos
#print axioms PateAllOrders.Tilt.Model.matrix_equation
#print axioms PateAllOrders.Tilt.Model.mean_cont
#print axioms PateAllOrders.Tilt.Model.meas_flow
#print axioms PateAllOrders.Tilt.Model.meas_on
#print axioms PateAllOrders.Tilt.Model.mixed_exp
#print axioms PateAllOrders.Tilt.Model.moment_slope
#print axioms PateAllOrders.Tilt.Model.no_score
#print axioms PateAllOrders.Tilt.Model.other_L2
#print axioms PateAllOrders.Tilt.Model.outlay_int
#print axioms PateAllOrders.Tilt.Model.outlay_lim
#print axioms PateAllOrders.Tilt.Model.outlay_meas
#print axioms PateAllOrders.Tilt.Model.pair_eq
#print axioms PateAllOrders.Tilt.Model.pair_int
#print axioms PateAllOrders.Tilt.Model.poly_majorant
#print axioms PateAllOrders.Tilt.Model.potential_hol
#print axioms PateAllOrders.Tilt.Model.product_jac
#print axioms PateAllOrders.Tilt.Model.q_smooth
#print axioms PateAllOrders.Tilt.Model.r_real
#print axioms PateAllOrders.Tilt.Model.r_sq
#print axioms PateAllOrders.Tilt.Model.radial_first
#print axioms PateAllOrders.Tilt.Model.radial_ibp
#print axioms PateAllOrders.Tilt.Model.radial_ibp_first
#print axioms PateAllOrders.Tilt.Model.radial_ibp_second
#print axioms PateAllOrders.Tilt.Model.radial_law_first
#print axioms PateAllOrders.Tilt.Model.radial_law_second
#print axioms PateAllOrders.Tilt.Model.radial_second
#print axioms PateAllOrders.Tilt.Model.radial_sign
#print axioms PateAllOrders.Tilt.Model.radial_strict
#print axioms PateAllOrders.Tilt.Model.radius_int
#print axioms PateAllOrders.Tilt.Model.radius_nn
#print axioms PateAllOrders.Tilt.Model.ray_floor
#print axioms PateAllOrders.Tilt.Model.ray_floorFor
#print axioms PateAllOrders.Tilt.Model.ray_rescale
#print axioms PateAllOrders.Tilt.Model.rdot_int
#print axioms PateAllOrders.Tilt.Model.reference_deriv
#print axioms PateAllOrders.Tilt.Model.reference_equation
#print axioms PateAllOrders.Tilt.Model.reference_log
#print axioms PateAllOrders.Tilt.Model.regular_graph
#print axioms PateAllOrders.Tilt.Model.remainder_nn
#print axioms PateAllOrders.Tilt.Model.rescaled_bound
#print axioms PateAllOrders.Tilt.Model.rescaled_boundFor
#print axioms PateAllOrders.Tilt.Model.residual_cost
#print axioms PateAllOrders.Tilt.Model.residual_equation
#print axioms PateAllOrders.Tilt.Model.residual_pair
#print axioms PateAllOrders.Tilt.Model.restore_mass
#print axioms PateAllOrders.Tilt.Model.revenue_int
#print axioms PateAllOrders.Tilt.Model.revenue_pair
#print axioms PateAllOrders.Tilt.Model.same_ae
#print axioms PateAllOrders.Tilt.Model.scalar_equation
#print axioms PateAllOrders.Tilt.Model.scaled_log
#print axioms PateAllOrders.Tilt.Model.score_hol
#print axioms PateAllOrders.Tilt.Model.score_sq
#print axioms PateAllOrders.Tilt.Model.score_square
#print axioms PateAllOrders.Tilt.Model.shape_int
#print axioms PateAllOrders.Tilt.Model.slope_estimate
#print axioms PateAllOrders.Tilt.Model.slope_strict
#print axioms PateAllOrders.Tilt.Model.slope_triangle
#print axioms PateAllOrders.Tilt.Model.smooth_Hscore
#print axioms PateAllOrders.Tilt.Model.smooth_Y
#print axioms PateAllOrders.Tilt.Model.smooth_cut
#print axioms PateAllOrders.Tilt.Model.smooth_cut_mul
#print axioms PateAllOrders.Tilt.Model.smooth_den
#print axioms PateAllOrders.Tilt.Model.smooth_drift
#print axioms PateAllOrders.Tilt.Model.smooth_gauge
#print axioms PateAllOrders.Tilt.Model.smooth_logw
#print axioms PateAllOrders.Tilt.Model.smooth_score
#print axioms PateAllOrders.Tilt.Model.smooth_u
#print axioms PateAllOrders.Tilt.Model.smooth_w
#print axioms PateAllOrders.Tilt.Model.smooth_χ
#print axioms PateAllOrders.Tilt.Model.sol_L2
#print axioms PateAllOrders.Tilt.Model.sol_bound
#print axioms PateAllOrders.Tilt.Model.sol_smooth
#print axioms PateAllOrders.Tilt.Model.sol_split
#print axioms PateAllOrders.Tilt.Model.solution_eq
#print axioms PateAllOrders.Tilt.Model.split_field
#print axioms PateAllOrders.Tilt.Model.squareH_int
#print axioms PateAllOrders.Tilt.Model.squareMean_cont
#print axioms PateAllOrders.Tilt.Model.squareMean_int
#print axioms PateAllOrders.Tilt.Model.squareMean_scalar
#print axioms PateAllOrders.Tilt.Model.squareMean_sign
#print axioms PateAllOrders.Tilt.Model.squareν
#print axioms PateAllOrders.Tilt.Model.stein_continuous
#print axioms PateAllOrders.Tilt.Model.stein_identity
#print axioms PateAllOrders.Tilt.Model.stochastic_dominance
#print axioms PateAllOrders.Tilt.Model.support_cut
#print axioms PateAllOrders.Tilt.Model.support_cut_le
#print axioms PateAllOrders.Tilt.Model.testK
#print axioms PateAllOrders.Tilt.Model.test_L2
#print axioms PateAllOrders.Tilt.Model.test_cross
#print axioms PateAllOrders.Tilt.Model.test_cross_int
#print axioms PateAllOrders.Tilt.Model.test_cut
#print axioms PateAllOrders.Tilt.Model.test_linear
#print axioms PateAllOrders.Tilt.Model.test_meas
#print axioms PateAllOrders.Tilt.Model.test_pair
#print axioms PateAllOrders.Tilt.Model.test_smooth
#print axioms PateAllOrders.Tilt.Model.test_total
#print axioms PateAllOrders.Tilt.Model.test_zero
#print axioms PateAllOrders.Tilt.Model.tilted_bound
#print axioms PateAllOrders.Tilt.Model.tilted_boundFor
#print axioms PateAllOrders.Tilt.Model.timesQ_bound
#print axioms PateAllOrders.Tilt.Model.timesQ_eq
#print axioms PateAllOrders.Tilt.Model.totalU_bound
#print axioms PateAllOrders.Tilt.Model.totalU_deriv
#print axioms PateAllOrders.Tilt.Model.trace_int
#print axioms PateAllOrders.Tilt.Model.transK_L2
#print axioms PateAllOrders.Tilt.Model.transfer
#print axioms PateAllOrders.Tilt.Model.u_cast
#print axioms PateAllOrders.Tilt.Model.u_eq
#print axioms PateAllOrders.Tilt.Model.u_meas
#print axioms PateAllOrders.Tilt.Model.u_pos
#print axioms PateAllOrders.Tilt.Model.unit
#print axioms PateAllOrders.Tilt.Model.unit_norm
#print axioms PateAllOrders.Tilt.Model.value_ne
#print axioms PateAllOrders.Tilt.Model.variance
#print axioms PateAllOrders.Tilt.Model.volume_ac
#print axioms PateAllOrders.Tilt.Model.w_cont
#print axioms PateAllOrders.Tilt.Model.w_exp
#print axioms PateAllOrders.Tilt.Model.w_nn
#print axioms PateAllOrders.Tilt.Model.w_zero
#print axioms PateAllOrders.Tilt.Model.wave_lp
#print axioms PateAllOrders.Tilt.Model.wave_norm
#print axioms PateAllOrders.Tilt.Model.wave_smooth
#print axioms PateAllOrders.Tilt.Model.weightQ_smooth
#print axioms PateAllOrders.Tilt.Model.weight_const
#print axioms PateAllOrders.Tilt.Model.ν_sign
#print axioms PateAllOrders.Tilt.TestsPositive.extend
#print axioms PateAllOrders.Tilt.TestsPositive.strict
#print axioms PateAllOrders.Tilt.asL2_add
#print axioms PateAllOrders.Tilt.asL2_ae
#print axioms PateAllOrders.Tilt.asL2_eq
#print axioms PateAllOrders.Tilt.asL2_limit
#print axioms PateAllOrders.Tilt.asL2_mul
#print axioms PateAllOrders.Tilt.asL2_sub
#print axioms PateAllOrders.Tilt.asL2_sum
#print axioms PateAllOrders.Tilt.axis_herm
#print axioms PateAllOrders.Tilt.axis_sum
#print axioms PateAllOrders.Tilt.d_db
#print axioms PateAllOrders.Tilt.d_dz
#print axioms PateAllOrders.Tilt.d_partial
#print axioms PateAllOrders.Tilt.db_add
#print axioms PateAllOrders.Tilt.db_axes
#print axioms PateAllOrders.Tilt.db_chain
#print axioms PateAllOrders.Tilt.db_congr
#print axioms PateAllOrders.Tilt.db_conj
#print axioms PateAllOrders.Tilt.db_const
#print axioms PateAllOrders.Tilt.db_const_mul
#print axioms PateAllOrders.Tilt.db_direction
#print axioms PateAllOrders.Tilt.db_dz
#print axioms PateAllOrders.Tilt.db_holo
#print axioms PateAllOrders.Tilt.db_line
#print axioms PateAllOrders.Tilt.db_mul
#print axioms PateAllOrders.Tilt.db_radius
#print axioms PateAllOrders.Tilt.db_sq
#print axioms PateAllOrders.Tilt.db_sub
#print axioms PateAllOrders.Tilt.db_sum
#print axioms PateAllOrders.Tilt.diff_cast
#print axioms PateAllOrders.Tilt.diff_conj
#print axioms PateAllOrders.Tilt.dz_congr
#print axioms PateAllOrders.Tilt.dz_conj
#print axioms PateAllOrders.Tilt.dz_const
#print axioms PateAllOrders.Tilt.dz_const_mul
#print axioms PateAllOrders.Tilt.dz_holo
#print axioms PateAllOrders.Tilt.dz_mul
#print axioms PateAllOrders.Tilt.dz_sub
#print axioms PateAllOrders.Tilt.dz_sum
#print axioms PateAllOrders.Tilt.energy_coord
#print axioms PateAllOrders.Tilt.energy_mul_bound
#print axioms PateAllOrders.Tilt.fderiv_line
#print axioms PateAllOrders.Tilt.herm_axis
#print axioms PateAllOrders.Tilt.hol
#print axioms PateAllOrders.Tilt.inner_as
#print axioms PateAllOrders.Tilt.integral_db
#print axioms PateAllOrders.Tilt.integral_partial
#print axioms PateAllOrders.Tilt.norm_as
#print axioms PateAllOrders.Tilt.point_price
#print axioms PateAllOrders.Tilt.rdot_abs
#print axioms PateAllOrders.Tilt.rdot_add
#print axioms PateAllOrders.Tilt.rdot_scale
#print axioms PateAllOrders.Tilt.rdot_self
#print axioms PateAllOrders.Tilt.re_as
#print axioms PateAllOrders.Tilt.real_linear
#print axioms PateAllOrders.Tilt.scalar_cross
#print axioms PateAllOrders.Tilt.scalar_int
#print axioms PateAllOrders.Tilt.scalar_mass
#print axioms PateAllOrders.Tilt.scalar_mean
#print axioms PateAllOrders.Tilt.scalar_u
#print axioms PateAllOrders.Tilt.smooth_cast
#print axioms PateAllOrders.Tilt.smooth_conj
#print axioms PateAllOrders.Tilt.smooth_db
#print axioms PateAllOrders.Tilt.smooth_dz
#print axioms PateAllOrders.Tilt.smooth_line
#print axioms PateAllOrders.Tilt.support_db
#print axioms PateAllOrders.Tilt.tail_primitive
#print axioms PateAllOrders.Tilt.weighted_energy
#print axioms PateAllOrders.WeakRadial.Law.apply_profile
#print axioms PateAllOrders.WeakRadial.Law.extend
#print axioms PateAllOrders.WeakRadial.Law.primitive
#print axioms PateAllOrders.WeakRadial.Law.truncated
#print axioms PateAllOrders.WeakRadial.Profile.meas_trim
#print axioms PateAllOrders.WeakRadial.Profile.stop_eq
#print axioms PateAllOrders.WeakRadial.Profile.stopped_bound
#print axioms PateAllOrders.WeakRadial.Profile.trim_bound
#print axioms PateAllOrders.WeakRadial.approx_cut
#print axioms PateAllOrders.WeakRadial.compact_size
#print axioms PateAllOrders.WeakRadial.growth_profile
#print axioms PateAllOrders.WeakRadial.inside
#print axioms PateAllOrders.WeakRadial.lo_hi
#print axioms PateAllOrders.WeakRadial.lo_one
#print axioms PateAllOrders.WeakRadial.lo_pos
#print axioms PateAllOrders.WeakRadial.pass_limit
#print axioms PateAllOrders.WeakRadial.pass_pair
#print axioms PateAllOrders.WeakRadial.primitive_bounds
#print axioms PateAllOrders.WeakRadial.profile_int
#print axioms PateAllOrders.WeakRadial.rearrange
#print axioms PateAllOrders.WeakRadial.scaled_ftc
#print axioms PateAllOrders.WeakRadial.scaled_profile
#print axioms PateAllOrders.Wirtinger.adj_Z
#print axioms PateAllOrders.Wirtinger.adj_db
#print axioms PateAllOrders.Wirtinger.adj_dz
#print axioms PateAllOrders.Wirtinger.adjoint
#print axioms PateAllOrders.Wirtinger.anti_adjoint
#print axioms PateAllOrders.Wirtinger.anti_derivative
#print axioms PateAllOrders.Wirtinger.anti_radial
#print axioms PateAllOrders.Wirtinger.avg_add
#print axioms PateAllOrders.Wirtinger.avg_monomial
#print axioms PateAllOrders.Wirtinger.avg_sub
#print axioms PateAllOrders.Wirtinger.coeff_euler
#print axioms PateAllOrders.Wirtinger.differentiate_number
#print axioms PateAllOrders.Wirtinger.energy
#print axioms PateAllOrders.Wirtinger.energy_bound
#print axioms PateAllOrders.Wirtinger.energy_power
#print axioms PateAllOrders.Wirtinger.ev_adj
#print axioms PateAllOrders.Wirtinger.grade_X
#print axioms PateAllOrders.Wirtinger.grade_free
#print axioms PateAllOrders.Wirtinger.grade_mul
#print axioms PateAllOrders.Wirtinger.grade_one
#print axioms PateAllOrders.Wirtinger.grade_pow
#print axioms PateAllOrders.Wirtinger.grade_prod
#print axioms PateAllOrders.Wirtinger.grade_sum
#print axioms PateAllOrders.Wirtinger.grade_zero
#print axioms PateAllOrders.Wirtinger.holo_radial
#print axioms PateAllOrders.Wirtinger.ibp
#print axioms PateAllOrders.Wirtinger.integrable
#print axioms PateAllOrders.Wirtinger.lap_power
#print axioms PateAllOrders.Wirtinger.lap_radial
#print axioms PateAllOrders.Wirtinger.mixed_pair
#print axioms PateAllOrders.Wirtinger.mon_density
#print axioms PateAllOrders.Wirtinger.number_symm
#print axioms PateAllOrders.Wirtinger.pair_add
#print axioms PateAllOrders.Wirtinger.pair_const
#print axioms PateAllOrders.Wirtinger.pair_integral
#print axioms PateAllOrders.Wirtinger.pair_nat
#print axioms PateAllOrders.Wirtinger.pair_pos
#print axioms PateAllOrders.Wirtinger.pair_self
#print axioms PateAllOrders.Wirtinger.pair_sub
#print axioms PateAllOrders.Wirtinger.pair_sum
#print axioms PateAllOrders.Wirtinger.pair_symm
#print axioms PateAllOrders.Wirtinger.pair_zero
#print axioms PateAllOrders.Wirtinger.power_pair
#print axioms PateAllOrders.Wirtinger.pure_energy
#print axioms PateAllOrders.Wirtinger.radial_db
#print axioms PateAllOrders.Wirtinger.radial_dz
#print axioms PateAllOrders.Wirtinger.radial_eval
#print axioms PateAllOrders.Wirtinger.radius_pair
#print axioms PateAllOrders.Wirtinger.split_anti
#print axioms PateAllOrders.Wirtinger.split_eval
#print axioms PateAllOrders.Wirtinger.split_holo
#print axioms PateAllOrders.Wirtinger.tangential
#print axioms PateAllOrders.Wirtinger.trace_arithmetic
#print axioms PateAllOrders.Wirtinger.trace_cs
#print axioms PateAllOrders.Wirtinger.trace_lap
#print axioms PateAllOrders.Wirtinger.trace_sub
#print axioms PateAllOrders.Wirtinger.trace_symm
#print axioms PateAllOrders.Z_eq
#print axioms PateAllOrders.Z_nonneg
#print axioms PateAllOrders.Z_pos
#print axioms PateAllOrders.Z_tensor
#print axioms PateAllOrders.all_ratio_bounds
#print axioms PateAllOrders.bFactor_eq
#print axioms PateAllOrders.bFactor_floor
#print axioms PateAllOrders.bFactor_mono
#print axioms PateAllOrders.bFactor_pos
#print axioms PateAllOrders.bFactor_strict
#print axioms PateAllOrders.brualdi
#print axioms PateAllOrders.cap_pos
#print axioms PateAllOrders.centered_psd
#print axioms PateAllOrders.comparison_reduction
#print axioms PateAllOrders.conditional_centering
#print axioms PateAllOrders.convex_from_curvature
#print axioms PateAllOrders.convex_from_ray
#print axioms PateAllOrders.copies_psd
#print axioms PateAllOrders.corrected_mono
#print axioms PateAllOrders.corrected_ratio
#print axioms PateAllOrders.curvature_coefficient
#print axioms PateAllOrders.diagonal_copies
#print axioms PateAllOrders.diagonal_equality
#print axioms PateAllOrders.diagonal_limits
#print axioms PateAllOrders.diagonal_real
#print axioms PateAllOrders.diagonal_tensor
#print axioms PateAllOrders.diagonal_tensors_iff
#print axioms PateAllOrders.direct_sum_sphere
#print axioms PateAllOrders.extreme_grams
#print axioms PateAllOrders.first_center
#print axioms PateAllOrders.first_center_all
#print axioms PateAllOrders.first_center_eq
#print axioms PateAllOrders.fixed_positive_rays
#print axioms PateAllOrders.gain_power
#print axioms PateAllOrders.gain_sphere
#print axioms PateAllOrders.gamma_kernel
#print axioms PateAllOrders.gaussian_matching
#print axioms PateAllOrders.gradient_isotropic
#print axioms PateAllOrders.gram_factor
#print axioms PateAllOrders.gram_vectors
#print axioms PateAllOrders.growth_from_convexity
#print axioms PateAllOrders.hilbert_variance_test
#print axioms PateAllOrders.hk_of_square
#print axioms PateAllOrders.integrated_margin
#print axioms PateAllOrders.inverse_integer
#print axioms PateAllOrders.inverse_real_exponents
#print axioms PateAllOrders.isolated_factor
#print axioms PateAllOrders.log_convex_consequences
#print axioms PateAllOrders.log_variance
#print axioms PateAllOrders.low_rank_midpoints
#print axioms PateAllOrders.low_rank_power
#print axioms PateAllOrders.low_rank_ratios
#print axioms PateAllOrders.marcus
#print axioms PateAllOrders.marcus_strict
#print axioms PateAllOrders.matrix_stopping
#print axioms PateAllOrders.minimal_gram
#print axioms PateAllOrders.mono_star
#print axioms PateAllOrders.mono_transport
#print axioms PateAllOrders.monomial_pairing
#print axioms PateAllOrders.multiplier_cost
#print axioms PateAllOrders.negative_powers_and_inversion
#print axioms PateAllOrders.nonzero_diag
#print axioms PateAllOrders.norm_square
#print axioms PateAllOrders.normalize_lc
#print axioms PateAllOrders.of_gram
#print axioms PateAllOrders.orbit_column
#print axioms PateAllOrders.orbit_mono_psd
#print axioms PateAllOrders.orbit_row
#print axioms PateAllOrders.orbit_sum_nonneg
#print axioms PateAllOrders.origin_curvature_formula
#print axioms PateAllOrders.pate_all_orders
#print axioms PateAllOrders.pate_from_log
#print axioms PateAllOrders.per_transport
#print axioms PateAllOrders.perm_eq_sum
#print axioms PateAllOrders.permanent_blocks
#print axioms PateAllOrders.permanent_im_eq_zero
#print axioms PateAllOrders.permanent_nonneg
#print axioms PateAllOrders.permanent_re_nonneg
#print axioms PateAllOrders.polar_integration
#print axioms PateAllOrders.positive_or_zero
#print axioms PateAllOrders.power_of_ratio
#print axioms PateAllOrders.powers_blocks
#print axioms PateAllOrders.principal_empty
#print axioms PateAllOrders.principal_insert
#print axioms PateAllOrders.principal_pair
#print axioms PateAllOrders.principal_step
#print axioms PateAllOrders.principal_univ
#print axioms PateAllOrders.psd_star
#print axioms PateAllOrders.q_div
#print axioms PateAllOrders.q_second
#print axioms PateAllOrders.quantitative_curvature
#print axioms PateAllOrders.quintic_base
#print axioms PateAllOrders.radialFactor_pos
#print axioms PateAllOrders.radialFactor_ratio
#print axioms PateAllOrders.radialFactor_root
#print axioms PateAllOrders.radialRatio_mono
#print axioms PateAllOrders.radialRatio_product
#print axioms PateAllOrders.radial_bounds
#print axioms PateAllOrders.rank_four_from_seven
#print axioms PateAllOrders.rank_four_from_six
#print axioms PateAllOrders.rank_gain
#print axioms PateAllOrders.rank_one_F
#print axioms PateAllOrders.rank_one_P
#print axioms PateAllOrders.rank_one_factorial
#print axioms PateAllOrders.rank_one_factors
#print axioms PateAllOrders.rank_one_prod
#print axioms PateAllOrders.rank_one_ratio
#print axioms PateAllOrders.rank_one_tensor
#print axioms PateAllOrders.rank_positive
#print axioms PateAllOrders.ray_deficits
#print axioms PateAllOrders.ray_variance_identity
#print axioms PateAllOrders.real_comparisons
#print axioms PateAllOrders.real_from_log
#print axioms PateAllOrders.real_log_convexity
#print axioms PateAllOrders.real_mul_re
#print axioms PateAllOrders.real_weights
#print axioms PateAllOrders.reciprocal_representation
#print axioms PateAllOrders.rectangular
#print axioms PateAllOrders.reflected_pair
#print axioms PateAllOrders.represent_log
#print axioms PateAllOrders.resolvent_integration
#print axioms PateAllOrders.resolvent_slope
#print axioms PateAllOrders.resolvent_slope_triangle
#print axioms PateAllOrders.risingStep_pos
#print axioms PateAllOrders.rising_lower_rank
#print axioms PateAllOrders.root_of_ratios
#print axioms PateAllOrders.root_ratio_ceiling
#print axioms PateAllOrders.scalar_margin
#print axioms PateAllOrders.scale_correlation
#print axioms PateAllOrders.second_floor
#print axioms PateAllOrders.second_moment
#print axioms PateAllOrders.second_ratio
#print axioms PateAllOrders.second_test
#print axioms PateAllOrders.separate_bound
#print axioms PateAllOrders.sharp_lc
#print axioms PateAllOrders.sharp_ratios
#print axioms PateAllOrders.shuffle_injective
#print axioms PateAllOrders.shuffle_mono
#print axioms PateAllOrders.singular_strict
#print axioms PateAllOrders.small_rank_convexity
#print axioms PateAllOrders.sphere_from_log
#print axioms PateAllOrders.sphere_limit_and_equality
#print axioms PateAllOrders.sphere_maximum_decay
#print axioms PateAllOrders.stopping_test
#print axioms PateAllOrders.strict_pair
#print axioms PateAllOrders.successive_ratios
#print axioms PateAllOrders.sum_copies
#print axioms PateAllOrders.supermultiplicative_of_log_convex
#print axioms PateAllOrders.tensor_moment_test
#print axioms PateAllOrders.tensor_of_power
#print axioms PateAllOrders.tensor_positive
#print axioms PateAllOrders.tensor_swap
#print axioms PateAllOrders.threshold_eq
#print axioms PateAllOrders.unconditional_power_ranges
#print axioms PateAllOrders.unified_curvature
#print axioms PateAllOrders.unified_fixed_positive_rays
#print axioms PateAllOrders.variance_criterion
#print axioms PateAllOrders.weighted_sphere
#print axioms PateAllOrders.yuan_parrilo
#print axioms PateAllOrders.zero_diagonal
#print axioms PateAllOrders.zero_entry_case
