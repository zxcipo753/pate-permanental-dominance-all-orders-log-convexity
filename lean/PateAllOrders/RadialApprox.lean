module

public import PateAllOrders.BoundedApprox

@[expose] public section

noncomputable section

namespace PateAllOrders.WeakRadial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set
variable {C R : ℝ} {q : ℝ → ℝ}

-- Approximate a derivative supported below R while keeping every
-- approximant zero above R + 1. This also bounds their primitives.
theorem approx_cut (ν : Measure ℝ) [SFinite ν]
    (hm : Measurable q) (hb : ∀ x, ‖q x‖ ≤ C) (hk : ∀ x, R < x → q x = 0) :
    ∃ g : ℕ → ℝ → ℝ, (∀ n, Continuous (g n)) ∧ (∀ n x, ‖g n x‖ ≤ C) ∧
      (∀ n x, R+1 < x → g n x = 0) ∧
      ∀ᵐ x ∂ν, Tendsto (fun n => g n x) atTop (𝓝 (q x)) := by
  obtain ⟨g,hc,hb',hl⟩ := Stoch.bounded_approx ν hm hb
  let χ (x : ℝ) := max 0 (min 1 (R+1-x))
  have he (x : ℝ) : χ x * q x = q x := by
    rcases le_or_gt x R with h|h
    · simp [χ,min_eq_left (by linarith : 1 ≤ R+1-x)]
    simp [hk _ h]
  refine ⟨fun n x => χ x * g n x,fun n => Continuous.mul
    (show Continuous χ by unfold χ; fun_prop) (hc n),?_,?_,?_⟩
  · intro n x
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ χ x from le_max_left _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (show χ x ≤ 1 from max_le zero_le_one (min_le_left _ _))).trans (hb' n x)
  · intro n x hx
    simp [χ,max_eq_left ((min_le_right (1:ℝ) (R+1-x)).trans (sub_nonpos.mpr hx.le))]
  filter_upwards [hl] with x hx
  simpa only [he] using hx.const_mul (χ x)

theorem primitive_bounds (hR : 0 < R) (hb : ∀ x, ‖q x‖ ≤ C)
    (hk : ∀ x, R < x → q x = 0) {x : ℝ} (hx : 0 < x) :
    ‖∫ t in (0:ℝ)..x, q t‖ ≤ C*R ∧ ‖x * q x‖ ≤ C*R := by
  have hp := (norm_nonneg _).trans (hb 0)
  have h (y : ℝ) (hy : 0 < y) : ‖∫ t in (0:ℝ)..y, q t‖ ≤ C*y := by
    simpa only [sub_zero,abs_of_pos hy] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y) (fun t _ => hb t)
  rcases le_or_gt x R with hl|hl
  · rw [norm_mul,Real.norm_of_nonneg hx.le,mul_comm x]
    exact ⟨(h x hx).trans (mul_le_mul_of_nonneg_left hl hp),
      mul_le_mul (hb x) hl hx.le hp⟩
  have he : (Set.Iic R).indicator q = q := by
    ext t
    rcases le_or_gt t R with hh|hh
    · exact indicator_of_mem (show t ∈ Iic R from hh) q
    simp [hk t hh,not_le.mpr hh]
  have ht := intervalIntegral.integral_indicator (μ := volume) (f := q)
    (show R ∈ Icc 0 x from ⟨hR.le,hl.le⟩)
  change (∫ y in (0:ℝ)..x, (Set.Iic R).indicator q y) = _ at ht
  rw [he] at ht
  rw [ht,hk x hl,mul_zero,norm_zero]
  exact ⟨h R hR,mul_nonneg hp hR.le⟩

end PateAllOrders.WeakRadial

end
