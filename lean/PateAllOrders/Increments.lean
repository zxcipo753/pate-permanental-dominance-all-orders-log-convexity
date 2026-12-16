module

public import Mathlib

@[expose] public section

noncomputable section

namespace PateAllOrders.Secant

open Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open Set

variable {f : ℝ → ℝ} {x y t : ℝ}

theorem monotone_step (h : ConvexOn ℝ (Ici 0) f)
    (hx : 0 ≤ x) (hxy : x ≤ y) (ht : 0 ≤ t) :
    f (x+t) - f x ≤ f (y+t) - f y := by
  rcases hxy.eq_or_lt with hxy | hxy
  · rw [hxy]
  rcases ht.eq_or_lt with ht | ht
  · simp [← ht]
  have hy : y+t ∈ Ici 0 := mem_Ici.mpr (by linarith)
  have h1 := h.slope_mono_adjacent hx hy hxy (by linarith)
  have h2 := h.slope_mono_adjacent hx hy (show x < x+t by linarith) (by linarith)
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at h1 h2
  apply le_of_mul_le_mul_left _ (by linarith : 0 < y+t-x)
  linarith only [h1,h2]

theorem strict_step (h : StrictConvexOn ℝ (Ici 0) f)
    (hx : 0 ≤ x) (hxy : x < y) (ht : 0 < t) :
    f (x+t) - f x < f (y+t) - f y := by
  have hy : y+t ∈ Ici 0 := mem_Ici.mpr (by linarith)
  have h1 := h.slope_strict_mono_adjacent hx hy hxy (by linarith)
  have h2 := h.slope_strict_mono_adjacent hx hy (show x < x+t by linarith) (by linarith)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)] at h1 h2
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ y+t-x)
  linarith only [h1,h2]

theorem linear_lower (h : ConvexOn ℝ (Ici 0) f) (h0 : f 0 = 0) (ht : 1 ≤ t) :
    t * f 1 ≤ f t := by
  rcases ht.eq_or_lt with he | ht
  · simp [← he]
  have h1 := h.slope_mono_adjacent (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr (zero_le_one.trans ht.le)) zero_lt_one ht
  rw [div_le_div_iff₀ (by norm_num) (by linarith)] at h1
  rw [h0] at h1
  linarith

theorem linear_strict (h : StrictConvexOn ℝ (Ici 0) f) (h0 : f 0 = 0) (ht : 1 < t) :
    t * f 1 < f t := by
  have h1 := h.slope_strict_mono_adjacent (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr (zero_le_one.trans ht.le)) zero_lt_one ht
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)] at h1
  rw [h0] at h1
  linarith

-- A single strict midpoint rules out every affine interval by analytic continuation.
theorem strict_of_midpoint (h : ConvexOn ℝ (Ici 0) f) (hc : ContinuousOn f (Ici 0))
    (ha : AnalyticOnNhd ℝ f (Ioi 0)) (hm : 2*f 1 < f 0 + f 2) :
    StrictConvexOn ℝ (Ici 0) f := by
  apply strictConvexOn_of_slope_strict_mono_adjacent (convex_Ici _)
  intro a b c h0 h1 hab hbc
  refine lt_of_le_of_ne (h.slope_mono_adjacent h0 h1 hab hbc) (fun he => ?_)
  let l := (f c - f b) / (c - b)
  let g (x : ℝ) := f b - l * (b - x)
  have hg : AnalyticOnNhd ℝ g (Ioi 0) := fun _ _ =>
    analyticAt_const.sub (analyticAt_const.mul (analyticAt_const.sub analyticAt_id))
  have hx : 0 ≤ a := h0
  have hi : f =ᶠ[𝓝 ((a+b)/2)] g := by
    filter_upwards [Ioo_mem_nhds (show a < (a+b)/2 by linarith)
      (show (a+b)/2 < b by linarith)] with x hxab
    obtain ⟨hax,hxb⟩ := hxab
    have h0' := h.slope_mono_adjacent h0 (mem_Ici.mpr (by linarith : 0 ≤ b)) hax hxb
    have h1' := h.slope_mono_adjacent (mem_Ici.mpr (by linarith : 0 ≤ x)) h1 hxb hbc
    have he' : f b - f a = l * (b-a) := (div_eq_iff (by linarith : b-a ≠ 0)).mp he
    have hu : f b - f x ≤ l * (b-x) := (div_le_iff₀ (by linarith : 0 < b-x)).mp h1'
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at h0'
    have hl : l * (b-x) ≤ f b - f x := by
      apply le_of_mul_le_mul_left _ (by linarith : 0 < b-a)
      linear_combination h0' - (b-x)*he'
    exact eq_sub_iff_add_eq.mpr (by linarith only [hu,hl])
  have hfg := ha.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_Ioi
    (mem_Ioi.mpr (by linarith : 0 < (a+b)/2)) hi
  have hfg' := hfg.of_subset_closure hc (show ContinuousOn g (Ici 0) by unfold g; fun_prop)
    Ioi_subset_Ici_self (by rw [closure_Ioi])
  have h2 := hfg' (mem_Ici.mpr (by norm_num : (0:ℝ) ≤ 2))
  have hu := hfg' (mem_Ici.mpr zero_le_one)
  have hz := hfg' (mem_Ici.mpr le_rfl)
  unfold g at h2 hu hz
  linarith

theorem upper (h : ConvexOn ℝ (Ici 0) f)
    {r : ℝ} (hl : Tendsto (fun k : ℕ => f k / (k:ℝ)) atTop (𝓝 r))
    (hx : 0 ≤ x) (hxy : x ≤ y) : f y - f x ≤ (y-x)*r := by
  rcases hxy.eq_or_lt with he | hxy
  · simp [he]
  have hy : 0 < y := hx.trans_lt hxy
  have hh := (hl.sub (tendsto_const_nhds (x := f y) |>.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)))).div
      (tendsto_const_nhds (x := (1:ℝ)) |>.sub (tendsto_const_nhds (x := y) |>.div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))) (by norm_num)
  simp only [sub_zero,div_one] at hh
  rw [mul_comm,← div_le_iff₀ (by linarith : 0 < y-x)]
  apply ge_of_tendsto hh
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop y)]
    with k hk
  have hk' : 0 < (k:ℝ) := hy.trans hk
  change _ ≤ (f k / (k:ℝ) - f y / (k:ℝ)) / (1-y/(k:ℝ))
  rw [← sub_div,← div_self hk'.ne', ← sub_div,
    div_div_div_cancel_right₀ hk'.ne']
  exact h.slope_mono_adjacent hx hk'.le hxy hk

end PateAllOrders.Secant

end
