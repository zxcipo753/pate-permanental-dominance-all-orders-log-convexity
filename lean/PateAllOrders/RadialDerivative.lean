module

public import PateAllOrders.BetaWeight

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open Set Real

variable {s u : ℝ}

theorem aval_deriv (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (aval s) (-bval s u/u) u := by
  let G (x y : ℝ) := -bw s x y/x
  have h0 : 0 < u/2 := by positivity
  have hm : Ioi (u/2) ∈ 𝓝 u := lt_mem_nhds (by linarith)
  have hmeas : ∀ᶠ x in 𝓝 u, AEStronglyMeasurable (aw s x) unitMeasure := by
    filter_upwards [lt_mem_nhds hu] with x hx
    exact (aw_integrable hs hx).aestronglyMeasurable
  have hd : ∀ᵐ y ∂unitMeasure, ∀ x ∈ Ioi (u/2), HasDerivAt (aw s · y) (G x y) x := by
    filter_upwards [unit_ae] with y hy
    intro x hx
    have hx' : 0 < x := h0.trans hx
    have hy' := hy.1
    have he := ((H_deriv (mul_pos hx' hy')).comp x ((hasDerivAt_id' x).mul_const y)).const_mul
      (weight s y)
    convert he using 1
    · rfl
    unfold G bw
    field_simp
    ring
  have hb : ∀ᵐ y ∂unitMeasure, ∀ x ∈ Ioi (u/2), ‖G x y‖ ≤ weight s y/(u/2) := by
    filter_upwards [unit_ae] with y hy
    intro x hx
    have hx' : 0 < x := h0.trans hx
    have hv := mul_pos hx' hy.1
    obtain ⟨hh,_,he,hp,_⟩ := derivative_bounds hv
    rw [he] at hp
    have hw := weight_pos hs hy
    unfold G bw
    rw [neg_div,norm_neg,Real.norm_of_nonneg (by positivity)]
    exact div_le_div₀ hw.le (mul_le_of_le_one_right hw.le
      (sub_le_self 1 (show 0 ≤ (1+x*y)*H (x*y) by positivity))) h0 (mem_Ioi.mp hx).le
  have hi : Integrable (G u) unitMeasure := (bw_integrable hs hu).neg.div_const _
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := aw s) (F' := G)
    hm hmeas (aw_integrable hs hu) hi.aestronglyMeasurable hb
      ((weight_integrable hs).div_const _) hd).2
  unfold G at h
  rw [integral_div,integral_neg] at h
  exact h

theorem aval_decreasing (hs : 0 < s) : StrictAntiOn (aval s) (Ioi (0:ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) (fun _ hx =>
    (aval_deriv hs hx).continuousAt.continuousWithinAt) ?_
  rw [isOpen_Ioi.interior_eq]
  intro x hx
  rw [(aval_deriv hs hx).deriv]
  have hb : 0 < bval s x := by
    apply unit_pos (bw_integrable hs hx)
    intro y hy
    obtain ⟨_,_,he,hp,_⟩ := derivative_bounds (mul_pos (mem_Ioi.mp hx) hy.1)
    rw [he] at hp
    exact mul_pos (weight_pos hs hy) hp
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hb) hx

def primitive (x : ℝ) := exp (-x)*(x*H x-1)

theorem primitive_deriv (hu : 0 < u) :
    HasDerivAt primitive (2*exp (-u)*H u) u := by
  convert (hasDerivAt_id' u).neg.exp.mul
    (((hasDerivAt_id' u).mul (H_deriv hu)).sub_const 1) using 1
  · rfl
  simp only [Pi.neg_apply,Pi.mul_apply]
  field_simp
  ring

theorem primitive_zero : Tendsto primitive (𝓝[>] 0) (𝓝 (-1)) := by
  have h : Tendsto (fun x => x*H x) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) tendsto_id)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_nonneg (mem_Ioi.mp hx).le (H_bounds hx).1
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_le_of_le_one_right (mem_Ioi.mp hx).le (H_bounds hx).2
  have he : Tendsto (fun x : ℝ => exp (-x)) (𝓝[>] 0) (𝓝 (exp (-0))) :=
    (show ContinuousAt (fun x : ℝ => exp (-x)) 0 by fun_prop).continuousWithinAt
  simpa only [primitive,neg_zero,exp_zero,one_mul,zero_sub] using! he.mul (h.sub_const 1)

theorem aval_half (hs : 0 < s) : aval s s < 1/2 := by
  let f (y : ℝ) := primitive (s*y)
  let g (y : ℝ) := 2*exp (-(s*y))*H (s*y)*s
  have hd (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) : HasDerivAt f (g y) y :=
    (primitive_deriv (mul_pos hs hy.1)).comp y (by simpa only [mul_one] using! (hasDerivAt_id' y).const_mul s)
  have hg : Integrable g unitMeasure := by
    have hc : ContinuousOn g (Ioo (0:ℝ) 1) :=
      ((show ContinuousOn (fun y => 2*exp (-(s*y))) (Ioo (0:ℝ) 1) by fun_prop).mul
        (H_cont hs)).mul continuousOn_const
    apply (integrable_const (μ := unitMeasure) (2*s)).mono'
      (hc.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [unit_ae] with y hy
    have hv := mul_pos hs hy.1
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv.le)
    obtain ⟨h0,h1⟩ := H_bounds hv
    rw [Real.norm_of_nonneg (show 0 ≤ g y by unfold g; positivity)]
    unfold g
    calc
      _ ≤ 2*1*1*s := by gcongr
      _ = _ := by ring
  have h0 : Tendsto f (𝓝[>] 0) (𝓝 (-1)) := by
    apply primitive_zero.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using! (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul s
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact mul_pos hs hy
  have h1 : Tendsto f (𝓝[<] 1) (𝓝 (primitive s)) := by
    have he : ContinuousAt f 1 :=
      (primitive_deriv (mul_pos hs zero_lt_one)).continuousAt.comp
        (continuousAt_const.mul continuousAt_id)
    simpa only [f,mul_one] using! (he.continuousWithinAt (s := Iio 1)).tendsto
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by norm_num : (0:ℝ) < 1) hd
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hg) h0 h1
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at he
  have hl : (∫ y, 2*aw s s y ∂unitMeasure) ≤ ∫ y, g y ∂unitMeasure := by
    apply integral_mono_ae ((aw_integrable hs hs).const_mul _) hg
    filter_upwards [unit_ae] with y hy
    have hh := (H_bounds (mul_pos hs hy.1)).1
    have hp := sub_pos.mpr hy.2
    have hw : (1-y)^s ≤ exp (-(s*y)) := by
      rw [rpow_def_of_pos hp,Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hp) hs.le]
    change 2*aw s s y ≤ g y
    unfold aw weight g
    linarith [mul_le_mul_of_nonneg_right hw (mul_nonneg hs.le hh)]
  rw [integral_const_mul,← aval,unitMeasure,he] at hl
  have hh : s*H s < 1 := by
    have hh' := H_below hs
    rw [← one_div,lt_div_iff₀ (by positivity)] at hh'
    linarith [(H_bounds hs).1]
  have hf : primitive s < 0 := mul_neg_of_pos_of_neg (exp_pos _) (sub_neg.mpr hh)
  linarith

theorem aval_threshold (hs : 0 < s) (hu : 0 < u) (h : 1/2 < aval s u) : u < s := by
  by_contra! he
  exact (lt_irrefl _ (h.trans_le ((aval_decreasing hs).antitoneOn hs hu he) |>.trans
    (aval_half hs)))

end PateAllOrders.Radial

end
