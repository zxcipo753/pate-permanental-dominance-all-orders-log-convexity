module

public import PateAllOrders.BetaWeight

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open Real Set

variable {s u : ℝ}

theorem aw_pos (hs : 0 < s) (hu : 0 < u) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    0 < aw s u y := mul_pos (weight_pos hs hy) (derivative_bounds (mul_pos hu hy.1)).1

theorem abc_pos (hs : 0 < s) (hu : 0 < u) :
    0 < aval s u ∧ 0 < bval s u ∧ 0 < cval s u ∧ aval s u < rho s := by
  have ha : 0 < aval s u := unit_pos (aw_integrable hs hu) (fun _ => aw_pos hs hu)
  have hb : 0 < bval s u := by
    apply unit_pos (bw_integrable hs hu)
    intro y hy
    obtain ⟨_,_,he,hp,_⟩ := derivative_bounds (mul_pos hu hy.1)
    exact mul_pos (weight_pos hs hy) (he ▸ hp : 0 < 1-(1+u*y)*H (u*y))
  have hc : 0 < cval s u := unit_pos (cw_integrable hs hu)
    (fun _ hy => mul_pos (mul_pos hu hy.1) (aw_pos hs hu hy))
  exact ⟨ha,hb,hc,by linarith [cval_eq hs hu]⟩

theorem bval_tangent (hs : 0 < s) (hu : 0 < u) :
    bval s u ≤ aval s u * (1-aval s u/rho s) := by
  let r := aval s u/rho s
  have h : bval s u ≤ ∫ y, (1-2*r)*aw s u y + r^2*weight s y ∂unitMeasure := by
    apply integral_mono_ae (bw_integrable hs hu)
      (((aw_integrable hs hu).const_mul _).add ((weight_integrable hs).const_mul _))
    filter_upwards [unit_ae] with y hy
    change bw s u y ≤ (1-2*r)*aw s u y + r^2*weight s y
    unfold bw aw
    linarith [mul_le_mul_of_nonneg_left (H_tangent (mul_pos hu hy.1) r) (weight_pos hs hy).le]
  rw [integral_add ((aw_integrable hs hu).const_mul _) ((weight_integrable hs).const_mul _),
    integral_const_mul,integral_const_mul,weight_mass hs,← aval] at h
  refine h.trans_eq ?_
  have hr := rho_pos hs
  unfold r
  field_simp
  ring

theorem bval_sq (hs : 0 < s) (hu : 0 < u) :
    bval s u ^ 2 ≤ 2/7 * aval s u * cval s u := by
  let r := bval s u/aval s u
  have hr : 0 < r := div_pos (abc_pos hs hu).2.1 (abc_pos hs hu).1
  have h : (∫ y, 2*r*bw s u y ∂unitMeasure) ≤
      ∫ y, r^2*aw s u y + lam^2*cw s u y ∂unitMeasure := by
    apply integral_mono_ae ((bw_integrable hs hu).const_mul _)
      (((aw_integrable hs hu).const_mul _).add ((cw_integrable hs hu).const_mul _))
    filter_upwards [unit_ae] with y hy
    change 2*r*bw s u y ≤ r^2*aw s u y + lam^2*cw s u y
    have hv := mul_pos hu hy.1
    obtain ⟨_,_,he,_,_,hl⟩ := derivative_bounds hv
    have hb : bw s u y ≤ lam*Real.sqrt (u*y)*aw s u y := by
      unfold bw aw
      rw [← he,mul_left_comm (lam * _)]
      exact mul_le_mul_of_nonneg_left hl (weight_pos hs hy).le
    have h0 := mul_nonneg (sq_nonneg (r-lam*Real.sqrt (u*y))) (aw_pos hs hu hy).le
    rw [sub_sq,mul_pow,Real.sq_sqrt hv.le] at h0
    rw [cw]
    linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*r by positivity)]
  rw [integral_const_mul,integral_add ((aw_integrable hs hu).const_mul _)
    ((cw_integrable hs hu).const_mul _),integral_const_mul,integral_const_mul,
    ← aval,← bval,← cval,lam_sq] at h
  have ha := (abc_pos hs hu).1
  unfold r at h
  field_simp at h
  linarith

theorem H_anti : StrictAntiOn H (Ioi (0:ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) (fun _ hx =>
    (H_deriv hx).continuousAt.continuousWithinAt) ?_
  rw [isOpen_Ioi.interior_eq]
  intro x hx
  have h := (derivative_bounds hx).2.2.2.1
  rw [neg_mul] at h
  exact neg_of_mul_neg_right (neg_pos.mp h) (show 0 ≤ x from (mem_Ioi.mp hx).le)

theorem cval_upper (hs : 0 < s) (hu : 0 < u) :
    cval s u ≤ u*aval s u/(s+2) := by
  let t := 1/(s+2)
  let m := H (u*t)
  have ht : 0 < t := by unfold t; positivity
  have hi : Integrable (fun y => weight s y*y) unitMeasure := by
    simpa only [pow_one] using weight_y_int hs 1
  have h : (∫ y, cw s u y + u*t*m * weight s y ∂unitMeasure) ≤
      ∫ y, u*t*aw s u y + u*m*(weight s y*y) ∂unitMeasure := by
    apply integral_mono_ae ((cw_integrable hs hu).add ((weight_integrable hs).const_mul _))
      (((aw_integrable hs hu).const_mul _).add (hi.const_mul _))
    filter_upwards [unit_ae] with y hy
    have h1 : (y-t)*(m-H (u*y)) ≥ 0 := by
      rcases le_total t y with h | h
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr
          (H_anti.antitoneOn (mul_pos hu ht) (mul_pos hu hy.1) (by gcongr)))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr
          (H_anti.antitoneOn (mul_pos hu hy.1) (mul_pos hu ht) (by gcongr)))
    change cw s u y + u*t*m*weight s y ≤ u*t*aw s u y + u*m*(weight s y*y)
    unfold cw aw
    linarith [mul_nonneg (mul_pos hu (weight_pos hs hy)).le h1]
  rw [integral_add (cw_integrable hs hu) ((weight_integrable hs).const_mul _),
    integral_add ((aw_integrable hs hu).const_mul _) (hi.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul,weight_y hs,weight_mass hs,← aval,← cval] at h
  unfold t at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith

theorem cval_lower (hs : 0 < s) (hu : 0 < u) :
    rho s*u/((s+2)*(2+2*u/(s+3))) ≤ cval s u := by
  let r := 1/(2+2*u/(s+3))
  have hi : Integrable (fun y => weight s y*y) unitMeasure := by
    simpa only [pow_one] using weight_y_int hs 1
  have h : (∫ y, (2*r-2*r^2)*u*(weight s y*y) - r^2*u^2*(weight s y*y^2)
      ∂unitMeasure) ≤ cval s u := by
    apply integral_mono_ae ((hi.const_mul _).sub ((weight_y_int hs 2).const_mul _))
      (cw_integrable hs hu)
    filter_upwards [unit_ae] with y hy
    have hv := mul_pos hu hy.1
    have he : 2*r - r^2*(2+u*y) ≤ H (u*y) := by
      apply le_trans _ (H_above hv).le
      rw [← one_div,le_div_iff₀ (by positivity)]
      linarith [sq_nonneg (1-r*(2+u*y))]
    change (2*r-2*r^2)*u*(weight s y*y) - r^2*u^2*(weight s y*y^2) ≤ cw s u y
    unfold cw aw
    linarith [mul_le_mul_of_nonneg_left he (mul_pos hv (weight_pos hs hy)).le]
  rw [integral_sub (hi.const_mul _) ((weight_y_int hs 2).const_mul _),integral_const_mul,
    integral_const_mul,weight_y hs,weight_y2 hs] at h
  refine le_trans (le_of_eq ?_) h
  unfold r
  field_simp
  ring

end PateAllOrders.Radial

end
