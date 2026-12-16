module

public import PateAllOrders.IntegratedBounds
public import PateAllOrders.RadialDerivative

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set Real
variable {s u v y : ℝ}

theorem kernel_pos (hv : 0 < v) : 0 < kernel v := by
  have h := (derivative_bounds hv).2.1
  rw [H] at h
  exact pos_of_mul_pos_right (by linarith : 0 < v * kernel v) hv.le

theorem kernel_root (hv : 0 < v) : √v * kernel v ≤ 1 := by
  have h := H_minorant hv
  have ha := lam_pos
  have hb : lam ≤ 1 := by nlinarith [lam_sq]
  have hx := Real.sqrt_pos.mpr hv
  have hd : 0 < 1+v+lam*√v := by positivity
  have h1 : 1-√v ≤ minorant v := by
    rw [minorant,← one_div,le_div_iff₀ hd]
    have he : 0 ≤ v + (1-lam)*(1-√v) := by
      rcases le_total (√v) 1 with ht|ht
      · exact add_nonneg hv.le (mul_nonneg (by linarith) (by linarith))
      · nlinarith [Real.sq_sqrt hv.le,show 0 ≤ lam*(√v-1) from
          mul_nonneg ha.le (sub_nonneg.mpr ht)]
    have he' := mul_nonneg hx.le he
    nlinarith only [he',Real.sq_sqrt hv.le,
      show lam * (√v)^2 = lam*v by rw [Real.sq_sqrt hv.le]]
  have h2 := h1.trans h.le
  rw [H] at h2
  apply le_of_mul_le_mul_left _ hx
  rw [← mul_assoc,Real.mul_self_sqrt hv.le,mul_one]
  linarith

theorem kernel_bound (hu : 0 < u) (hy : 0 < y) :
    kernel (u*y) ≤ (1 / √u) * y ^ (-(1/2:ℝ)) := by
  rw [Real.rpow_neg hy.le,← Real.sqrt_eq_rpow,one_div,← mul_inv,← Real.sqrt_mul hu.le]
  rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
  exact kernel_root (mul_pos hu hy)

theorem root_mass : (∫ y, y ^ (-(1/2:ℝ)) ∂unitMeasure) = 2 := by
  rw [unitMeasure,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,integral_rpow (Or.inl (by norm_num))]
  norm_num

theorem kernel_unit (hu : 0 < u) :
    Integrable (fun y => kernel (u*y)) unitMeasure ∧
    (∫ y, kernel (u*y) ∂unitMeasure) ≤ 2/√u := by
  have h : Integrable (fun y : ℝ => y ^ (-(1/2:ℝ))) unitMeasure :=
    Integrable.of_integral_ne_zero (by rw [root_mass]; norm_num)
  have hc : ContinuousOn (fun y => kernel (u*y)) (Ioo (0:ℝ) 1) := fun _ hy =>
    ((kernel_deriv (mul_pos hu hy.1)).continuousAt.comp
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hi := (h.const_mul (1/√u)).mono' (hc.aestronglyMeasurable measurableSet_Ioo) (by
    filter_upwards [unit_ae] with y hy
    rw [Real.norm_of_nonneg (kernel_pos (mul_pos hu hy.1)).le]
    exact kernel_bound hu hy.1)
  refine ⟨hi,(integral_mono_ae hi (h.const_mul (1/√u))
    (unit_ae.mono fun y hy => kernel_bound hu hy.1)).trans_eq ?_⟩
  rw [integral_const_mul,root_mass]
  ring

theorem log_weight_norm (hs : 0 < s) (hy : y ∈ Ioo (0:ℝ) 1) :
    ‖(1-y)^s * log (1-y)‖ ≤ 1/s := by
  have hx := sub_pos.mpr hy.2
  have hn : log (1-y) ≤ 0 := log_nonpos hx.le (sub_le_self _ hy.1.le)
  rw [Real.norm_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn),
    le_div_iff₀ hs]
  have h := log_le_sub_one_of_pos (inv_pos.mpr (rpow_pos_of_pos hx s))
  rw [log_inv,log_rpow hx] at h
  have he := mul_le_mul_of_nonneg_left h (rpow_pos_of_pos hx s).le
  rw [mul_sub,mul_inv_cancel₀ (rpow_pos_of_pos hx s).ne'] at he
  nlinarith [rpow_pos_of_pos hx s]

end PateAllOrders.Radial

end
