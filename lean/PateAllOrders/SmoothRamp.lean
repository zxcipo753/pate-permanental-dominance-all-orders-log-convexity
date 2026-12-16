module

public import Mathlib

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Real
variable {d x : ℝ}

def ramp (d x : ℝ) := x * expNegInvGlue (x/d)
def rampD (d x : ℝ) := (1+d/x)*expNegInvGlue (x/d)

theorem ramp_smooth (d : ℝ) {n : ℕ∞} : ContDiff ℝ n (ramp d) :=
  contDiff_id.mul (expNegInvGlue.contDiff.comp (contDiff_id.div_const d))

theorem ramp_deriv (_hd : 0 < d) (x : ℝ) : HasDerivAt (ramp d) (rampD d x) x := by
  have he : HasDerivAt expNegInvGlue ((x/d)⁻¹^2*expNegInvGlue (x/d)) (x/d) := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (x/d)
  convert (hasDerivAt_id' x).mul (he.comp x ((hasDerivAt_id' x).div_const d)) using 1
  · rfl
  unfold rampD
  simp only [Function.comp_apply]
  by_cases h : x = 0
  · simp [h]
  field_simp

theorem ramp_zero (hd : 0 < d) (hx : x ≤ 0) : ramp d x = 0 ∧ rampD d x = 0 := by
  simp [ramp,rampD,expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hd.le)]

theorem ramp_eq (hd : 0 < d) (hx : 0 < x) :
    expNegInvGlue (x/d) = exp (-(d/x)) := by
  simp only [expNegInvGlue,not_le.mpr (div_pos hx hd),ite_false]
  field_simp

theorem ramp_bounds (hd : 0 < d) (x : ℝ) :
    0 ≤ ramp d x ∧ ramp d x ≤ max x 0 ∧ 0 ≤ rampD d x ∧ rampD d x ≤ 1 := by
  rcases le_or_gt x 0 with hx|hx
  · simp [(ramp_zero hd hx).1,(ramp_zero hd hx).2]
  rw [ramp,rampD,ramp_eq hd hx,max_eq_left hx.le]
  refine ⟨by positivity,mul_le_of_le_one_right hx.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))),by positivity,?_⟩
  rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _),add_comm]
  exact add_one_le_exp _

theorem ramp_limit (x : ℝ) :
    Tendsto (fun d => ramp d x) (𝓝[>] 0) (𝓝 (max x 0)) ∧
    Tendsto (fun d => rampD d x) (𝓝[>] 0) (𝓝 (if 0 < x then (1:ℝ) else 0)) := by
  rcases le_or_gt x 0 with hx|hx
  · simp only [max_eq_right hx,not_lt.mpr hx,ite_false]
    constructor
    · exact tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with d hd using (ramp_zero hd hx).1.symm)
    exact tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with d hd using (ramp_zero hd hx).2.symm)
  have he : Tendsto (fun d => expNegInvGlue (x/d)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun d => exp (-(d/x))) 0 := by fun_prop
    have ht := (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto
    simp only [zero_div,neg_zero,exp_zero] at ht
    exact ht.congr' (by filter_upwards [self_mem_nhdsWithin] with d hd using (ramp_eq hd hx).symm)
  simp only [max_eq_left hx.le,hx,ite_true]
  have hc : ContinuousAt (fun d => 1+d/x) 0 := by fun_prop
  constructor
  · simpa only [mul_one,ramp] using! he.const_mul x
  simpa only [zero_div,add_zero,one_mul,rampD] using!
    (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto.mul he

end PateAllOrders.Radial

end
