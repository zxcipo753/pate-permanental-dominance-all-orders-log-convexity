module

public import PateAllOrders.MatrixSpectrum

@[expose] public section

noncomputable section

namespace PateAllOrders.Resolvent

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Real Set

def diffKernel (x a : ℝ) := kernel a x - 1/(1+a)
def logRatio (x a : ℝ) := log (1+a*x) - log (1+a)

variable {x : ℝ}

theorem ratio_deriv (hx : 0 < x) (a : ℝ) (ha : 0 ≤ a) :
    HasDerivAt (logRatio x) (diffKernel x a) a := by
  have hd := ((((hasDerivAt_id' a).mul_const x).const_add 1).log (by positivity)).sub
    (((hasDerivAt_id' a).const_add 1).log (by positivity))
  simpa only [one_mul,logRatio,diffKernel,kernel] using! hd

theorem ratio_lim (hx : 0 < x) : Tendsto (logRatio x) atTop (𝓝 (log x)) := by
  have ht : Tendsto (fun a : ℝ => 1+a) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  have hl := tendsto_const_nhds (x := x) |>.add ((tendsto_const_nhds (x := 1-x)).div_atTop ht)
  rw [add_zero] at hl
  refine (hl.log hx.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  rw [logRatio,← log_div (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

theorem diffKernel_integral (hx : 0 < x) :
    IntegrableOn (diffKernel x) (Ioi 0) ∧
    (∫ a in Ioi (0:ℝ), diffKernel x a) = log x ∧
    (∫ a in Ioi (0:ℝ), ‖diffKernel x a‖) = |log x| := by
  have hd (a) (ha : a ∈ Ici (0:ℝ)) := ratio_deriv hx a ha
  have ht := ratio_lim hx
  have hz : logRatio x 0 = 0 := by simp [logRatio]
  rcases le_total 1 x with h | h
  · have hn (a) (ha : a ∈ Ioi (0:ℝ)) : 0 ≤ diffKernel x a := by
      have ha' : 0 < a := ha
      rw [diffKernel,kernel,sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have he := integral_Ioi_of_hasDerivAt_of_nonneg' hd hn ht
    rw [hz,sub_zero] at he
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn ht,he,?_⟩
    rw [abs_of_nonneg (Real.log_nonneg h),← he]
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun a ha =>
      Real.norm_of_nonneg (hn a ha))
  have hn (a) (ha : a ∈ Ioi (0:ℝ)) : diffKernel x a ≤ 0 := by
    have ha' : 0 < a := ha
    rw [diffKernel,kernel,sub_nonpos,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have he := integral_Ioi_of_hasDerivAt_of_nonpos' hd hn ht
  rw [hz,sub_zero] at he
  refine ⟨integrableOn_Ioi_deriv_of_nonpos' hd hn ht,he,?_⟩
  rw [abs_of_nonpos (Real.log_nonpos hx.le h),← he,← integral_neg]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun a ha =>
    Real.norm_of_nonpos (hn a ha))

theorem inverse_integral (hx : 0 < x) :
    IntegrableOn (fun a => 1/(x+a) - 1/(1+a)) (Ioi (0:ℝ)) ∧
    (∫ a in Ioi (0:ℝ), 1/(x+a) - 1/(1+a)) = -log x ∧
    (∫ a in Ioi (0:ℝ), ‖1/(x+a) - 1/(1+a)‖) = |log x| := by
  have h := diffKernel_integral (inv_pos.mpr hx)
  have he : diffKernel x⁻¹ = fun a => 1/(x+a) - 1/(1+a) := by
    funext a
    unfold diffKernel kernel
    rw [show 1+a*x⁻¹ = (x+a)/x by field_simp,div_div_eq_mul_div,inv_mul_cancel₀ hx.ne']
  rw [he,log_inv,abs_neg] at h
  exact h

end PateAllOrders.Resolvent

end
