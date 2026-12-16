module

public import PateAllOrders.SmoothRamp

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Real
variable {d x : ℝ}

-- A smooth contraction of the logarithm of the desired multiplier.
def soft (d x : ℝ) := ramp d x/(1+d*ramp d x)
def softD (d x : ℝ) := rampD d x/(1+d*ramp d x)^2

theorem soft_den (hd : 0 < d) (x : ℝ) : 1 ≤ 1+d*ramp d x :=
  le_add_of_nonneg_right (mul_nonneg hd.le (ramp_bounds hd _).1)

theorem soft_smooth (hd : 0 < d) : ContDiff ℝ 2 (soft d) := by
  have hr : ContDiff ℝ 2 (ramp d) := ramp_smooth d (n := 2)
  exact hr.div (contDiff_const.add (contDiff_const.mul hr))
    fun x => (zero_lt_one.trans_le (soft_den hd x)).ne'

theorem soft_deriv (hd : 0 < d) (x : ℝ) : HasDerivAt (soft d) (softD d x) x := by
  have hr := ramp_deriv hd x
  convert hr.div ((hr.const_mul d).const_add 1)
    (zero_lt_one.trans_le (soft_den hd x)).ne' using 1
  · rfl
  unfold softD
  ring

-- The derivative bound controls the added gradient term uniformly
-- while the height bound keeps each fixed multiplier bounded.
theorem soft_bounds (hd : 0 < d) (x : ℝ) : 0 ≤ soft d x ∧ soft d x ≤ 1/d ∧
    soft d x ≤ max x 0 ∧ 0 ≤ softD d x ∧ softD d x ≤ 1 := by
  have h := soft_den hd x
  have hp := zero_lt_one.trans_le h
  obtain ⟨hl,hu,h1,h2⟩ := ramp_bounds hd x
  unfold soft softD
  exact ⟨by positivity,(div_le_div_iff₀ hp hd).mpr (by linarith),
    (div_le_self hl h).trans hu,by positivity,
    (div_le_self h1 (one_le_pow₀ h)).trans h2⟩

theorem soft_zero (hd : 0 < d) (hx : x ≤ 0) : softD d x = 0 := by
  rw [softD,(ramp_zero hd hx).2,zero_div]

theorem soft_limit (x : ℝ) :
    Tendsto (fun d => soft d x) (𝓝[>] 0) (𝓝 (max x 0)) := by
  have h := (ramp_limit x).1
  have ht : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc : Tendsto (fun d => 1+d*ramp d x) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_mul,add_zero] using! (ht.mul h).const_add 1
  simpa only [div_one] using! h.div hc one_ne_zero

end PateAllOrders.Radial

end
