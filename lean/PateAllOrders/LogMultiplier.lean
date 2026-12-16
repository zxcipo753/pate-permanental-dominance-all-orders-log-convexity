module

public import PateAllOrders.SoftLog
public import PateAllOrders.RadialData

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set Real
variable {s u v y : ℝ}
variable {d : ℝ}

def ratio (s u : ℝ) := (1-aval s u)/aval s u
def rate (s u : ℝ) := log (ratio s u)
def rateD (s u : ℝ) := bval s u/(u*aval s u*(1-aval s u))

def mult (d s u : ℝ) := s * (exp (soft d (rate s u))-1)
def multD (d s u : ℝ) := (s+mult d s u)*softD d (rate s u)*rateD s u
def multTop (d s : ℝ) := s * exp (1/d)
def optim (s u : ℝ) := s * max (1/aval s u-2) 0
def zeta (s u : ℝ) := if aval s u < 1/2 then loss u (aval s u) (bval s u) else 0

theorem ratio_pos (hs : 0 < s) (hu : 0 < u) : 0 < ratio s u :=
  div_pos (sub_pos.mpr (ab_order hs hu).2.2) (abc_pos hs hu).1

theorem rate_deriv (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (rate s) (rateD s u) u := by
  have h := aval_deriv hs hu
  have ha := (abc_pos hs hu).1
  have hl := sub_pos.mpr (ab_order hs hu).2.2
  convert (((h.const_sub 1).div h ha.ne').log (ratio_pos hs hu).ne') using 1
  · rfl
  simp only [rateD,Pi.div_apply]
  field_simp
  ring

theorem mult_smooth (hs : 0 < s) (hd : 0 < d) (hu : 0 < u) :
    ContDiffAt ℝ 2 (mult d s) u := by
  have ha := aval_smooth hs hu
  have hr : ContDiffAt ℝ 2 (rate s) u :=
    (((contDiffAt_const.sub ha).div ha (abc_pos hs hu).1.ne').log (ratio_pos hs hu).ne')
  exact contDiffAt_const.mul (((soft_smooth hd).contDiffAt.comp u hr).exp.sub contDiffAt_const)

theorem mult_deriv (hs : 0 < s) (hd : 0 < d) (hu : 0 < u) :
    HasDerivAt (mult d s) (multD d s u) u := by
  have h := (soft_deriv hd _).comp u (rate_deriv hs hu)
  convert (h.exp.sub_const 1).const_mul s using 1
  · rfl
  simp only [multD,mult,Function.comp_apply]
  ring

theorem exp_max (hs : 0 < s) (hu : 0 < u) :
    exp (max (rate s u) 0) - 1 = max (1/aval s u-2) 0 := by
  have ha := (abc_pos hs hu).1
  rw [exp_monotone.map_max,rate,exp_log (ratio_pos hs hu),exp_zero,
    ← max_sub_sub_right]
  simp only [sub_self,ratio]
  congr 1
  field_simp
  ring

theorem mult_limit (hs : 0 < s) (hu : 0 < u) :
    Tendsto (fun d => mult d s u) (𝓝[>] 0) (𝓝 (optim s u)) := by
  have ht := (((Real.continuous_exp.tendsto _).comp (soft_limit (rate s u))).sub_const 1).const_mul s
  simp only [Function.comp_def,exp_max hs hu] at ht
  exact ht

theorem mult_bounds (hs : 0 < s) (hd : 0 < d) (hu : 0 < u) :
    0 ≤ mult d s u ∧ mult d s u ≤ optim s u ∧ s+mult d s u ≤ multTop d s := by
  obtain ⟨h0,h1,h2,_⟩ := soft_bounds hd (rate s u)
  have hr := exp_le_exp.mpr h1
  unfold mult optim multTop
  rw [← exp_max hs hu]
  exact ⟨mul_nonneg hs.le (sub_nonneg.mpr (one_le_exp h0)),
    mul_le_mul_of_nonneg_left (sub_le_sub (exp_le_exp.mpr h2) le_rfl) hs.le,
    by linarith [mul_le_mul_of_nonneg_left hr hs.le]⟩

end PateAllOrders.Radial

end
