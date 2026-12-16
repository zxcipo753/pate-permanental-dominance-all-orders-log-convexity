module

public import PateAllOrders.SmoothRamp
public import PateAllOrders.RadialMargin

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set Real
variable {s u v y : ℝ}
variable {d : ℝ}

def capR (d s u : ℝ) := tau s + ramp d (u-tau s)
def cap (d s u : ℝ) := (rho s/12) / capR d s u
def capD (d s u : ℝ) :=
  -(rho s/12) * u * rampD d (u-tau s) / capR d s u ^ 2

theorem capR_one (hs : 0 < s) (hd : 0 < d) (u : ℝ) : 1 ≤ capR d s u := by
  have ht : 1 ≤ tau s := by
    unfold tau
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact ht.trans (le_add_of_nonneg_right (ramp_bounds hd _).1)

theorem cap_smooth (hs : 0 < s) (hd : 0 < d) (u : ℝ) : ContDiffAt ℝ 1 (cap d s) u := by
  have hr : ContDiff ℝ 1 (ramp d) := ramp_smooth d (n := 1)
  exact contDiffAt_const.div (contDiffAt_const.add
    (hr.contDiffAt.comp u (contDiffAt_id.sub contDiffAt_const)))
    (lt_of_lt_of_le zero_lt_one (capR_one hs hd u)).ne'

theorem cap_deriv (hs : 0 < s) (hd : 0 < d) (hu : 0 < u) :
    HasDerivAt (cap d s) (capD d s u/u) u := by
  have hr := lt_of_lt_of_le zero_lt_one (capR_one hs hd u)
  have he : HasDerivAt (capR d s) (rampD d (u-tau s)) u := by
    simpa only [capR,Function.comp_def,mul_one] using!
      ((ramp_deriv hd _).comp u ((hasDerivAt_id' u).sub_const (tau s))).const_add (tau s)
  convert (hasDerivAt_const u (rho s/12)).div he hr.ne' using 1
  · rfl
  unfold capD
  field_simp
  ring

theorem ramp_lower (hd : 0 < d) (x : ℝ) : x-d ≤ ramp d x := by
  rcases le_or_gt x 0 with hx|hx
  · rw [(ramp_zero hd hx).1]
    linarith
  rw [ramp,ramp_eq hd hx]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (add_one_le_exp _) hx.le)
  field_simp
  ring

theorem cap_bounds (hs : 0 < s) (hd : 0 < d) (hd' : d ≤ 1) (hu : 0 < u) :
    |cap d s u| ≤ 1 ∧ |capD d s u| ≤ 1 := by
  have hr := capR_one hs hd u
  have h := lt_of_lt_of_le zero_lt_one hr
  have hb : u ≤ capR d s u + 1 := by
    unfold capR
    linarith [ramp_lower hd (u-tau s)]
  have hp := rho_pos hs
  have hl := rho_lt hs
  obtain ⟨h0,h1⟩ := (ramp_bounds hd (u-tau s)).2.2
  constructor
  · rw [cap,abs_of_pos (by positivity),div_le_one h]
    linarith
  rw [capD,neg_mul,neg_mul,neg_div,abs_neg,abs_of_nonneg (by positivity),
    div_le_one (by positivity)]
  refine (mul_le_of_le_one_right (by positivity) h1).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hl.le hu.le]

end PateAllOrders.Radial

end
