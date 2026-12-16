module

public import PateAllOrders.CostCore
public import PateAllOrders.SmoothCap

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set Real
variable {s u v y : ℝ}
variable {d : ℝ}

def etaD (s u : ℝ) :=
  -(rho s/12) * u * (if 0 < u-tau s then (1:ℝ) else 0) / max u (tau s) ^ 2
def fee (s u : ℝ) := (u-s)*cost s u - (baseD s u+etaD s u)
def smoothCost (d s u : ℝ) := baseCost s u + cap d s u
def smoothFee (d s u : ℝ) := (u-s)*smoothCost d s u - (baseD s u+capD d s u)

theorem cost_limits (hs : 0 < s) (u : ℝ) :
    Tendsto (fun d => smoothCost d s u) (𝓝[>] 0) (𝓝 (cost s u)) ∧
    Tendsto (fun d => smoothFee d s u) (𝓝[>] 0) (𝓝 (fee s u)) := by
  have hn : 0 < max u (tau s) := lt_max_of_lt_right (tau_pos hs.le)
  obtain ⟨h1,h2⟩ := ramp_limit (u-tau s)
  have hr : Tendsto (fun d => capR d s u) (𝓝[>] 0) (𝓝 (max u (tau s))) := by
    simpa only [capR,add_max,add_sub_cancel,add_zero,add_sub_cancel_left,
      add_sub_cancel_right] using! h1.const_add (tau s)
  have he : Tendsto (fun d => cap d s u) (𝓝[>] 0) (𝓝 (eta s u)) := by
    rw [eta,div_mul_eq_div_div]
    exact tendsto_const_nhds.div hr hn.ne'
  have hed : Tendsto (fun d => capD d s u) (𝓝[>] 0) (𝓝 (etaD s u)) :=
    (h2.const_mul _).div (hr.pow 2) (pow_ne_zero _ hn.ne')
  have hc := he.const_add (baseCost s u)
  exact ⟨hc,(hc.const_mul (u-s)).sub (hed.const_add _)⟩

theorem cap_correction (hs : 0 < s) (hu : 0 < u) :
    correction s u ≤ (s-u)*eta s u+etaD s u := by
  have ht := tau_pos hs.le
  unfold correction eta etaD
  rcases lt_trichotomy u (tau s) with h|h|h
  · simp only [h,ite_true,max_eq_right h.le,not_lt.mpr (sub_nonpos.mpr h.le),ite_false]
    exact le_of_eq (by ring)
  · subst u
    simp only [lt_self_iff_false,ite_false,sub_self,max_self,mul_zero,zero_div,add_zero]
    field_simp
    linarith [rho_pos hs]
  simp only [not_lt.mpr h.le,ite_false,sub_pos.mpr h,ite_true,max_eq_left h.le]
  exact le_of_eq (by field_simp; ring)

theorem smoothCost_deriv (hs : 0 < s) (hd : 0 < d) (hu : 0 < u) :
    HasDerivAt (smoothCost d s) (((u-s)*smoothCost d s u-smoothFee d s u)/u) u := by
  rw [smoothFee,sub_sub_cancel,add_div]
  exact (base_deriv hs hu).add (cap_deriv hs hd hu)

theorem smooth_bounds (hs : 0 < s) (hd : 0 < d) (hd' : d ≤ 1) (hu : 0 < u) :
    ‖smoothCost d s u‖ ≤ 3 ∧ ‖smoothFee d s u‖ ≤ 3*u+(3*s+6) := by
  obtain ⟨h1,h2⟩ := base_bounds hs hu
  obtain ⟨h3,h4⟩ := cap_bounds hs hd hd' hu
  have hc : |smoothCost d s u| ≤ 3 := (abs_add_le _ _).trans
    (by linarith : |baseCost s u| + |cap d s u| ≤ 3)
  refine ⟨hc,(abs_sub _ _).trans ?_⟩
  rw [abs_mul]
  have h := abs_sub u s
  rw [abs_of_pos hu,abs_of_pos hs] at h
  linarith [abs_add_le (baseD s u) (capD d s u),mul_le_mul h hc (abs_nonneg _) (by positivity)]

theorem fee_meas (s : ℝ) : Measurable (fee s) := by
  have hc := cost_meas s
  have ha := aval_meas s
  have hb := bval_meas s
  have ht : Measurable (fun u => if 0 < u-tau s then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_id.sub measurable_const))
      measurable_const measurable_const
  unfold fee baseD etaD
  fun_prop

end PateAllOrders.Radial

end
