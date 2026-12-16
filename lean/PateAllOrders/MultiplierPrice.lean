module

public import PateAllOrders.MultiplierBounds
public import PateAllOrders.CostCore

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set Real
variable {s u v y : ℝ}
variable {q d : ℝ}

def price (s u q : ℝ) := (1+q*ell s u)^2 / (4*(s+q)*(1-zeta s u))

theorem price_le (hs : 0 < s) (hu : 0 < u) :
    price s u (optim s u) ≤ cost s u/s := by
  have ha := abc_pos hs hu
  have h := pointwise_cost hs hu ha.1 ha.2.2.2.le ha.2.1.le
    (bval_tangent hs hu) (bval_sq hs hu) (cval_upper hs hu)
  dsimp only at h
  rw [show aval s u/s = ell s u by rw [ell_eq,mul_div_cancel_left₀ _ hs.ne']] at h
  rw [le_div_iff₀ hs,price,mul_comm,← mul_div_assoc]
  exact h

theorem price_limit (hs : 0 < s) (hu : 0 < u) :
    Tendsto (fun d => price s u (mult d s u)) (𝓝[>] 0) (𝓝 (price s u (optim s u))) := by
  have hq : 0 ≤ optim s u := mul_nonneg hs.le (le_max_right _ _)
  have hz := sub_pos.mpr (zeta_lt hs hu)
  have hc : ContinuousAt (price s u) (optim s u) := by
    unfold price
    fun_prop (disch := positivity)
  exact hc.tendsto.comp (mult_limit hs hu)

theorem price_bound (hs : 0 < s) (hd : 0 < d) (hu : 0 < u) :
    ‖price s u (mult d s u)‖ ≤ 2/s := by
  have hq := (mult_bounds hs hd hu).1
  have hl := (ell_bound hs hu).1
  have hz : 1/2 ≤ 1-zeta s u := by linarith [(zeta_bound hs hu).2]
  have hz' := sub_pos.mpr (zeta_lt hs hu)
  rw [price,Real.norm_of_nonneg (by positivity),
    div_le_div_iff₀ (by positivity) hs]
  have h1 := pow_le_pow_left₀ (by positivity) (mult_source hs hd hu) 2
  linarith [mul_le_mul_of_nonneg_right h1 hs.le, mul_le_mul (le_add_of_nonneg_right hq)
    hz (by norm_num) (by positivity : 0 ≤ s+mult d s u)]

theorem price_meas (s : ℝ) : Measurable (fun x => price s x (optim s x)) := by
  have ha := aval_meas s
  have hb := bval_meas s
  have he := ell_meas s
  have hz : Measurable (zeta s) :=
    Measurable.ite (measurableSet_lt ha measurable_const) (by unfold loss; fun_prop) measurable_const
  unfold price optim
  fun_prop

theorem price_meas_d (s d : ℝ) : Measurable (fun x => price s x (mult d s x)) := by
  have ha := aval_meas s
  have hb := bval_meas s
  have he := ell_meas s
  have hr := (ramp_smooth d (n := 1)).continuous.measurable
  have hz : Measurable (zeta s) :=
    Measurable.ite (measurableSet_lt ha measurable_const) (by unfold loss; fun_prop) measurable_const
  unfold price mult soft rate ratio
  fun_prop

end PateAllOrders.Radial

end
