module

public import PateAllOrders.LogMultiplier

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set Real
variable {s u v y : ℝ}
variable {d : ℝ}

theorem zeta_bound (hs : 0 < s) (hu : 0 < u) : 0 ≤ zeta s u ∧ zeta s u ≤ 2/21 := by
  unfold zeta
  split
  next h =>
    have h0 := abc_pos hs hu
    exact ⟨by unfold loss; positivity,
      loss_bound hs hu h0.1 h0.2.2.2.le h.le (bval_sq hs hu) (cval_upper hs hu)⟩
  constructor <;> norm_num

theorem zeta_lt (hs : 0 < s) (hu : 0 < u) : zeta s u < 1 :=
  (zeta_bound hs hu).2.trans_lt (by norm_num)

theorem rate_loss (hs : 0 < s) (hu : 0 < u) :
    u*(rateD s u)^2/4 = loss u (aval s u) (bval s u) := by
  have ha := (abc_pos hs hu).1
  have hl := sub_pos.mpr (ab_order hs hu).2.2
  unfold loss rateD
  field_simp

theorem mult_loss (hs : 0 < s) (hd : 0 < d) (hu : 0 < u) :
    u*(multD d s u)^2 / (4*(s+mult d s u)^2) ≤ zeta s u := by
  have ht := add_pos_of_pos_of_nonneg hs (mult_bounds hs hd hu).1
  unfold multD zeta
  split
  next h =>
    obtain ⟨hl,hr⟩ := (soft_bounds hd (rate s u)).2.2.2
    rw [← rate_loss hs hu,mul_pow,mul_pow]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ hl hr (n := 2)) (sq_nonneg (rateD s u))]
  next h =>
    have h1 : ratio s u ≤ 1 := (div_le_one (abc_pos hs hu).1).mpr (by linarith)
    rw [rate,soft_zero hd (log_nonpos (ratio_pos hs hu).le h1)]
    simp

theorem mult_gradient (hs : 0 < s) (hd : 0 < d) (hu : 0 < u) :
    √u*|multD d s u| ≤ multTop d s := by
  have ht := add_pos_of_pos_of_nonneg hs (mult_bounds hs hd hu).1
  refine le_trans ?_ (mult_bounds hs hd hu).2.2
  have h := (mult_loss hs hd hu).trans (zeta_bound hs hu).2
  rw [div_le_iff₀ (by positivity)] at h
  apply le_of_sq_le_sq _ ht.le
  rw [mul_pow,sq_sqrt hu.le,sq_abs]
  linarith [sq_nonneg (s+mult d s u)]

theorem mult_source (hs : 0 < s) (hd : 0 < d) (hu : 0 < u) :
    1+mult d s u * ell s u ≤ 2 := by
  have ha := (abc_pos hs hu).1
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mult_bounds hs hd hu).2.1
    (ell_bound hs hu).1.le)).trans ?_
  rw [optim,mul_right_comm,← ell_eq]
  rcases le_total (1/aval s u-2) 0 with h|h
  · rw [max_eq_right h]; norm_num
  rw [max_eq_left h,mul_sub,mul_one_div_cancel ha.ne']
  linarith

end PateAllOrders.Radial

end
