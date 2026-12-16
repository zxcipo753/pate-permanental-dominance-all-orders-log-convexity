module

public import PateAllOrders.SecondMoment

@[expose] public section

noncomputable section

namespace PateAllOrders

open Finset Filter Cuts
open scoped Classical ComplexOrder Topology

theorem L_strict {m d : ℕ} (hd : 0 < d) (hm : d < m) : (2:ℝ)^m < L m d := by
  have he : (2:ℝ)^m = ∑ j ∈ range (m+1), (m.choose j : ℝ) := by
    exact_mod_cast (Nat.sum_range_choose m).symm
  rw [he, L]
  apply sum_lt_sum
  · intro j hj
    have h : (cap m d j : ℝ) ≤ (m.choose j : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
    rw [le_div_iff₀ (Nat.cast_pos.mpr (cap_pos hd (mem_range_succ_iff.mp hj))), pow_two]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  · refine ⟨1, mem_range.mpr (by omega), ?_⟩
    have h : cap m d 1 ≤ d := by
      have e : cap m d 1 ≤ (d+1-1).choose 1 := (min_le_right _ _).trans (min_le_left _ _)
      simpa only [Nat.add_sub_cancel, Nat.choose_one_right] using e
    rw [Nat.choose_one_right, lt_div_iff₀ (Nat.cast_pos.mpr (cap_pos hd (by omega : 1 ≤ m))),
      pow_two]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (h.trans_lt hm)) (Nat.cast_pos.mpr (by omega))

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

theorem gain_power (ha : A.PosSemidef) {c : ℝ} (hc : 1 ≤ c)
    (step : ∀ t, 1 ≤ t → c * P A * Q A t ≤ Q A (t+1)) (k : ℕ) :
    (c * P A)^k ≤ c * Q A k := by
  have hp : 0 ≤ P A := permanent_re_nonneg ha
  have hc0 := zero_le_one.trans hc
  induction k with
  | zero => rwa [pow_zero, Q_zero, mul_one]
  | succ k ih =>
    rcases k with _|j
    · rw [pow_one, Q_one]
    rw [pow_succ']
    refine (mul_le_mul_of_nonneg_left ih (mul_nonneg hc0 hp)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (step _ (by omega)) hc0

theorem gain_sphere [Nonempty I] {D : Type} [Fintype D] [Nonempty D]
    (v : I → D → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    {c : ℝ} (hc : 1 ≤ c) (step : ∀ t, 1 ≤ t → c * P A * Q A t ≤ Q A (t+1)) :
    c * P A ≤ Fock.R v := by
  have ha := of_gram v hv
  have hc' := zero_lt_one.trans_le hc
  have ht : Tendsto (fun k : ℕ => c ^ (k⁻¹ : ℝ)) atTop (𝓝 1) := by
    have h := (Real.continuous_const_rpow hc'.ne').continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa only [Function.comp_def, Real.rpow_zero] using h
  have he := ht.mul (Fock.moment_limit v hv)
  rw [one_mul] at he
  apply ge_of_tendsto he
  filter_upwards [eventually_ne_atTop (0:ℕ)] with k hk
  have hp : 0 ≤ P A := permanent_re_nonneg ha
  have h := Real.rpow_le_rpow (pow_nonneg (mul_nonneg hc'.le hp) k)
    (gain_power ha hc step k) (inv_nonneg.mpr (Nat.cast_nonneg k))
  rwa [Real.pow_rpow_inv_natCast (mul_nonneg hc'.le hp) hk,
    Real.mul_rpow hc'.le (Q_nonneg ha k)] at h

variable [Nonempty I]

theorem rank_gain (ha : A.PosSemidef) (hd : PositiveDiag A)
    (hr : 2*A.rank ≤ Fintype.card I+2) (t : ℕ) (ht : 1 ≤ t) :
    L (Fintype.card I) A.rank / 2^Fintype.card I * P A * Q A t ≤ Q A (t+1) := by
  let m := Fintype.card I
  have hh := rank_positive ha hd
  have hc : 0 < L m A.rank := (by positivity : 0 < (2:ℝ)^m).trans_le (L_floor m hh)
  have he : 1 ≤ bFactor m A.rank t / bFactor m A.rank 1 :=
    (le_div_iff₀ (bFactor_pos _ hh 1)).mpr (by rw [one_mul]; exact bFactor_mono hh hr ht)
  rw [← le_div_iff₀ (Q_pos ha hd t), mul_comm _ (P A)]
  exact (le_mul_of_one_le_right (mul_nonneg (permanent_re_nonneg ha)
    (div_nonneg hc.le (by positivity))) he).trans (second_ratio ha hd ht)

theorem singular_strict (ha : A.PosSemidef) (hd : PositiveDiag A)
    (hr : 2*A.rank ≤ Fintype.card I+2) (hs : A.rank < Fintype.card I) :
    (∀ t, 1 ≤ t → P A * Q A t < Q A (t+1) ∧ P A^(t+1) < Q A (t+1)) ∧
    (∀ {D : Type} [Fintype D] [Nonempty D] (v : I → D → ℂ),
      (∀ i j, A i j = ∑ x, star (v i x)*v j x) → P A < Fock.R v) := by
  have h1 : 1 < L (Fintype.card I) A.rank / 2^Fintype.card I :=
    (lt_div_iff₀ (by positivity)).mpr (by rw [one_mul]; exact L_strict (rank_positive ha hd) hs)
  have hp := P_pos ha hd
  have h2 := lt_mul_of_one_lt_left hp h1
  constructor
  · intro t ht
    have h := (mul_lt_mul_of_pos_right h2 (Q_pos ha hd t)).trans_le (rank_gain ha hd hr t ht)
    refine ⟨h,?_⟩
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left (power_of_ratio ha (fun j _ => sharp_ratios ha hr j) t)
      hp.le).trans_lt h
  · intro D _ _ v hv
    exact h2.trans_le (gain_sphere v hv h1.le (rank_gain ha hd hr))

theorem quintic_base (ha : A.PosSemidef) (hd : PositiveDiag A)
    (hm : Fintype.card I = 5) (hr : A.rank ≤ 4) :
    (1+5/64)*P A * Q A 1 ≤ Q A 2 := by
  have h := rank_positive ha hd
  have he : (1+5/64:ℝ)*2^5 ≤ L 5 A.rank := by
    generalize A.rank = d at hr h ⊢
    interval_cases d <;> norm_num [L, cap, sum_range_succ, Nat.choose]
  rw [Q_one, q_second, le_div_iff₀ (by positivity)]
  have hs := second_moment ha hd
  rw [hm] at hs ⊢
  linarith [mul_le_mul_of_nonneg_right he (sq_nonneg (P A))]

end PateAllOrders

end
