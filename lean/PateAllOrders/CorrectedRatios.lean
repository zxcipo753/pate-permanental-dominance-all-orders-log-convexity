module

public import PateAllOrders.Tangential
public import PateAllOrders.SmallRank

@[expose] public section

noncomputable section

namespace PateAllOrders

open Finset
open scoped Classical ComplexOrder

theorem bFactor_eq {m : ℕ} (hm : 0 < m) (d t : ℕ) :
    bFactor m d t * ((t:ℝ)+1)^m =
      ((t:ℝ)+1) * ((d+t*m).ascFactorial (m-1) : ℝ) := by
  rw [bFactor, prod_div_distrib, prod_const, card_range,
    Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
  have e : (∏ i ∈ range (m-1), ((m:ℝ)*t + d+i)) =
      ∏ i ∈ range (m-1), ((d+t*m+i:ℕ):ℝ) := by
    apply prod_congr rfl
    intro i _
    push_cast
    ring
  have he : ((t:ℝ)+1)^m = ((t:ℝ)+1)^(m-1)*((t:ℝ)+1) := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [e, he, ← mul_assoc, div_mul_cancel₀ _ (by positivity), mul_comm]

theorem bFactor_mono {m d : ℕ} (hd : 0 < d) (hr : 2*d ≤ m+2) :
    Monotone (bFactor m d) := by
  intro p q hpq
  let x (t i : ℕ) := ((m:ℝ)*t + d+i)/((t:ℝ)+1)
  have he (t : ℕ) : bFactor m d t ^ 2 =
      ∏ i ∈ range (m-1), x t i * x t (m-1-1-i) := by
    rw [prod_mul_distrib, prod_range_reflect, pow_two]
    rfl
  have ex (t i : ℕ) :
      x t i = (m:ℝ)+((d:ℝ)+i-m)*(1/((t:ℝ)+1)) := by
    unfold x
    field_simp
    ring
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (bFactor_pos m hd q).le
  rw [he, he]
  apply prod_le_prod₀ (fun _ _ => by unfold x; positivity)
  intro i hi
  have hl : d+i+(d+(m-1-1-i)) ≤ 2*m := by
    have := mem_range.mp hi
    omega
  simp only [ex]
  exact reflected_pair (Nat.cast_nonneg m) (by positivity) (by positivity)
    (by exact_mod_cast hl) (by positivity)
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hpq 1))
    ((div_le_one₀ (by positivity)).mpr (by simp))
    ((div_le_one₀ (by positivity)).mpr (by simp))

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

theorem q_div (A : Matrix I I ℂ) (t : ℕ) :
    Q A (t+1) / Q A t = F A (t+1) / (F A t * ((t:ℝ)+1)^Fintype.card I) := by
  rw [Q, Q, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow,
    div_mul_eq_div_div, div_div_div_cancel_right₀ (by positivity), ← div_mul_eq_div_div,
    mul_comm (F A t)]

variable [Nonempty I]

/-- Corrected log-convexity S2 on matrices, with the actual rank. -/
theorem corrected_ratio (ha : A.PosSemidef) (hd : PositiveDiag A) (t : ℕ) :
    Q A (t+1)/Q A t * (bFactor (Fintype.card I) A.rank (t+1) /
      bFactor (Fintype.card I) A.rank t) ≤ Q A (t+2)/Q A (t+1) := by
  let m := Fintype.card I
  have hm : 0 < m := Fintype.card_pos
  have hr := rank_positive ha hd
  obtain ⟨v,hv⟩ := minimal_gram ha
  let ne : Nonempty (Fin A.rank) := ⟨⟨0,hr⟩⟩
  have h := Wirtinger.tangential v hv hd (s := m-1) (Nat.sub_add_cancel hm).symm t
  rw [Fintype.card_fin, ← bFactor_eq hm A.rank t,
    show (t:ℝ)+2 = ((t+1:ℕ):ℝ)+1 by push_cast; ring, ← bFactor_eq hm A.rank (t+1)] at h
  have hf (j : ℕ) : 0 < F A j := P_pos (copies_psd ha j) (fun x => hd x.2)
  have h0 := hf t
  have h1 := hf (t+1)
  have hb := bFactor_pos m hr t
  rw [q_div A t, q_div A (t+1), div_mul_div_comm, div_le_div_iff₀
    (mul_pos (mul_pos h0 (by positivity)) hb) (mul_pos h1 (by positivity))]
  unfold m at h
  linarith

theorem sharp_lc (ha : A.PosSemidef) (hd : PositiveDiag A)
    (hr : 2*A.rank ≤ Fintype.card I+2) (t : ℕ) :
    Q A (t+1)^2 ≤ Q A t * Q A (t+2) := by
  have hh := rank_positive ha hd
  have hb := bFactor_mono hh hr (Nat.le_succ t)
  have he : 1 ≤ bFactor (Fintype.card I) A.rank (t+1) / bFactor (Fintype.card I) A.rank t :=
    (le_div_iff₀ (bFactor_pos _ hh t)).mpr (by rw [one_mul]; exact hb)
  have h := (le_mul_of_one_le_right
    (div_pos (Q_pos ha hd (t+1)) (Q_pos ha hd t)).le he).trans (corrected_ratio ha hd t)
  rw [div_le_div_iff₀ (Q_pos ha hd t) (Q_pos ha hd (t+1)), ← pow_two, mul_comm (Q A (t+2))] at h
  exact h

theorem sharp_ratios (ha : A.PosSemidef) (hr : 2*A.rank ≤ Fintype.card I+2) (t : ℕ) :
    P A * Q A t ≤ Q A (t+1) := by
  rcases positive_or_zero ha with hd | ⟨i,hi⟩
  · have hs := (log_convex_consequences ha hd (sharp_lc ha hd hr)).1
    simpa only [Q_one, Nat.add_comm 1] using hs 1 t
  have he : P A = 0 := congrArg Complex.re (zero_diagonal ha hi).2.2
  rw [he, zero_mul]
  exact Q_nonneg ha _

theorem matrix_stopping (ha : A.PosSemidef) (hd : PositiveDiag A) (K : ℕ) (hk : 2 ≤ K)
    (prev : ∀ j, 1 ≤ j → j ≤ K → P A^j ≤ Q A j)
    (test : P A * max 1 (bFactor (Fintype.card I) A.rank (K-1) /
      (Fintype.card I : ℝ)^(Fintype.card I-1)) ≤ Q A K / Q A (K-1)) (k : ℕ) :
    P A^k ≤ Q A k := by
  have hr := rank_positive ha hd
  have hm : 0 < Fintype.card I := Fintype.card_pos
  refine stopping_test (Q_pos ha hd) (bFactor_pos _ hr) (permanent_re_nonneg ha)
    (pow_pos (Nat.cast_pos.mpr hm) (Fintype.card I-1)) (K-1) ?_ ?_ (fun _ h => bFactor_floor hm hr h)
    (corrected_ratio ha hd) k
  · intro j hj
    by_cases hz : j = 0
    · rw [hz, pow_zero, Q_zero]
    exact prev _ (by omega) (by omega)
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ K)]

theorem rank_four_from_six (ha : A.PosSemidef) (hr : A.rank ≤ 4)
    (hm : 6 ≤ Fintype.card I) :
    (∀ t, P A * Q A t ≤ Q A (t+1)) ∧ (∀ t, P A ^ t ≤ Q A t) := by
  have h := sharp_ratios ha (by omega)
  exact ⟨h,power_of_ratio ha (fun t _ => h t)⟩

end PateAllOrders

end
