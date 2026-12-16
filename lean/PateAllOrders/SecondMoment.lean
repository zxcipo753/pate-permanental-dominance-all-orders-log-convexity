module

public import PateAllOrders.Purity
public import PateAllOrders.CorrectedRatios

@[expose] public section

noncomputable section

namespace PateAllOrders

open Finset Cuts
open scoped Classical ComplexOrder

def L (m d : ℕ) : ℝ := ∑ j ∈ range (m+1), (m.choose j : ℝ)^2 / (cap m d j : ℝ)

theorem cap_pos {m d j : ℕ} (hd : 0 < d) (hj : j ≤ m) : 0 < cap m d j :=
  lt_min (Nat.choose_pos hj) (lt_min (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))

theorem L_floor (m : ℕ) {d : ℕ} (hd : 0 < d) : (2:ℝ)^m ≤ L m d := by
  have he : (2:ℝ)^m = ∑ j ∈ range (m+1), (m.choose j : ℝ) := by
    exact_mod_cast (Nat.sum_range_choose m).symm
  rw [he]
  apply sum_le_sum
  intro j hj
  have h : (cap m d j : ℝ) ≤ (m.choose j : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
  rw [le_div_iff₀ (Nat.cast_pos.mpr (cap_pos hd (mem_range_succ_iff.mp hj))), pow_two]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {A : Matrix I I ℂ}

theorem second_moment (ha : A.PosSemidef) (hd : PositiveDiag A) :
    L (Fintype.card I) A.rank * P A^2 ≤ F A 2 := by
  have hr := rank_positive ha hd
  rw [L, sum_mul, two_copy_trace]
  apply sum_le_sum
  intro k hk
  have h := mem_range_succ_iff.mp hk
  rw [div_mul_eq_mul_div, div_le_iff₀' (Nat.cast_pos.mpr (cap_pos hr h)), ← mul_pow]
  exact purity ha h

omit [Nonempty I] in
theorem q_second (A : Matrix I I ℂ) : Q A 2 = F A 2 / 2^Fintype.card I := by
  norm_num [Q, Nat.factorial]

theorem second_floor (ha : A.PosSemidef) (hd : PositiveDiag A) : P A^2 ≤ Q A 2 := by
  rw [q_second, le_div_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_right (L_floor _ (rank_positive ha hd)) (sq_nonneg _)).trans
    (second_moment ha hd)

def threshold (m d : ℕ) : ℝ := 2 * ∏ i ∈ range (m-1), ((m:ℝ)+d+i)/m

theorem threshold_eq {m : ℕ} (hm : 0 < m) (d : ℕ) :
    threshold m d = 2^m * (bFactor m d 1 / (m:ℝ)^(m-1)) := by
  simp only [threshold, bFactor, prod_div_distrib, prod_const, card_range, Nat.cast_one,
    mul_one, one_add_one_eq_two]
  have he : (2:ℝ)^m = 2*2^(m-1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
  rw [he]
  field_simp

theorem second_test (ha : A.PosSemidef) (hd : PositiveDiag A)
    (h : threshold (Fintype.card I) A.rank ≤ F A 2 / P A^2) (k : ℕ) : P A^k ≤ Q A k := by
  have hp := P_pos ha hd
  have hm : 0 < Fintype.card I := Fintype.card_pos
  have h2 := second_floor ha hd
  refine matrix_stopping ha hd 2 le_rfl ?_ ?_ k
  · intro j hj hj'
    interval_cases j
    · rw [pow_one, Q_one]
    · exact h2
  · rw [show 2-1 = (1:ℕ) by decide, Q_one, le_div_iff₀ hp, mul_right_comm,
      ← pow_two, mul_max_of_nonneg _ _ (sq_nonneg _)]
    apply max_le
    · rwa [mul_one]
    rw [threshold_eq hm, le_div_iff₀ (pow_pos hp _)] at h
    rw [q_second, le_div_iff₀ (by positivity)]
    linarith

theorem L_test (ha : A.PosSemidef) (hd : PositiveDiag A)
    (h : threshold (Fintype.card I) A.rank ≤ L (Fintype.card I) A.rank) (k : ℕ) :
    P A^k ≤ Q A k :=
  second_test ha hd (h.trans ((le_div_iff₀ (pow_pos (P_pos ha hd) _)).mpr
    (second_moment ha hd))) k

theorem corrected_mono (ha : A.PosSemidef) (hd : PositiveDiag A) :
    Monotone (fun j => Q A (j+1) / Q A j / bFactor (Fintype.card I) A.rank j) := by
  apply monotone_nat_of_le_succ
  intro t
  have hb := bFactor_pos (Fintype.card I) (rank_positive ha hd)
  have h := corrected_ratio ha hd t
  rw [← mul_div_assoc, div_le_iff₀ (hb _)] at h
  exact (div_le_div_iff₀ (hb _) (hb _)).mpr h

theorem second_ratio (ha : A.PosSemidef) (hd : PositiveDiag A) {j : ℕ} (hj : 1 ≤ j) :
    P A * (L (Fintype.card I) A.rank / 2^Fintype.card I) *
      (bFactor (Fintype.card I) A.rank j / bFactor (Fintype.card I) A.rank 1) ≤
      Q A (j+1) / Q A j := by
  have hp := P_pos ha hd
  have hb := bFactor_pos (Fintype.card I) (rank_positive ha hd)
  have h1 : P A * (L (Fintype.card I) A.rank / 2^Fintype.card I) ≤ Q A 2 / Q A 1 := by
    rw [Q_one, q_second, le_div_iff₀ hp, ← mul_div_assoc, div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right (by positivity)]
    linarith [second_moment ha hd]
  have h := (div_le_div_iff₀ (hb 1) (hb j)).mp (corrected_mono ha hd hj)
  rw [← mul_div_assoc, div_le_iff₀ (hb _)]
  exact (mul_le_mul_of_nonneg_right h1 (hb j).le).trans h

end PateAllOrders

end
