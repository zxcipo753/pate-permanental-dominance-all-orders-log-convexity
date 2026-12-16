module

public import PateAllOrders.RankOne

@[expose] public section

noncomputable section

namespace PateAllOrders.Contractions

open Finset Equiv
open scoped Classical ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

/-- Number of rows of copy zero whose images are in copy j. -/
def hits (j : Fin (k+1)) (σ : Perm (Fin (k+1) × I)) : ℕ :=
  ∑ i : I, if (σ (0,i)).1 = j then 1 else 0

omit [DecidableEq I] in
theorem hits_le (j : Fin (k+1)) (σ : Perm (Fin (k+1) × I)) :
    hits j σ ≤ Fintype.card I := by
  calc
    _ ≤ ∑ _i : I, 1 := sum_le_sum fun _ _ => by split <;> decide
    _ = _ := by simp

omit [DecidableEq I] in
theorem hits_total (σ : Perm (Fin (k+1) × I)) : ∑ j, hits j σ = Fintype.card I := by
  unfold hits
  rw [sum_comm]
  simp

def swapCopies (I : Type) (j : Fin (k+1)) : Perm (Fin (k+1) × I) :=
  Equiv.prodCongr (Equiv.swap 0 j) (Equiv.refl I)

omit [DecidableEq I] in
theorem hits_swap (j : Fin (k+1)) (σ : Perm (Fin (k+1) × I)) :
    hits 0 (swapCopies I j * σ) = hits j σ := by
  apply sum_congr rfl
  intro i _
  have he : ((swapCopies I j * σ) (0,i)).1 = 0 ↔ (σ (0,i)).1 = j := by
    change Equiv.swap 0 j (σ (0,i)).1 = 0 ↔ _
    rw [← Equiv.eq_symm_apply]
    simp
  simp only [he]

variable (A : Matrix I I ℂ)

def mass (k h : ℕ) : ℝ :=
  ∑ σ : Perm (Fin (k+1) × I), if hits 0 σ = h then (mono (copies A (k+1)) σ).re else 0

theorem group_hits (k : ℕ) (f : ℕ → ℝ) :
    ∑ h ∈ range (Fintype.card I + 1), f h * mass A k h =
    ∑ σ : Perm (Fin (k+1) × I), f (hits 0 σ) * (mono (copies A (k+1)) σ).re := by
  unfold mass
  simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun σ _ => sum_ite_eq_of_mem _ _ _ (mem_range.mpr
    (Nat.lt_succ_of_le (hits_le 0 σ)))

theorem unmarked_total (k : ℕ) :
    ∑ h ∈ range (Fintype.card I + 1), mass A k h = F A (k+1) := by
  simpa only [one_mul, F, P, perm_eq_sum, Complex.re_sum] using group_hits A k (fun _ => 1)

theorem column_invariance (j : Fin (k+1)) :
    (∑ σ : Perm (Fin (k+1) × I), (hits 0 σ : ℝ) * (mono (copies A (k+1)) σ).re) =
    ∑ σ : Perm (Fin (k+1) × I), (hits j σ : ℝ) * (mono (copies A (k+1)) σ).re := by
  rw [← Equiv.sum_comp (Equiv.mulLeft (swapCopies I j))
    (fun σ => (hits 0 σ : ℝ) * (mono (copies A (k+1)) σ).re)]
  apply sum_congr rfl
  intro σ _
  change (hits 0 (swapCopies I j * σ) : ℝ) * _ = _
  rw [hits_swap]
  rfl

/-- The marked-pair identity of (3) before division by the previous norm. -/
theorem marked_total (k : ℕ) :
    ((k : ℝ)+1) * (∑ h ∈ range (Fintype.card I + 1), (h : ℝ) * mass A k h) =
    (Fintype.card I : ℝ) * F A (k+1) := by
  rw [group_hits A k (fun h => (h : ℝ))]
  calc
    _ = ∑ j : Fin (k+1), ∑ σ : Perm (Fin (k+1) × I),
        (hits j σ : ℝ) * (mono (copies A (k+1)) σ).re := by
      simp_rw [← column_invariance A]
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_mul, ← Nat.cast_sum, hits_total, F, P, perm_eq_sum, Complex.re_sum, mul_sum]

def ratio (k : ℕ) : ℝ := Q A k / (P A * Q A (k-1))

def W (k h : ℕ) : ℝ := mass A k h / (P A * F A k)

theorem normalized_total (k : ℕ) :
    ∑ h ∈ range (Fintype.card I + 1), W A k h =
      ((k : ℝ)+1)^Fintype.card I * ratio A (k+1) := by
  simp only [W, ← sum_div, unmarked_total, ratio, Nat.add_sub_cancel, Q, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_pow]
  have hs : (k : ℝ)+1 ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ^ Fintype.card I ≠ 0 := by positivity
  have hs' : ((k : ℝ) + 1) ^ Fintype.card I ≠ 0 := pow_ne_zero _ hs
  rw [← div_div (F A (k + 1)) ((k + 1 : ℝ) ^ Fintype.card I), ← mul_div_assoc (P A),
    div_div_div_cancel_right₀ hf, ← mul_div_assoc, mul_div_cancel₀ _ hs']

theorem normalized_marked (k : ℕ) :
    ((k : ℝ)+1) * (∑ h ∈ range (Fintype.card I + 1), (h : ℝ) * W A k h) =
      (Fintype.card I : ℝ) * (((k : ℝ)+1)^Fintype.card I * ratio A (k+1)) := by
  rw [← normalized_total]
  simp only [W, ← mul_div_assoc, ← sum_div, unmarked_total, marked_total]

theorem eliminate_four (hm : Fintype.card I = 4) (k : ℕ) :
    2 * ((k : ℝ)-1) * (k+1 : ℝ)^3 * ratio A (k+1) =
      2*W A k 0 + W A k 1 - W A k 3 - 2*W A k 4 := by
  have h := normalized_total A k
  have g := normalized_marked A k
  rw [hm] at h g
  norm_num [sum_range_succ] at h g
  apply mul_left_cancel₀ (show (k : ℝ)+1 ≠ 0 by positivity)
  linear_combination g - 2*((k : ℝ)+1)*h

theorem eliminate_five (hm : Fintype.card I = 5) (k : ℕ) :
    (3*(k : ℝ)-2) * (k+1 : ℝ)^4 * ratio A (k+1) =
      3*W A k 0 + 2*W A k 1 + W A k 2 - W A k 4 - 2*W A k 5 := by
  have h := normalized_total A k
  have g := normalized_marked A k
  rw [hm] at h g
  norm_num [sum_range_succ] at h g
  apply mul_left_cancel₀ (show (k : ℝ)+1 ≠ 0 by positivity)
  linear_combination g - 3*((k : ℝ)+1)*h

end PateAllOrders.Contractions

end
