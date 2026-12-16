module

public import PateAllOrders.TopWeights
public import PateAllOrders.TwoSites

@[expose] public section

noncomputable section

namespace PateAllOrders.Bargmann

open Finset Equiv Contractions Cuts
open scoped Classical Kronecker ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

def markTwo (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = 0 ∧ j = 0 then t else 1

omit [DecidableEq I] in
theorem markTwo_mono (A : Matrix I I ℂ) (t : ℂ) (σ : Perm (Fin 2 × I)) :
    mono (markTwo t ⊗ₖ A) σ = mono (copies A 2) σ * t ^ hits 0 σ := by
  rw [mul_comm, mono, mono, Fintype.prod_prod_type, Fin.prod_univ_two,
    Fintype.prod_prod_type, Fin.prod_univ_two, hits, ← prod_pow_eq_pow_sum, ← mul_assoc]
  congr 1
  · rw [← prod_mul_distrib]
    refine prod_congr rfl fun y _ => ?_
    simp only [markTwo, copies, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, true_and]
    split_ifs <;> ring
  · refine prod_congr rfl fun y _ => ?_
    simp [markTwo, copies, Matrix.kroneckerMap_apply]

open Polynomial in
theorem hits_purity (A : Matrix I I ℂ) (h : ℕ) (hh : h ≤ Fintype.card I) :
    mass A 1 h = ((cutMatrix A h)^2).trace.re := by
  have he :
      (∑ σ : Perm (Fin 2 × I), C (mono (copies A 2) σ) * X ^ hits 0 σ) =
      ∑ j ∈ range (Fintype.card I+1), C ((cutMatrix A j)^2).trace * X^j := by
    apply Polynomial.funext
    intro t
    have e := two_site_expansion (markTwo t) A
    rw [perm_eq_sum] at e
    simp only [markTwo_mono] at e
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [e]
    refine sum_congr rfl fun j _ => ?_
    simp only [markTwo, and_self, show (1 : Fin 2) ≠ 0 by decide, false_and,
      and_false, ↓reduceIte, mul_one, one_pow]
    ring
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff h) he
  simp only [finsetSum_coeff,coeff_C_mul_X_pow] at hc
  rw [sum_ite_eq_of_mem _ _ _ (mem_range_succ_iff.mpr hh)] at hc
  rw [← hc,Complex.re_sum,mass]
  exact sum_congr rfl fun σ _ => by split_ifs <;> first | rfl | omega

theorem W_floor (ha : A.PosSemidef) (hd : PositiveDiag A) (h : ℕ) (hh : h ≤ Fintype.card I) :
    ((Fintype.card I).choose h : ℝ) ≤ W A 1 h := by
  have hp := P_pos ha hd
  have he := (Complex.nonneg_iff.mp (excess_nonneg ha hh)).1
  rw [excess,Complex.sub_re,← P_cast ha,← Complex.ofReal_pow,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,Complex.ofReal_re,sub_nonneg] at he
  rw [W,hits_purity _ _ hh,F_one,le_div_iff₀ (mul_pos hp hp),← pow_two]
  exact he

theorem W_symm (A : Matrix I I ℂ) (a b : ℕ) (hab : a+b = Fintype.card I) :
    W A 1 a = W A 1 b := by
  rw [W,W,mass,mass]
  congr 1
  refine (Equiv.sum_comp (Equiv.mulLeft (swapCopies I (1 : Fin 2))) _).symm.trans
    (sum_congr rfl fun σ _ => ?_)
  change (if hits 0 (swapCopies I (1 : Fin 2) * σ) = a then
    (mono (copies A 2) (swapCopies I (1 : Fin 2) * σ)).re else 0) = _
  have e := hits_total σ
  rw [Fin.sum_univ_two] at e
  have h : hits 0 (swapCopies I (1 : Fin 2) * σ) = a ↔ hits 0 σ = b := by
    rw [hits_swap]; omega
  by_cases h1 : hits 0 (swapCopies I (1 : Fin 2) * σ) = a
  · rw [ite_eq_left h1, ite_eq_left (h.mp h1)]; rfl
  · rw [ite_eq_right h1, ite_eq_right (mt h.mpr h1)]

theorem four_start (ha : A.PosSemidef) (hd : PositiveDiag A) (hm : Fintype.card I = 4) :
    1 + (W A 1 3 - 4)/8 ≤ ratio A 2 := by
  have h := normalized_total A 1
  have b := W_floor ha hd 2 (by omega)
  have u := W_floor ha hd 4 (by omega)
  rw [hm] at h b u
  norm_num [sum_range_succ, Nat.choose] at h b u
  rw [W_symm A 0 4 (by omega), W_symm A 1 3 (by omega)] at h
  linarith

theorem five_start (ha : A.PosSemidef) (hd : PositiveDiag A) (hm : Fintype.card I = 5) :
    1 + 5/64 + (W A 1 4 - 25/4)/16 ≤ ratio A 2 := by
  have h := normalized_total A 1
  have b := W_floor ha hd 2 (by omega)
  have u := W_floor ha hd 5 (by omega)
  rw [hm] at h b u
  norm_num [sum_range_succ, Nat.choose] at h b u
  rw [W_symm A 0 5 (by omega), W_symm A 1 4 (by omega),W_symm A 3 2 (by omega)] at h
  linarith

end PateAllOrders.Bargmann

end
