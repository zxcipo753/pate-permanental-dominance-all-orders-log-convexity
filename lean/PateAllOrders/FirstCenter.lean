module

public import PateAllOrders.LowOrders

@[expose] public section

noncomputable section

namespace PateAllOrders

open Finset Bargmann Contractions
open scoped Classical ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

-- Equality in the one-site trace estimate fixes every entry of the gradient Gram matrix.
theorem gradient_isotropic (G : Matrix I I ℂ)
    (ht : ∑ i, (G i i).re = (Fintype.card I : ℝ)) (hs : sizeSq G ≤ Fintype.card I) :
    G = 1 := by
  have he (i j : I) : ‖(G-1) i j‖^2 =
      ‖G i j‖^2 + if j = i then 1 - 2*(G i i).re else 0 := by
    by_cases h : j = i
    · subst j
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, ↓reduceIte, Complex.sq_norm,
        Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      ring
    · simp [h, Ne.symm h]
  have hz : sizeSq (G-1) = 0 := by
    have hn : 0 ≤ sizeSq (G-1) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have e : sizeSq (G-1) = sizeSq G + ((Fintype.card I : ℝ) - 2 * ∑ i, (G i i).re) := by
      simp only [sizeSq, he, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte,
        sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← mul_sum]
    linarith
  apply sub_eq_zero.mp
  apply Matrix.ext
  intro i j
  have h := (sum_eq_zero_iff_of_nonneg
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).mp hz i (mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp h j (mem_univ _)))

theorem first_center_eq [Nonempty I] (ha : A.PosSemidef) (hd : PositiveDiag A) :
    Q A 2 = P A ^ 2 ↔ Diag A := by
  refine ⟨fun he => ?_,fun h => diagonal_copies ha h 2⟩
  have hp := P_pos ha hd
  have hr : ratio A 2 = 1 := by
    rw [ratio, he, show 2-1 = (1:ℕ) by decide, Q_one, pow_two, div_self (by positivity)]
  have ht : ∑ h ∈ range (Fintype.card I+1), W A 1 h =
      ∑ h ∈ range (Fintype.card I+1), ((Fintype.card I).choose h : ℝ) := by
    rw [normalized_total, hr, mul_one, Nat.cast_one, one_add_one_eq_two]
    exact_mod_cast (Nat.sum_range_choose _).symm
  have h1 : W A 1 1 ≤ (Fintype.card I : ℝ) := by
    by_contra! h
    refine (ne_of_lt (sum_lt_sum
      (fun j hj => W_floor ha hd j (mem_range_succ_iff.mp hj))
      ⟨1,mem_range_succ_iff.mpr Fintype.card_pos,?_⟩)) ht.symm
    rwa [Nat.choose_one_right]
  obtain ⟨v,hv⟩ := gram_vectors ha
  have hx : Fintype.card I - 1 + 1 = Fintype.card I :=
    Nat.sub_add_cancel Fintype.card_pos
  rw [W_symm A 1 (Fintype.card I - 1) ((Nat.add_comm _ _).trans hx),
    W_next v hv hx.symm 1, pow_one, Bargmann.cross_self] at h1
  have hpos : 0 < Bargmann.sq (linProd v) := by rw [Bargmann.sq,ip_gram v hv]; exact hp
  exact gamma_diag v hv hd (gradient_isotropic _ (gamma_trace (lin_hom v) hpos) h1)

theorem first_center_all [Nonempty I] (ha : A.PosSemidef) :
    P A^2 ≤ Q A 2 ∧ (Q A 2 = P A^2 ↔ Diag A ∨ ∃ i, A i i = 0) := by
  rcases positive_or_zero ha with hd | ⟨i,hi⟩
  · refine ⟨second_floor ha hd, (first_center_eq ha hd).trans ?_⟩
    exact ⟨Or.inl, fun e => e.elim id (fun ⟨i,hi⟩ => (nonzero_diag hd i hi).elim)⟩
  · have he : P A = 0 := congrArg Complex.re (zero_diagonal ha hi).2.2
    have he' : F A 2 = 0 := congrArg Complex.re
      (zero_diagonal (copies_psd ha 2) (i := (0,i)) hi).2.2
    rw [he,Q,he',zero_div,zero_pow (by decide : 2 ≠ 0)]
    exact ⟨le_rfl,iff_of_true rfl (Or.inr ⟨i,hi⟩)⟩

end PateAllOrders

end
