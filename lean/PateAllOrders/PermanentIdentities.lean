module

public import PateAllOrders.Wick

@[expose] public section

noncomputable section

namespace PateAllOrders

open Equiv Finset
open scoped Classical Matrix ComplexOrder

variable {I : Type} [Fintype I] {A : Matrix I I ℂ}

theorem diagonal_real (ha : A.PosSemidef) (i : I) :
    0 ≤ (A i i).re ∧ ((A i i).re : ℂ) = A i i := by
  obtain ⟨v,hv⟩ := gram_vectors ha
  have e : A i i = ((∑ k, ‖v i k‖ ^ 2 : ℝ) : ℂ) := by
    rw [hv, Complex.ofReal_sum]
    exact sum_congr rfl fun k _ => norm_square _
  rw [e, Complex.ofReal_re]
  exact ⟨by positivity, rfl⟩

theorem zero_diagonal [DecidableEq I] (ha : A.PosSemidef) {i : I} (hi : A i i = 0) :
    (∀ j, A i j = 0 ∧ A j i = 0) ∧ (∀ g, mono A g = 0) ∧ A.permanent = 0 := by
  obtain ⟨v,hv⟩ := gram_vectors ha
  have he : (∑ k, ‖v i k‖ ^ 2 : ℝ) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero, ← hi, hv]
    exact sum_congr rfl fun k _ => (norm_square _).symm
  have hz (k : I) : v i k = 0 := by
    have h := single_le_sum (f := fun l => ‖v i l‖ ^ 2)
      (fun l _ => sq_nonneg _) (mem_univ k)
    rw [he] at h
    exact norm_eq_zero.mp (by nlinarith)
  have hrow (j : I) : A i j = 0 ∧ A j i = 0 := by simp [hv, hz]
  have hm (g : Perm (I)) : mono A g = 0 :=
    prod_eq_zero (mem_univ i) (hrow _).1
  refine ⟨hrow, hm, ?_⟩
  rw [perm_eq_sum]
  exact sum_eq_zero fun g _ => hm g

def scaleToUnit (A : Matrix I I ℂ) (d : I → ℂ) : Matrix I I ℂ :=
  fun i j => d i * A i j * d j

theorem scale_correlation (ha : A.PosSemidef) (hn : ∀ i, A i i ≠ 0) :
    ∃ C : Matrix I I ℂ, C.PosSemidef ∧ (∀ i, C i i = 1) ∧
      (∀ i, 0 < (A i i).re) ∧
      ∀ g, mono A g = (∏ i, A i i) * mono C g := by
  have hp (i : I) : 0 < (A i i).re := by
    refine lt_of_le_of_ne (diagonal_real ha i).1 fun h => hn i ?_
    rw [← (diagonal_real ha i).2, ← h, Complex.ofReal_zero]
  let d (i : I) := ((Real.sqrt (A i i).re : ℂ))⁻¹
  have hd (i : I) : A i i * d i * d i = 1 := by
    have e : (Real.sqrt (A i i).re : ℂ) ^ 2 = A i i := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (hp i).le, (diagonal_real ha i).2]
    unfold d
    rw [mul_assoc, ← pow_two, inv_pow, e, mul_inv_cancel₀ (hn i)]
  refine ⟨scaleToUnit A d, ?_, fun i => ?_, hp, fun g => ?_⟩
  · obtain ⟨v,hv⟩ := gram_vectors ha
    apply of_gram (fun i k => d i * v i k)
    intro i j
    have hstar : star (d i) = d i := by simp [d]
    rw [scaleToUnit, hv, mul_sum, sum_mul]
    exact sum_congr rfl fun k _ => by rw [star_mul, hstar]; ring
  · change d i * A i i * d i = 1
    rw [mul_comm (d i) (A i i), hd]
  · unfold mono scaleToUnit
    rw [prod_mul_distrib, prod_mul_distrib, Equiv.prod_comp g d]
    have h : (∏ i, A i i) * (∏ i, d i) * (∏ i, d i) = 1 := by
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      simp only [hd, prod_const_one]
    calc
      _ = ((∏ i, A i i) * (∏ i, d i) * (∏ i, d i)) * ∏ i, A i (g i) := by rw [h, one_mul]
      _ = _ := by ring

def P [DecidableEq I] (M : Matrix I I ℂ) : ℝ := M.permanent.re

def D (M : Matrix I I ℂ) : ℝ := ∏ i, (M i i).re

def Diag (M : Matrix I I ℂ) : Prop := ∀ i j, i ≠ j → M i j = 0

def PositiveDiag (M : Matrix I I ℂ) : Prop := ∀ i, 0 < (M i i).re

omit [Fintype I] in
theorem nonzero_diag {M : Matrix I I ℂ} (h : PositiveDiag M) (i : I) : M i i ≠ 0 := by
  intro hz
  have h' := h i
  rw [hz, Complex.zero_re] at h'
  exact lt_irrefl _ h'

theorem positive_or_zero (ha : A.PosSemidef) : PositiveDiag A ∨ ∃ i, A i i = 0 := by
  refine or_iff_not_imp_right.mpr fun hn i => ?_
  have h := diagonal_real ha i
  exact h.1.lt_of_ne fun e => hn ⟨i, by rw [← h.2, ← e, Complex.ofReal_zero]⟩

theorem D_cast (ha : A.PosSemidef) : (D A : ℂ) = ∏ i, A i i := by
  rw [D, Complex.ofReal_prod]
  exact prod_congr rfl fun i _ => (diagonal_real ha i).2

variable [DecidableEq I]

theorem P_cast (ha : A.PosSemidef) : (P A : ℂ) = A.permanent :=
  Complex.ext rfl (permanent_im_eq_zero ha).symm

theorem P_diag (ha : A.PosSemidef) (hd : Diag A) : P A = D A := by
  have h : A = Matrix.diagonal (fun i => A i i) := by
    ext i j : 1
    by_cases he : i = j
    · subst j; rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ he, hd i j he]
  apply Complex.ofReal_injective
  rw [P_cast ha, D_cast ha]
  exact (congrArg Matrix.permanent h).trans Matrix.permanent_diagonal

open Fock

def principal (A : Matrix I I ℂ) (s : Finset I) : ℝ :=
  (wick A (fun i : s => i.val) (fun i : s => i.val)).re

theorem principal_univ (A : Matrix I I ℂ) : principal A univ = P A := by
  let e : ↥(univ : Finset I) ≃ I := Equiv.subtypeUnivEquiv (fun i => mem_univ i)
  have he : A.permanent = (A.submatrix e e).permanent :=
    per_transport e (fun _ _ => rfl)
  rw [P, he, perm_eq_sum]
  rfl

omit [Fintype I] in
theorem principal_empty (A : Matrix I I ℂ) : principal A ∅ = 1 := by
  unfold principal
  rw [wick_permanent, Matrix.permanent_isEmpty, Complex.one_re]

theorem principal_insert (ha : A.PosSemidef) (s : Finset I) {i : I} (hi : i ∉ s) :
    principal A (insert i s) = (A i i).re * principal A s +
      form (removed A (fun a : s => a.val)) (fun a => A i a.val) := by
  let u : s → I := fun a => a.val
  let t := insert i s
  let v : t → I := fun a => a.val
  let e : Option ↥s ≃ ↥t := (Finset.subtypeInsertEquivOption hi).symm
  have eq (x : Option ↥s) : v (e x) = put i u x := by cases x <;> rfl
  have hp : (A.submatrix v v).permanent = (A.submatrix (put i u) (put i u)).permanent := by
    apply per_transport e
    intro x y
    exact congrArg₂ A (eq x) (eq y)
  rw [perm_eq_sum, perm_eq_sum] at hp
  change wick A v v = wick A (put i u) (put i u) at hp
  have hs (a : s) : A (u a) i = star (A i (u a)) :=
    (congrFun (congrFun ha.isHermitian (u a)) i).symm
  have hd : (A i i).im = 0 := (congrArg Complex.im (diagonal_real ha i).2).symm
  change (wick A v v).re = _
  rw [hp, wick_put, Complex.add_re, Complex.mul_re, hd, zero_mul, sub_zero]
  simp_rw [hs]
  rfl

theorem principal_step (ha : A.PosSemidef) {s : Finset I} {i : I} (hi : i ∉ s) :
    (A i i).re * principal A s ≤ principal A (insert i s) := by
  rw [principal_insert ha s hi]
  exact le_add_of_nonneg_right (form_pos (removed_psd ha _) _)

theorem marcus (ha : A.PosSemidef) : D A ≤ P A := by
  rw [← principal_univ, D]
  generalize (univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, principal_empty]
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (mul_le_mul_of_nonneg_left ih (diagonal_real ha i).1).trans (principal_step ha hi)

theorem principal_pair (ha : A.PosSemidef) {i j : I} (h : i ≠ j) :
    principal A {i, j} = (A i i).re * (A j j).re + ‖A i j‖ ^ 2 := by
  let x : ↥({j} : Finset I) := ⟨j, mem_singleton_self _⟩
  have hc : Fintype.card ↥({j} : Finset I) = 1 := by simp
  have hj : principal A {j} = (A j j).re := by
    unfold principal
    rw [wick_permanent, Matrix.permanent_eq_elem_of_card_eq_one hc x]
    rfl
  rw [principal_insert ha {j} (by simpa using h), hj]
  let su : Subsingleton ↥({j} : Finset I) := Fintype.card_le_one_iff_subsingleton.mp hc.le
  have ux (f : ↥({j} : Finset I) → ℂ) : ∑ a, f a = f x := by
    exact sum_eq_single x (fun a _ hn => (hn (Subsingleton.elim a x)).elim)
      (fun hn => (hn (mem_univ _)).elim)
  unfold form removed
  rw [ux, ux, wick_permanent, Matrix.permanent_eq_elem_of_card_eq_one hc x]
  simp [Matrix.submatrix_apply, hole, marker, x, Complex.sq_norm, Complex.normSq_apply]

theorem marcus_strict (ha : A.PosSemidef) (hp : PositiveDiag A)
    (hn : ¬Diag A) : D A < P A := by
  unfold Diag at hn
  push Not at hn
  obtain ⟨i, j, hij, hne⟩ := hn
  let t : Finset I := {i, j}
  have base : (∏ x ∈ t, (A x x).re) < principal A t := by
    rw [show t = {i, j} from rfl, principal_pair ha hij, prod_insert (by simpa using hij),
      prod_singleton]
    exact lt_add_of_pos_right _ (pow_pos (norm_pos_iff.mpr hne) 2)
  have lift (s : Finset I) : (∏ x ∈ s ∪ t, (A x x).re) < principal A (s ∪ t) := by
    induction s using Finset.induction_on with
    | empty => simpa using base
    | @insert a s _ ih =>
      rw [insert_union]
      by_cases he : a ∈ s ∪ t
      · rw [insert_eq_of_mem he]; exact ih
      rw [prod_insert he]
      exact (mul_lt_mul_of_pos_left ih (hp a)).trans_le (principal_step ha he)
  rw [D, ← principal_univ]
  have hu := lift univ
  rw [Finset.union_eq_left.mpr (Finset.subset_univ t)] at hu
  exact hu

end PateAllOrders

end
