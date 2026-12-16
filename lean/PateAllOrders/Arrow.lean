module

public import PateAllOrders.Exchanges

@[expose] public section

noncomputable section

namespace PateAllOrders.Bargmann

open Finset MvPolynomial Equiv
open scoped Classical

variable {I J D : Type}

abbrev Rest {X : Type} (x : X) := {y // y ≠ x}

def insertPair [DecidableEq I] [DecidableEq J] (i : I)
    (x : Σ j : J, Rest i ≃ Rest j) : I ≃ J :=
  ((optionSubtypeNe i).symm.trans (optionCongr x.2)).trans (optionSubtypeNe x.1)

theorem insert_self [DecidableEq I] [DecidableEq J] (i : I)
    (x : Σ j : J, Rest i ≃ Rest j) : insertPair i x i = x.1 := by
  simp [insertPair]

theorem insert_other [DecidableEq I] [DecidableEq J] (i : I)
    (x : Σ j : J, Rest i ≃ Rest j) (a : Rest i) :
    insertPair i x a.val = (x.2 a).val := by
  simp [insertPair, optionSubtypeNe_symm_of_ne a.property]

def arrows [DecidableEq I] [DecidableEq J] (i : I) :
    (Σ j : J, Rest i ≃ Rest j) ≃ (I ≃ J) where
  toFun := insertPair i
  invFun e := ⟨e i,e.subtypeEquiv (fun x => not_congr e.injective.eq_iff.symm)⟩
  left_inv x := by
    apply Sigma.ext (insert_self i x)
    generalize he : insertPair i x = e
    have h : e i = x.1 := he ▸ insert_self i x
    obtain ⟨j,u⟩ := x
    change e i = j at h
    subst j
    apply heq_of_eq
    apply Equiv.ext
    intro a
    exact Subtype.ext ((congrArg (fun b : I ≃ J => b a.val) he.symm).trans (insert_other _ _ a))
  right_inv e := by
    apply Equiv.ext
    intro a
    by_cases h : a = i
    · subst a
      exact insert_self _ _
    · exact insert_other i ⟨e i,e.subtypeEquiv
        (fun _ => not_congr e.injective.eq_iff.symm)⟩ ⟨a,h⟩

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Expand on a row, also allowing the summand to depend on an additive
statistic of the chosen arrows. -/
theorem arrow_sum (i : I) (a : I → J → ℂ) (c : I → J → ℕ) (f : ℕ → ℂ → ℂ) :
    (∑ e : I ≃ J, f (∑ x, c x (e x)) (∏ x, a x (e x))) =
    ∑ j : J, ∑ e : Rest i ≃ Rest j,
      f (c i j + ∑ x, c x.val (e x).val) (a i j * ∏ x, a x.val (e x).val) := by
  rw [← Equiv.sum_comp (arrows i) (fun e => f (∑ x, c x (e x)) (∏ x, a x (e x))),
    Fintype.sum_sigma]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro e _
  change f (∑ x, c x (insertPair i ⟨j,e⟩ x)) (∏ x, a x (insertPair i ⟨j,e⟩ x)) = _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i, Fintype.prod_eq_mul_prod_subtype_ne _ i]
  simp only [insert_self, insert_other]

variable [Fintype D]

def linProd (v : I → D → ℂ) := ∏ i, line (v i)

def part (b : I → Bool) (v : I → D → ℂ) : Form D :=
  ∏ i, if b i then line (v i) else 1

def rest {X : Type} (i : I) (f : I → X) (j : Rest i) := f j.val

omit [Fintype I] [DecidableEq I] [Fintype D] in
theorem d_line_prod (s : Finset I) [DecidableEq I] (u : I → Form D) (a : D) :
    pderiv a (∏ i ∈ s, u i) =
      ∑ i ∈ s, pderiv a (u i) * ∏ j ∈ s.erase i, u j := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, sum_empty, pderiv_one]
  | @insert i s hi ih =>
    rw [prod_insert hi, pderiv_mul, ih, sum_insert hi, erase_insert hi, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hn : j ≠ i := ne_of_mem_of_not_mem hj hi
    rw [erase_insert_of_ne hn.symm, prod_insert (notMem_mono (erase_subset _ _) hi), mul_left_comm]

omit [Fintype D] in
theorem erased (u : I → Form D) (i : I) :
    (∏ j ∈ univ.erase i, u j) = ∏ j : Rest i, u j.val :=
  prod_subtype _ (by simp) u

theorem diff_part (a : D → ℂ) (b : I → Bool) (v : I → D → ℂ) :
    diff a (part b v) = ∑ i, C (star (if b i then ∑ j, star (a j)*v i j else 0)) *
      part (rest i b) (rest i v) := by
  unfold diff part
  simp_rw [d_line_prod, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have her : (∏ j ∈ univ.erase i, if b j then line (v j) else 1) =
      ∏ j : Rest i, if rest i b j then line (rest i v j) else 1 := by
    rw [erased (fun j => if b j then line (v j) else 1) i]
    rfl
  simp_rw [her]
  cases h : b i with
  | false => simp
  | true =>
    simp only [ite_true, d_line, star_sum, map_sum, sum_mul]
    apply sum_congr rfl
    intro j _
    rw [star_mul, star_star, mul_comm (star _), map_mul, mul_assoc]

omit [DecidableEq I] in
theorem part_all (v : I → D → ℂ) : part (fun _ => true) v = linProd v := by
  simp [part, linProd]

omit [DecidableEq I] in
theorem part_mul (v : I → D → ℂ) (b : I → Bool) :
    part b v * part (fun i => !(b i)) v = linProd v := by
  rw [part, part, ← prod_mul_distrib, linProd]
  exact prod_congr rfl fun i _ => by cases b i <;> simp

theorem part_remove (v : I → D → ℂ) (b : I → Bool) (i : I) :
    part b v = (if b i then line (v i) else 1) * part (rest i b) (rest i v) :=
  Fintype.prod_eq_mul_prod_subtype_ne _ i

theorem lin_remove (v : I → D → ℂ) (i : I) :
    linProd v = line (v i) * linProd (rest i v) := Fintype.prod_eq_mul_prod_subtype_ne _ i

theorem diff_prod (a : D → ℂ) (v : I → D → ℂ) :
    diff a (linProd v) = ∑ i, C (star (∑ j, star (a j)*v i j)) * linProd (rest i v) := by
  have h := diff_part a (fun _ => true) v
  simp only [part_all, ↓reduceIte] at h
  exact h

theorem rest_card (i : I) : Fintype.card (Rest i) = Fintype.card I - 1 := by
  have h := Fintype.card_congr (optionSubtypeNe i)
  rw [Fintype.card_option] at h
  exact (Nat.add_sub_cancel _ 1).symm.trans (congrArg (· - 1) h)

theorem ip_prod_aux (n : ℕ) (v : I → D → ℂ) (w : J → D → ℂ) (hc : Fintype.card I = Fintype.card J)
    (hn : Fintype.card I = n) :
    ip (linProd w) (linProd v) = ∑ e : I ≃ J, ∏ i, ∑ a, star (v i a)*w (e i) a := by
  induction n generalizing I J with
  | zero =>
    have ei : IsEmpty I := Fintype.card_eq_zero_iff.mp hn
    have ej : IsEmpty J := Fintype.card_eq_zero_iff.mp (hc.symm.trans hn)
    have eu : Unique (I ≃ J) := ⟨⟨Equiv.equivOfIsEmpty _ _⟩,fun _ => Equiv.ext isEmptyElim⟩
    simp [linProd,ip_one]
  | succ n ih =>
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    have he := arrow_sum (J := J) i (fun i j => ∑ a, star (v i a)*w j a)
      (fun _ _ => 0) (fun _ z => z)
    rw [he, lin_remove v i, ← flip, line_adj, flip, diff_prod, ip_sum']
    apply sum_congr rfl
    intro j _
    rw [ip_scale', star_star, ih (rest i v) (rest j w) (by rw [rest_card,rest_card,hc])
      (by rw [rest_card,hn,Nat.add_sub_cancel]), mul_sum]
    rfl

end PateAllOrders.Bargmann

end
