module

public import PateAllOrders.Laplace
public import PateAllOrders.Symmetrization

@[expose] public section

noncomputable section

namespace PateAllOrders.Cuts

open Equiv Finset Fock
open scoped Classical Matrix ComplexOrder

variable {I K L : Type}

-- Exchange the two complementary halves while fixing the selected halves.
def exchange : Perm ((K ⊕ L) ⊕ (K ⊕ L)) :=
  let f : (K ⊕ L) ⊕ (K ⊕ L) → (K ⊕ L) ⊕ (K ⊕ L)
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr j) => .inr (.inr j)
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr j) => .inl (.inr j)
  have h : Function.Involutive f := by rintro ((_ | _) | (_ | _)) <;> rfl
  ⟨f,f,h,h⟩

def fold (I : Type) : I ⊕ I → I := Sum.elim id id

variable [Fintype I] [DecidableEq I]

abbrev Choices (I : Type) [Fintype I] :=
  Σ k : Fin (Fintype.card I+1), Slice I k.val × Slice I k.val

def route (x : Choices I) : Perm (I ⊕ I) :=
  let e := Equiv.sumCongr (split x.2.1) (split x.2.2)
  (e.symm.trans exchange).trans e

theorem route_l (x : Choices I) (i : I) :
    ((route x).symm (Sum.inl i)).isLeft = ((split x.2.1).symm i).isLeft := by
  let e := Equiv.sumCongr (split x.2.1) (split x.2.2)
  change (e (exchange.symm (Sum.inl ((split x.2.1).symm i)))).isLeft = _
  cases (split x.2.1).symm i <;> rfl

theorem route_r (x : Choices I) (i : I) :
    ((route x).symm (Sum.inr i)).isLeft = !(((split x.2.2).symm i).isLeft) := by
  let e := Equiv.sumCongr (split x.2.1) (split x.2.2)
  change (e (exchange.symm (Sum.inr ((split x.2.2).symm i)))).isLeft = _
  cases (split x.2.2).symm i <;> rfl

theorem route_sep (x y : Choices I)
    (he : ∀ i, ((route x).symm i).isLeft = ((route y).symm i).isLeft) : x = y := by
  have h1 (i : I) : ((split x.2.1).symm i).isLeft = ((split y.2.1).symm i).isLeft := by
    rw [← route_l, ← route_l, he]
  have h2 (i : I) : ((split x.2.2).symm i).isLeft = ((split y.2.2).symm i).isLeft := by
    have h := he (Sum.inr i)
    rw [route_r, route_r] at h
    cases h1 : ((split x.2.2).symm i).isLeft <;> cases h2 : ((split y.2.2).symm i).isLeft <;> simp_all
  have hs : x.2.1.val = y.2.1.val := Finset.ext fun i => by rw [← split_left, ← split_left, h1]
  have hk : x.1 = y.1 := Fin.ext ((size x.2.1).symm.trans ((congrArg Finset.card hs).trans (size y.2.1)))
  obtain ⟨k,s,t⟩ := x
  obtain ⟨l,u,v⟩ := y
  change k = l at hk
  subst l
  have hsu : s = u := split_sep _ _ h1
  have htv : t = v := split_sep _ _ h2
  rw [hsu,htv]

theorem route_inl (x : Choices I) (i : I) :
    fold I (route x (Sum.inl i)) = splice x.2.1 x.2.2 i := by
  let e := Equiv.sumCongr (split x.2.1) (split x.2.2)
  change fold I (e (exchange (Sum.inl ((split x.2.1).symm i)))) = _
  unfold splice
  cases (split x.2.1).symm i <;> rfl

theorem route_inr (x : Choices I) (i : I) :
    fold I (route x (Sum.inr i)) = splice x.2.2 x.2.1 i := by
  let e := Equiv.sumCongr (split x.2.1) (split x.2.2)
  change fold I (e (exchange (Sum.inr ((split x.2.2).symm i)))) = _
  unfold splice
  cases (split x.2.2).symm i <;> rfl

theorem choices_card (I : Type) [Fintype I] :
    Fintype.card (Choices I) * ((Fintype.card I).factorial * (Fintype.card I).factorial) =
      (Fintype.card (I ⊕ I)).factorial := by
  let n := Fintype.card I
  have hh : Fintype.card (Choices I) = (2*n).choose n := by
    dsimp only [Choices]
    rw [Fintype.card_sigma, ← Nat.sum_range_choose_sq, ← Fin.sum_univ_eq_sum_range]
    simp only [Fintype.card_prod, slice_card, pow_two, n]
  rw [hh, two_mul, Fintype.card_sum, ← mul_assoc]
  exact Nat.add_choose_mul_factorial_mul_factorial n n

def cutMatrix (A : Matrix I I ℂ) (k : ℕ) := LGram A k * (RGram A k)ᵀ

theorem cut_diagonal (A : Matrix I I ℂ) (k : ℕ) (s : Slice I k) :
    cutMatrix A k s s = A.permanent := by
  rw [cutMatrix, ← splice_wick, splice_self]
  exact (perm_eq_sum A).symm

theorem cut_trace (A : Matrix I I ℂ) (k : ℕ) :
    (cutMatrix A k).trace = ((Fintype.card I).choose k : ℂ) * A.permanent := by
  simp only [Matrix.trace, Matrix.diag_apply, cut_diagonal, sum_const,
    card_univ, slice_card, nsmul_eq_mul]

theorem two_copy_permanent (A : Matrix I I ℂ) :
    (copies A 2).permanent = wick A (fold I) (fold I) := by
  let e := (Equiv.boolProdEquivSum I).symm.trans
    (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl I))
  rw [wick_permanent]
  apply per_transport e
  rintro (_ | _) (_ | _) <;> rfl

omit [Fintype I] [DecidableEq I] in
theorem wick_reverse {J : Type} [Fintype J] [DecidableEq J] (A : Matrix I I ℂ) (u v : J → I) :
    wick A u v = wick Aᵀ v u := by
  rw [wick_permanent, wick_permanent, ← Matrix.permanent_transpose (A.submatrix u v)]
  rfl

/-- A complete pair of copies is decomposed by the two subsets directed
to their respective original column blocks. -/
theorem two_copy_trace (A : Matrix I I ℂ) :
    F A 2 = ∑ k ∈ range (Fintype.card I+1), ((cutMatrix A k)^2).trace.re := by
  rw [F, P, two_copy_permanent, wick_reverse, laplace _ _ _ (Equiv.refl _) route route_sep
    (choices_card I), Complex.re_sum, Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type, pow_two, Matrix.trace, Complex.re_sum]
  apply sum_congr rfl
  intro s _
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply sum_congr rfl
  intro t _
  simp only [Equiv.refl_apply, route_inl, route_inr]
  change (wick Aᵀ id (splice s t) * wick Aᵀ id (splice t s)).re = _
  rw [← wick_reverse A, ← wick_reverse A, splice_wick, splice_wick]
  rfl

end PateAllOrders.Cuts

end
