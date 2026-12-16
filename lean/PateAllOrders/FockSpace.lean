module

public import PateAllOrders.Symmetrization

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset Equiv
open scoped Classical ComplexOrder

variable {I D : Type}

/-- A polynomial is represented by its finitely supported coefficient function. -/
abbrev PolynomialSpace (D : Type) := (D → ℕ) →₀ ℂ

def weight [Fintype D] (a : D → ℕ) : ℕ := ∏ j, (a j).factorial

def pairing [Fintype D] (p q : PolynomialSpace D) : ℂ :=
  ∑ a ∈ p.support, (weight a : ℂ) * star (p a) * q a

theorem pairing_self [Fintype D] (p : PolynomialSpace D) :
    pairing p p = ((∑ a ∈ p.support, (weight a : ℝ) * ‖p a‖^2 : ℝ) : ℂ) := by
  rw [pairing, Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => by
    rw [mul_assoc, norm_square, Complex.ofReal_mul, Complex.ofReal_natCast]

def multiplicity [Fintype I] [DecidableEq D] (a : I → D) (j : D) :=
  Fintype.card {i // a i = j}

abbrev Pairings (a b : I → D) := {σ : Perm I // ∀ i, b (σ i) = a i}

def fiberPairs (a b : I → D) :
    Pairings a b ≃ (∀ j, {i // a i = j} ≃ {i // b i = j}) where
  toFun σ j := σ.val.subtypeEquiv (fun i => by rw [σ.property i])
  invFun e := ⟨((sigmaFiberEquiv a).symm.trans (sigmaCongrRight e)).trans (sigmaFiberEquiv b),
    fun i => (e (a i) ⟨i, rfl⟩).property⟩
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rfl
  right_inv e := by
    funext j
    apply Equiv.ext
    rintro ⟨i,rfl⟩
    apply Subtype.ext
    rfl

variable [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq D]

theorem count_pairs (a b : I → D) :
    Fintype.card {σ : Perm I // ∀ i, b (σ i) = a i} =
      if multiplicity a = multiplicity b then weight (multiplicity a) else 0 := by
  by_cases h : multiplicity a = multiplicity b
  · rw [ite_eq_left h, Fintype.card_congr (fiberPairs a b), Fintype.card_pi]
    apply prod_congr rfl
    intro j _
    let e : {i // a i = j} ≃ {i // b i = j} := Fintype.equivOfCardEq (congrFun h j)
    exact Fintype.card_equiv e
  · rw [ite_eq_right h, Fintype.card_eq_zero_iff]
    exact ⟨fun σ => h (funext fun j => Fintype.card_congr (fiberPairs a b σ j))⟩

theorem sum_pairs (a : I → D) (f : (I → D) → ℂ) :
    (∑ b, (Fintype.card {σ : Perm I // ∀ i, b (σ i) = a i} : ℂ) * f b) =
    ∑ σ : Perm I, f (a ∘ σ.symm) := by
  have test (b : I → D) (σ : Perm I) :
      (∀ i, b (σ i) = a i) ↔ b = a ∘ σ.symm := by
    constructor
    · intro h
      exact funext fun j => by simpa using h (σ.symm j)
    · rintro rfl i
      simp
  calc
    _ = ∑ b, ∑ σ : Perm I, if b = a ∘ σ.symm then f b else 0 := by
      apply sum_congr rfl
      intro b _
      rw [Fintype.card_subtype, ← sum_filter]
      simp only [test, sum_const, nsmul_eq_mul]
    _ = _ := by rw [sum_comm]; simp

theorem word_permanent {A : Matrix I I ℂ} (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) :
    A.permanent = ∑ a : I → D, ∑ b : I → D,
      (Fintype.card {σ : Perm I // ∀ i, b (σ i) = a i} : ℂ) *
        (star (word v a) * word v b) := by
  have collapse (a : I → D) := sum_pairs a (fun b => star (word v a) * word v b)
  rw [perm_eq_sum]
  simp_rw [collapse]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  unfold mono
  simp only [hv]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  unfold word
  rw [prod_mul_distrib, star_prod]
  congr 1
  rw [← Equiv.prod_comp σ (fun i => v i ((a ∘ σ.symm) i))]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

def splitCoeffs (v : I → D → ℂ) : PolynomialSpace D :=
  ∑ a : I → D, Finsupp.single (multiplicity a) (word v a)

omit [DecidableEq D] in
theorem pairing_single (p q : PolynomialSpace D) :
    pairing p q = ∑ a ∈ p.support, star (p a) * ((weight a : ℂ) * q a) := by
  exact sum_congr rfl fun _ _ => by ring

theorem split_pairing {A : Matrix I I ℂ} (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) :
    pairing (splitCoeffs v) (splitCoeffs v) = A.permanent := by
  let c := splitCoeffs v
  let t := univ.image (multiplicity (I := I) (D := D))
  have eval (α : D → ℕ) : c α = ∑ a : I → D, if multiplicity a = α then word v a else 0 := by
    simp only [c, splitCoeffs, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  have hs : c.support ⊆ t := by
    intro α h
    by_contra hn
    have no (a : I → D) : multiplicity a ≠ α :=
      fun e => hn (mem_image.mpr ⟨a, mem_univ _, e⟩)
    exact (Finsupp.mem_support_iff.mp h) (by simp [eval, no])
  change pairing c c = _
  rw [pairing_single, sum_subset hs (fun α _ hn => by
    rw [Finsupp.notMem_support_iff.mp hn, mul_zero, mul_zero])]
  calc
    _ = ∑ a : I → D, star (word v a) * ((weight (multiplicity a) : ℂ) * c (multiplicity a)) := by
      have expand (α : D → ℕ) :
          star (c α) * ((weight α : ℂ) * c α) =
          ∑ a : I → D, if multiplicity a = α then
            star (word v a) * ((weight α : ℂ) * c α) else 0 := by
        conv_lhs => lhs; rw [eval, star_sum]
        rw [sum_mul]
        apply sum_congr rfl
        intro a _
        by_cases ha : multiplicity a = α
        · rw [ite_eq_left ha, ite_eq_left ha]
        · rw [ite_eq_right ha, ite_eq_right ha, star_zero, zero_mul]
      simp_rw [expand]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_ite_eq_of_mem _ _ _ (mem_image_of_mem _ (mem_univ a))
    _ = _ := by
      rw [word_permanent v hv]
      apply sum_congr rfl
      intro a _
      rw [eval, mul_sum, mul_sum]
      apply sum_congr rfl
      intro b _
      rw [count_pairs]
      by_cases h : multiplicity a = multiplicity b
      · rw [ite_eq_left h, ite_eq_left (Eq.symm h)]
        ring
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), Nat.cast_zero, zero_mul, mul_zero, mul_zero]

end PateAllOrders.Fock

end
