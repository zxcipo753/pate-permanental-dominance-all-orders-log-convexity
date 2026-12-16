module

public import PateAllOrders.Purity

@[expose] public section

noncomputable section

namespace PateAllOrders.Cuts

open Finset Equiv Fock
open scoped Classical Matrix Kronecker ComplexOrder

theorem permanent_two {R : Type} [CommSemiring R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.permanent = A 0 0 * A 1 1 + A 1 0 * A 0 1 := by
  have hn : (1 : Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have he := Equiv.congr_fun h 0
    simp at he
  have hu : ({1,Equiv.swap 0 1} : Finset (Perm (Fin 2))) = univ :=
    Finset.eq_univ_of_card _ (by simp [hn, Fintype.card_perm])
  rw [Matrix.permanent, ← hu, sum_insert (by simpa only [mem_singleton] using hn), sum_singleton]
  simp only [Fin.prod_univ_two, Perm.one_apply, swap_apply_left, swap_apply_right]

variable {I : Type}

def site : I ⊕ I → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)

def twoBlocks (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix I I ℂ) :
    Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  fun i j => A (site i) (site j) * B (fold I i) (fold I j)

variable [Fintype I] [DecidableEq I]

theorem twoBlocks_permanent (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix I I ℂ) :
    (A ⊗ₖ B).permanent = (twoBlocks A B).permanent := by
  let e := (Equiv.boolProdEquivSum I).symm.trans
    (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl I))
  apply per_transport e
  rintro (_ | _) (_ | _) <;> rfl

theorem route_prod_left (x : Choices I) (a : Fin 2 → ℂ) :
    (∏ i, a (site (route x (.inl i)))) = a 0 ^ x.1.val * a 1 ^ (Fintype.card I-x.1.val) := by
  have h (i : I) : site (route x (.inl i)) =
      Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1) ((split x.2.1).symm i) := by
    let e := Equiv.sumCongr (split x.2.1) (split x.2.2)
    change site (e (exchange (Sum.inl ((split x.2.1).symm i)))) = _
    cases (split x.2.1).symm i <;> rfl
  rw [← Equiv.prod_comp (split x.2.1) (fun i => a (site (route x (.inl i)))),
    Fintype.prod_sum_type]
  simp only [h, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ,
    Fintype.card_fin]

theorem route_prod_right (x : Choices I) (a : Fin 2 → ℂ) :
    (∏ i, a (site (route x (.inr i)))) = a 1 ^ x.1.val * a 0 ^ (Fintype.card I-x.1.val) := by
  have h (i : I) : site (route x (.inr i)) =
      Sum.elim (fun _ => (1 : Fin 2)) (fun _ => 0) ((split x.2.2).symm i) := by
    let e := Equiv.sumCongr (split x.2.1) (split x.2.2)
    change site (e (exchange (Sum.inr ((split x.2.2).symm i)))) = _
    cases (split x.2.2).symm i <;> rfl
  rw [← Equiv.prod_comp (split x.2.2) (fun i => a (site (route x (.inr i)))),
    Fintype.prod_sum_type]
  simp only [h, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ,
    Fintype.card_fin]

theorem first_block (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix I I ℂ) (x : Choices I) :
    wick (twoBlocks A B)ᵀ Sum.inl (fun i => route x (.inl i)) =
    (A 0 0 ^ x.1.val * A 1 0 ^ (Fintype.card I-x.1.val)) *
      cutMatrix B x.1.val x.2.1 x.2.2 := by
  rw [← wick_reverse, cutMatrix, ← splice_wick]
  unfold wick
  rw [mul_sum]
  apply sum_congr rfl
  intro σ _
  change (∏ i, A (site (route x (.inl i))) 0 * B (fold I (route x (.inl i))) (σ i)) = _
  rw [prod_mul_distrib, route_prod_left x (fun i => A i 0)]
  simp only [route_inl, id_eq]

theorem second_block (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix I I ℂ) (x : Choices I) :
    wick (twoBlocks A B)ᵀ Sum.inr (fun i => route x (.inr i)) =
    (A 1 1 ^ x.1.val * A 0 1 ^ (Fintype.card I-x.1.val)) *
      cutMatrix B x.1.val x.2.2 x.2.1 := by
  rw [← wick_reverse, cutMatrix, ← splice_wick]
  unfold wick
  rw [mul_sum]
  apply sum_congr rfl
  intro σ _
  change (∏ i, A (site (route x (.inr i))) 1 * B (fold I (route x (.inr i))) (σ i)) = _
  rw [prod_mul_distrib, route_prod_right x (fun i => A i 1)]
  simp only [route_inr, id_eq]

/-- Two-site expansion, retaining the two site weights independently. -/
theorem two_site_expansion (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix I I ℂ) :
    (A ⊗ₖ B).permanent =
    ∑ k ∈ range (Fintype.card I+1),
      (A 0 0 * A 1 1)^k * (A 1 0 * A 0 1)^(Fintype.card I-k) *
        ((cutMatrix B k)^2).trace := by
  rw [twoBlocks_permanent]
  change wick (twoBlocks A B)ᵀ id id = _
  rw [laplace _ _ _ (Equiv.refl _) route route_sep (choices_card I),
    Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type, pow_two, Matrix.trace, mul_sum]
  apply sum_congr rfl
  intro s _
  rw [Matrix.diag_apply, Matrix.mul_apply, mul_sum]
  apply sum_congr rfl
  intro t _
  let x : Choices I := ⟨k,s,t⟩
  change wick (twoBlocks A B)ᵀ Sum.inl (fun i => route x (.inl i)) *
    wick (twoBlocks A B)ᵀ Sum.inr (fun i => route x (.inr i)) = _
  rw [first_block, second_block, mul_pow, mul_pow]
  dsimp only [x]
  ring

def excess (B : Matrix I I ℂ) (k : ℕ) : ℂ :=
  ((cutMatrix B k)^2).trace - ((Fintype.card I).choose k : ℂ) * B.permanent^2

theorem excess_nonneg {B : Matrix I I ℂ} (hb : B.PosSemidef) {k : ℕ}
    (hk : k ≤ Fintype.card I) : 0 ≤ excess B k := by
  let L := LGram B k
  let R := (RGram B k)ᵀ
  have hl : L.PosSemidef := wick_gram hb left
  have hr : R.PosSemidef := (wick_gram hb (right (I := I) (k := k))).transpose
  obtain ⟨V,hV⟩ := gram_factor hl
  have he : ((cutMatrix B k)^2).trace = ((V*R*Vᴴ)^2).trace := by
    change ((L*R)^2).trace = _
    rw [hV, pow_two, pow_two,
      show V*R*Vᴴ*(V*R*Vᴴ) = (V*R*(Vᴴ*V)*R)*Vᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_cycle (V*R*(Vᴴ*V)) R Vᴴ]
    simp only [Matrix.mul_assoc]
  have ht : 0 ≤ ((cutMatrix B k)^2).trace := by
    rw [he]
    exact ((hr.mul_mul_conjTranspose_same V).pow 2).trace_nonneg
  have hp := purity hb hk
  have hcap : cap (Fintype.card I) B.rank k ≤ (Fintype.card I).choose k := min_le_left _ _
  have h := hp.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcap)
    (Complex.nonneg_iff.mp ht).1)
  have hc : (0 : ℝ) < (Fintype.card I).choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  rw [excess, sub_nonneg, ← P_cast hb, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.le_def, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨le_of_mul_le_mul_left ?_ hc,(Complex.nonneg_iff.mp ht).2⟩
  rw [← mul_assoc, ← pow_two, ← mul_pow]
  exact h

theorem two_site_difference (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix I I ℂ) :
    (A ⊗ₖ B).permanent - A.permanent^Fintype.card I * B.permanent^2 =
    ∑ k ∈ range (Fintype.card I+1),
      (A 0 0 * A 1 1)^k * (A 1 0 * A 0 1)^(Fintype.card I-k) * excess B k := by
  rw [two_site_expansion, permanent_two, add_pow, sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by rw [excess, mul_sub, mul_assoc _ _ (B.permanent^2)]

theorem two_site_tensor {A : Matrix (Fin 2) (Fin 2) ℂ} {B : Matrix I I ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) :
    P A^Fintype.card I * P B^2 ≤ P (A ⊗ₖ B) := by
  have h : 0 ≤ (A ⊗ₖ B).permanent - A.permanent^Fintype.card I * B.permanent^2 := by
    rw [two_site_difference]
    apply sum_nonneg
    intro k hk
    have hd := mul_nonneg (ha.diag_nonneg (i := 0)) (ha.diag_nonneg (i := 1))
    have hx : 0 ≤ A 1 0 * A 0 1 := by
      rw [← ha.isHermitian.apply 1 0, norm_square, Complex.zero_le_real]
      exact sq_nonneg _
    exact mul_nonneg (mul_nonneg (pow_nonneg hd _) (pow_nonneg hx _))
      (excess_nonneg hb (mem_range_succ_iff.mp hk))
  rw [sub_nonneg, ← P_cast ha, ← P_cast hb, ← P_cast (ha.kronecker hb),
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.real_le_real] at h
  exact h

end PateAllOrders.Cuts

end
