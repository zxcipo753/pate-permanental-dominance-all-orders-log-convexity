module

public import PateAllOrders.PermanentIdentities

@[expose] public section

noncomputable section

open Equiv Finset
open scoped Classical Matrix Kronecker ComplexOrder

namespace PateAllOrders

variable {I J : Type}

def shuffle (p : (J → Perm I) × (I → Perm J)) : Perm (I × J) where
  toFun x := (p.1 x.2 x.1, p.2 (p.1 x.2 x.1) x.2)
  invFun x := ((p.1 ((p.2 x.1).symm x.2)).symm x.1, (p.2 x.1).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem shuffle_injective : Function.Injective (shuffle (I := I) (J := J)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have e : a = c := by
    funext j
    apply Equiv.ext
    intro i
    exact congrArg Prod.fst (Equiv.congr_fun h (i,j))
  subst c
  have f : b = d := by
    funext i
    apply Equiv.ext
    intro j
    have h' := congrArg Prod.snd (Equiv.congr_fun h ((a j).symm i,j))
    change b (a j ((a j).symm i)) j = d (a j ((a j).symm i)) j at h'
    simpa using h'
  rw [f]

variable [Fintype I] [Fintype J]

theorem shuffle_mono {R : Type} [CommSemiring R] (A : Matrix I I R) (B : Matrix J J R)
    (p : J → Perm I) (q : I → Perm J) :
    mono (A ⊗ₖ B) (shuffle (p,q)) = (∏ j, mono A (p j)) * ∏ i, mono B (q i) := by
  change (∏ x : I × J, A x.1 (p x.2 x.1) * B x.2 (q (p x.2 x.1) x.2)) = _
  rw [prod_mul_distrib, Fintype.prod_prod_type_right, Fintype.prod_prod_type_right]
  congr 1
  unfold mono
  conv_rhs => rw [prod_comm]
  exact prod_congr rfl fun j _ => Equiv.prod_comp (p j) (fun i => B j (q i j))

variable [DecidableEq I] [DecidableEq J]

theorem sum_copies (f : Perm I → ℝ) :
    (∑ g, f g) ^ Fintype.card J = ∑ p : J → Perm I, ∏ j, f (p j) := by
  simpa only [prod_const, card_univ] using Fintype.prod_sum (fun (_ : J) g => f g)

theorem rectangular
    (a : Perm I → ℝ) (b : Perm J → ℝ) (c : Perm (I × J) → ℝ)
    (hc : ∀ g, 0 ≤ c g)
    (he : ∀ p q, c (shuffle (p,q)) = (∏ j, a (p j)) * ∏ i, b (q i)) :
    (∑ g, a g) ^ Fintype.card J * (∑ g, b g) ^ Fintype.card I ≤ ∑ g, c g := by
  rw [sum_copies (J := J), sum_copies (J := I)]
  calc
    _ = ∑ x : (J → Perm I) × (I → Perm J), c (shuffle x) := by
      rw [Fintype.sum_prod_type, sum_mul]
      simp only [he, mul_sum]
    _ = ∑ g ∈ univ.image shuffle, c g := (sum_image shuffle_injective.injOn).symm
    _ ≤ _ := sum_le_univ_sum_of_nonneg hc

def Z (A : Matrix I I ℂ) : ℝ := P (A.hadamard (A.map star))

theorem Z_eq (A : Matrix I I ℂ) : Z A = ∑ g, ‖mono A g‖ ^ 2 := by
  have h (g : Perm I) :
      mono (A.hadamard (A.map star)) g = ((‖mono A g‖ ^ 2 : ℝ) : ℂ) := by
    rw [← norm_square, ← mono_star, mul_comm]
    exact prod_mul_distrib (s := univ) (f := fun i => A i (g i))
      (g := fun i => star (A i (g i)))
  rw [Z, P, perm_eq_sum]
  simp only [h, ← Complex.ofReal_sum, Complex.ofReal_re]

theorem Z_nonneg (A : Matrix I I ℂ) : 0 ≤ Z A := by rw [Z_eq]; positivity

theorem Z_tensor (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    Z A ^ Fintype.card J * Z B ^ Fintype.card I ≤ Z (A ⊗ₖ B) := by
  rw [Z_eq, Z_eq, Z_eq]
  refine rectangular _ _ _ (fun _ => sq_nonneg _) ?_
  intro p q
  rw [shuffle_mono, norm_mul, mul_pow, norm_prod, norm_prod, prod_pow, prod_pow]

theorem H1 {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    P (A.hadamard B) ^ (2 * Fintype.card I) ≤ Z (A ⊗ₖ B) := by
  have hu : P (A.hadamard B) ≤ ∑ g, ‖mono A g‖ * ‖mono B g‖ := by
    rw [P, perm_eq_sum]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    exact sum_le_sum fun g _ => by simp only [mono, Matrix.hadamard_apply, prod_mul_distrib, norm_mul]; rfl
  have hv := (pow_le_pow_left₀ (permanent_re_nonneg (ha.hadamard hb)) hu 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun g => ‖mono A g‖) (fun g => ‖mono B g‖))
  rw [← Z_eq, ← Z_eq] at hv
  rw [pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) hv _).trans ?_
  rw [mul_pow]
  exact Z_tensor A B

omit [DecidableEq I] in
theorem real_weights (A : Matrix I I ℂ) (h : ∀ i j, 0 ≤ A i j) (g : Perm I) :
    0 ≤ mono A g := by
  have e : mono A g = ((∏ i, (A i (g i)).re : ℝ) : ℂ) := by
    rw [mono, Complex.ofReal_prod]
    exact prod_congr rfl fun i _ => Complex.ext rfl (Complex.nonneg_iff.mp (h i (g i))).2.symm
  rw [e, Complex.zero_le_real]
  exact prod_nonneg fun i _ => (Complex.nonneg_iff.mp (h i (g i))).1

theorem brualdi {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j) :
    P A ^ Fintype.card J * P B ^ Fintype.card I ≤ P (A ⊗ₖ B) := by
  have he {C : Matrix I I ℂ} (h : ∀ i j, 0 ≤ C i j) (g : Perm I) :
      ((mono C g).re : ℂ) = mono C g :=
    Complex.ext rfl (Complex.nonneg_iff.mp (real_weights C h g)).2
  have hf (g : Perm J) : ((mono B g).re : ℂ) = mono B g :=
    Complex.ext rfl (Complex.nonneg_iff.mp (real_weights B hb g)).2
  simp only [P, perm_eq_sum, Complex.re_sum]
  apply rectangular
  · intro g
    refine (Complex.nonneg_iff.mp (real_weights (A ⊗ₖ B) ?_ g)).1
    intro i j
    exact mul_nonneg (ha i.1 j.1) (hb i.2 j.2)
  intro p q
  rw [shuffle_mono]
  conv_rhs => rw [← Complex.ofReal_re ((∏ j, (mono A (p j)).re) * ∏ i, (mono B (q i)).re)]
  simp only [Complex.ofReal_mul, Complex.ofReal_prod, he ha, hf]

end PateAllOrders

end
