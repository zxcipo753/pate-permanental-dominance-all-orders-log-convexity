module

public import PateAllOrders.MomentLimit

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory
open scoped Classical ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D]

def weighted (a b : D → ℕ) (k : ℕ) (z : D → ℂ) : ℂ :=
  kernel a b z * (radiusSq z : ℂ)^k

theorem bump_mon (a : D → ℕ) (i : D) (z : D → ℂ) :
    mon (bump a i) z = mon a z * z i := by
  have e (j : D) : z j ^ bump a i j = z j ^ a j * (if j = i then z j else 1) := by
    by_cases h : j = i
    · simp [bump, h, pow_succ]
    · simp [bump, h]
  simp only [mon, e, prod_mul_distrib, Fintype.prod_ite_eq']

theorem weighted_step (a b : D → ℕ) (k : ℕ) :
    weighted a b (k+1) = fun z => ∑ i, weighted (bump a i) (bump b i) k z := by
  funext z
  have e (i : D) : kernel (bump a i) (bump b i) z =
      kernel a b z * ((‖z i‖^2 : ℝ) : ℂ) := by
    rw [kernel_eval, bump_mon, bump_mon, kernel_eval, star_mul, ← norm_square]
    ring
  simp only [weighted, e, ← sum_mul, ← mul_sum, ← Complex.ofReal_sum, pow_succ, radiusSq]
  ring

theorem weighted_integrable (a b : D → ℕ) (k : ℕ) : Integrable (weighted a b k) := by
  induction k generalizing a b with
  | zero =>
    have e : weighted a b 0 = kernel a b := by funext z; simp [weighted]
    rw [e]
    exact kernel_integrable _ _
  | succ k ih =>
    rw [weighted_step]
    exact integrable_finsetSum _ fun _ _ => ih _ _

theorem weighted_off (a b : D → ℕ) (hab : a ≠ b) (k : ℕ) :
    ∫ z, weighted a b k z = 0 := by
  induction k generalizing a b with
  | zero =>
    have e : weighted a b 0 = kernel a b := by funext z; simp [weighted]
    rw [e, kernel_integral, ite_eq_right hab]
  | succ k ih =>
    rw [weighted_step, integral_finsetSum _ (fun _ _ => weighted_integrable _ _ _)]
    apply sum_eq_zero
    intro i _
    apply ih
    intro h
    exact hab (funext fun j => Nat.add_right_cancel (congrFun h j))

theorem weighted_integral (a b : D → ℕ) (k : ℕ) :
    ∫ z, weighted a b k z =
      ((Fintype.card D + ∑ i, a i).ascFactorial k : ℂ) * (∫ z, kernel a b z) := by
  by_cases he : a = b
  · subst b
    have e : weighted a a k = fun z => (radialTerm a k z : ℂ) := by
      funext z
      have hr : ((kernel a a z).re : ℂ) = kernel a a z := by
        rw [kernel_eval, mul_assoc, mul_comm (mon a z), norm_square, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      rw [weighted, radialTerm, Complex.ofReal_mul, hr, Complex.ofReal_pow]
    rw [e, integral_complex_ofReal, (radial_moments k a).2, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_natCast, kernel_integral, ite_eq_left rfl,
      mul_comm]
  rw [weighted_off _ _ he, kernel_integral, ite_eq_right he, mul_zero]

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

omit [DecidableEq I] in
theorem degree_word (a : I → D) : ∑ i, multiplicity a i = Fintype.card I := by
  simpa only [multiplicity, sum_const, card_univ, smul_eq_mul, mul_one] using
    Fintype.sum_fiberwise a (fun _ => (1 : ℕ))

theorem integrated_value (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (k : ℕ) :
    (∫ z, gauss z * ‖value v z‖^2 * radiusSq z ^ k) =
      ((Fintype.card D + Fintype.card I).ascFactorial k : ℝ) * P A := by
  let T (a b : I → D) (z : D → ℂ) :=
    star (word v a) * word v b * weighted (multiplicity a) (multiplicity b) k z
  have hi (a b : I → D) : Integrable (T a b) :=
    (weighted_integrable _ _ k).const_mul _
  have e (z : D → ℂ) : ((gauss z * ‖value v z‖^2 * radiusSq z ^ k : ℝ) : ℂ) =
      ∑ a : I → D, ∑ b : I → D, T a b z := by
    rw [Complex.ofReal_mul, density_expansion, Complex.ofReal_pow]
    simp only [T, gaussianTerm, weighted, sum_mul, mul_assoc]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_natCast,
    P_cast (of_gram v hv), word_permanent v hv]
  simp_rw [e]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hi a b)), mul_sum]
  apply sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => hi a b), mul_sum]
  apply sum_congr rfl
  intro b _
  unfold T
  rw [integral_const_mul, weighted_integral, degree_word, kernel_integral, count_pairs,
    Nat.cast_ite, Nat.cast_zero]
  ring

def radialProduct (v : I → D → ℂ) (t k : ℕ) (z : D → ℂ) : ℝ :=
  gauss z * (‖value v z‖^2)^t * radiusSq z ^ k

theorem radial_product_integral (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (t k : ℕ) :
    ∫ z, radialProduct v t k z =
      ((Fintype.card D + t * Fintype.card I).ascFactorial k : ℝ) * F A t := by
  let w : Fin t × I → D → ℂ := fun p => v p.2
  have hw (x y : Fin t × I) : copies A t x y = ∑ j, star (w x j) * w y j := hv _ _
  have e (z : D → ℂ) : value w z = value v z ^ t := by
    simp only [value, w, Fintype.prod_prod_type, prod_const, card_univ, Fintype.card_fin]
  have hh := integrated_value w hw k
  have he (z : D → ℂ) : ‖value w z‖^2 = (‖value v z‖^2)^t := by
    rw [e, norm_pow, ← pow_mul, Nat.mul_comm t 2, pow_mul]
  simp_rw [he] at hh
  rw [Fintype.card_prod, Fintype.card_fin] at hh
  exact hh

end PateAllOrders.Fock

end
