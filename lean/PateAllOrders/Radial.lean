module

public import PateAllOrders.Gaussian

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory
open scoped Classical ComplexOrder Real

variable {D : Type} [Fintype D] [DecidableEq D]

def bump (a : D → ℕ) (i j : D) : ℕ := a j + if j = i then 1 else 0

theorem bump_degree (a : D → ℕ) (i : D) :
    ∑ j, bump a i j = (∑ j, a j) + 1 := by
  simp [bump, sum_add_distrib]

theorem bump_weight (a : D → ℕ) (i : D) :
    weight (bump a i) = (a i + 1) * weight a := by
  have h (j : D) : (bump a i j).factorial =
      (if j = i then a j + 1 else 1) * (a j).factorial := by
    by_cases hj : j = i
    · simp [hj, bump, Nat.factorial_succ]
    · simp [bump, hj]
  rw [weight, weight]
  simp_rw [h]
  rw [prod_mul_distrib, Fintype.prod_ite_eq']

def radialTerm (a : D → ℕ) (k : ℕ) (z : D → ℂ) :=
  (kernel a a z).re * radiusSq z ^ k

theorem bump_kernel (a : D → ℕ) (i : D) (z : D → ℂ) :
    (kernel (bump a i) (bump a i) z).re = (kernel a a z).re * ‖z i‖^2 := by
  rw [diagonal_kernel, diagonal_kernel]
  have h (j : D) : (‖z j‖^2)^(bump a i j) =
      (‖z j‖^2)^(a j) * (if j = i then ‖z j‖^2 else 1) := by
    by_cases hj : j = i
    · simp [hj, bump, pow_succ]
    · simp [bump, hj]
  simp_rw [h]
  rw [prod_mul_distrib, Fintype.prod_ite_eq', mul_assoc]

theorem radial_step (a : D → ℕ) (k : ℕ) :
    radialTerm a (k+1) = fun z => ∑ i, radialTerm (bump a i) k z := by
  funext z
  simp only [radialTerm, bump_kernel, ← sum_mul, ← mul_sum, pow_succ, radiusSq]
  ring

/-- Radial moments from the diagonal Gaussian integrals, without a surface measure. -/
theorem radial_moments (k : ℕ) (a : D → ℕ) :
    Integrable (radialTerm a k) ∧
    ∫ z, radialTerm a k z = (weight a : ℝ) *
      ((Fintype.card D + ∑ i, a i).ascFactorial k : ℝ) := by
  induction k generalizing a with
  | zero =>
    have h : radialTerm a 0 = fun z => (kernel a a z).re := by
      funext z; simp [radialTerm]
    rw [h]
    refine ⟨(kernel_integrable a a).re, ?_⟩
    have hr : ∫ z, (kernel a a z).re = (∫ z, kernel a a z).re :=
      integral_re (kernel_integrable a a)
    rw [hr, kernel_integral, ite_eq_left rfl, ← Complex.ofReal_natCast, Complex.ofReal_re,
      Nat.ascFactorial_zero, Nat.cast_one, mul_one]
  | succ k ih =>
    rw [radial_step]
    have hi (i : D) (_ : i ∈ univ) := (ih (bump a i)).1
    refine ⟨integrable_finsetSum _ hi, ?_⟩
    rw [integral_finsetSum _ hi]
    have h (i : D) := (ih (bump a i)).2
    simp_rw [h, bump_degree, bump_weight, ← Nat.add_assoc]
    rw [← sum_mul, ← Nat.cast_sum, ← sum_mul, sum_add_distrib, sum_const, card_univ,
      smul_eq_mul, mul_one, Nat.add_comm (∑ i, a i) (Fintype.card D)]
    have hs (n : ℕ) : n.ascFactorial (k+1) = n * (n+1).ascFactorial k :=
      Nat.ascFactorial_succ.trans (Nat.succ_ascFactorial n k).symm
    rw [hs]
    push_cast
    ring

theorem radius_moment (k : ℕ) :
    Integrable (fun z : D → ℂ => gauss z * radiusSq z ^ k) ∧
    ∫ z : D → ℂ, gauss z * radiusSq z ^ k = ((Fintype.card D).ascFactorial k : ℝ) := by
  have h : radialTerm (fun _ : D => 0) k = fun z => gauss z * radiusSq z ^ k := by
    funext z
    simp [radialTerm, diagonal_kernel]
  simpa [h, weight] using radial_moments k (fun _ : D => 0)

omit [DecidableEq D] in
theorem gauss_nonneg (z : D → ℂ) : 0 ≤ gauss z :=
  prod_nonneg fun _ _ => by unfold density; positivity

end PateAllOrders.Fock

end
