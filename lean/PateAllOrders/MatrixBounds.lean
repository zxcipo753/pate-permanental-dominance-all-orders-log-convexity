module

public import PateAllOrders.MatrixSpectrum

@[expose] public section

noncomputable section

namespace PateAllOrders.Resolvent

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Matrix PateAllOrders.Tilt
open scoped Matrix ComplexOrder ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (A : Matrix I E ℂ) {a : ℝ}

theorem k_bound (ha : 0 < a) : 0 ≤ k A a ∧ k A a ≤ Fintype.card I / a := by
  let F := decompose A
  rw [F.k_eq ha]
  have hw (j) : 0 ≤ F.weight 1 j := sq_nonneg _
  refine ⟨sum_nonneg fun j _ => mul_nonneg (hw j) (kernel_nn ha (F.nn j)),?_⟩
  calc
    _ ≤ ∑ j, F.weight 1 j * (1/a) := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (kernel_le ha (F.nn j)) (hw j)
    _ = _ := by rw [← sum_mul,F.parseval,radius_one,mul_one_div]

theorem h_bound (ha : 0 < a) : radiusSq (h A a) ≤ Fintype.card I / a^2 := by
  let F := decompose A
  rw [F.square_eq ha]
  calc
    _ ≤ ∑ j, F.weight 1 j * (1/a)^2 := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (kernel_nn ha (F.nn j)) (kernel_le ha (F.nn j)) _) (sq_nonneg _)
    _ = _ := by rw [← sum_mul,F.parseval,radius_one,div_pow,one_pow,mul_one_div]

theorem field_bound (ha : 0 < a) : radiusSq (W A a) ≤ Fintype.card I / a := by
  rw [field_sq A ha]
  exact (sub_le_self _ (mul_nonneg ha.le (by unfold radiusSq; positivity))).trans (k_bound A ha).2

theorem k_deriv (ha : 0 < a) : HasDerivAt (k A) (-radiusSq (h A a)) a := by
  let F := decompose A
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun j t => F.weight 1 j * kernel t (F.L j))
    (A' := fun j => F.weight 1 j * (-(kernel a (F.L j))^2))
    fun j _ => (kernel_deriv ha (F.nn j)).const_mul (F.weight 1 j)
  simp only [mul_neg,Finset.sum_neg_distrib,← F.square_eq ha] at hd
  apply hd.congr_of_eventuallyEq
  exact (eventually_gt_nhds ha).mono fun _ hv => F.k_eq hv

theorem diag_real (ha : 0 < a) (i : I) : H A a i i = (d A a i : ℂ) := by
  rw [d,(decompose A).diag_eq ha,Complex.ofReal_re]

theorem diag_bound (ha : 0 < a) (i : I) :
    0 ≤ d A a i ∧ d A a i ≤ 1/a := by
  let F := decompose A
  rw [F.d_eq ha]
  have hw (j) : 0 ≤ F.weight (axis i) j := sq_nonneg _
  refine ⟨sum_nonneg fun j _ => mul_nonneg (hw j) (kernel_nn ha (F.nn j)),?_⟩
  calc
    _ ≤ ∑ j, F.weight (axis i) j * (1/a) := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (kernel_le ha (F.nn j)) (hw j)
    _ = _ := by rw [← sum_mul,F.parseval,radius_basis,one_mul]

end PateAllOrders.Resolvent

end
