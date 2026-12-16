module

public import PateAllOrders.MatrixPencil

@[expose] public section

noncomputable section

namespace PateAllOrders.Resolvent

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Matrix
variable {I V : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {z : V} {F : V → Matrix I I ℂ}

omit [Fintype I] in
theorem smooth_product (s : Finset I) {f : I → V → ℂ}
    (hf : ∀ i, ContDiffAt ℝ 1 (f i) z) :
    ContDiffAt ℝ 1 (fun x => ∏ i ∈ s, f i x) z := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact contDiffAt_const
  | @insert a t ha ih =>
    simp only [prod_insert ha]
    exact (hf a).mul ih

theorem smooth_det (hF : ∀ i j, ContDiffAt ℝ 1 (fun y => F y i j) z) :
    ContDiffAt ℝ 1 (fun y => (F y).det) z := by
  simp only [det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (smooth_product _ fun i => hF (σ i) i)

theorem smooth_inverse (hF : ∀ i j, ContDiffAt ℝ 1 (fun y => F y i j) z)
    (hu : IsUnit (F z).det) (i j : I) :
    ContDiffAt ℝ 1 (fun y => (F y)⁻¹ i j) z := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,adjugate_apply]
  refine ((smooth_det hF).inv hu.ne_zero).mul (smooth_det ?_)
  intro m n
  by_cases h : m = j
  · subst m
    simp only [updateRow_self]
    exact contDiffAt_const
  simp only [updateRow_ne h]
  exact hF m n

variable {X : Type} [MeasurableSpace X] {G : X → Matrix I I ℂ}

theorem meas_det (hg : ∀ i j, Measurable (fun y => G y i j)) :
    Measurable (fun y => (G y).det) := by
  simp only [det_apply']
  exact Finset.measurable_sum _ fun σ _ => measurable_const.mul
    (Finset.measurable_prod _ fun i _ => hg (σ i) i)

theorem meas_inverse (hg : ∀ i j, Measurable (fun y => G y i j)) (i j : I) :
    Measurable (fun y => (G y)⁻¹ i j) := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,adjugate_apply]
  refine (meas_det hg).inv.mul (meas_det ?_)
  intro m n
  by_cases h : m = j
  · subst m
    simp only [updateRow_self]
    exact measurable_const
  simp only [updateRow_ne h]
  exact hg m n

end PateAllOrders.Resolvent

end
