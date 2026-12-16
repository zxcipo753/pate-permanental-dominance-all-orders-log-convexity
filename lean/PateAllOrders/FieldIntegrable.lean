module

public import PateAllOrders.FieldDerivative

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Matrix Resolvent
open scoped Matrix ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) {z : E → ℂ} [DecidableEq I] {a : ℝ}

theorem coord_le {J : Type} [Fintype J] (x : J → ℂ) (i : J) :
    ‖x i‖^2 ≤ radiusSq x :=
  single_le_sum (f := fun j => ‖x j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem inv_bound (A : Matrix I E ℂ) (ha : 0 < a) (i j : I) : ‖(T A a)⁻¹ i j‖ ≤ 1 := by
  let F := decompose A
  let x := (T A a)⁻¹ *ᵥ axis j
  have hx : radiusSq x ≤ radiusSq (axis j) := by
    rw [← F.parseval,← F.parseval (axis j)]
    apply sum_le_sum
    intro l _
    have hn := F.nn l
    unfold Frame.weight x
    rw [F.coord_inv ha,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_self (norm_nonneg _) (le_add_of_nonneg_right (by positivity))) _
  rw [radius_basis] at hx
  have ht := (coord_le x i).trans hx
  unfold x at ht
  rw [column] at ht
  nlinarith

variable [Nonempty I]

theorem h_bdd (ha : 0 < a) (i : I) :
    MemLp (fun y => h (P.jac y) a i) ⊤ P.μ := by
  refine MemLp.of_bound (P.meas_on fun z hz => (P.h_smooth hz ha i).continuousAt)
    (Real.sqrt (Fintype.card I / a^2)) ?_
  exact Eventually.of_forall fun y => Real.le_sqrt_of_sq_le
    ((coord_le _ i).trans (h_bound (P.jac y) ha))

theorem inv_bdd (ha : 0 < a) (i j : I) :
    MemLp (fun y => (T (P.jac y) a)⁻¹ i j) ⊤ P.μ :=
  MemLp.of_bound (P.meas_on fun _ hz => (P.inv_smooth hz ha i j).continuousAt) 1
    (Eventually.of_forall fun _ => inv_bound _ ha i j)

theorem dq_L2 (ha : 0 < a) (l : E) (i : I) :
    MemLp (fun y => P.dq a l y i) 2 P.μ := by
  have hh (j) : MemLp (fun y => h (P.jac y) a j * P.jac y j l) 2 P.μ :=
    (P.h_bdd ha j).fun_mul (P.jac_L2 j l)
  have hq : MemLp (fun y => (a:ℂ) * ∑ j, (T (P.jac y) a)⁻¹ i j *
      (h (P.jac y) a j * P.jac y j l)) 2 P.μ :=
    (memLp_finsetSum _ fun j _ => (P.inv_bdd ha i j).fun_mul (hh j)).const_mul _
  refine hq.ae_eq ?_
  filter_upwards [P.ae] with y hy
  rw [P.dq_solve hy ha]
  rfl

theorem dW_int (ha : 0 < a) (l : E) :
    Integrable (fun y => P.dW a l y l) P.μ := by
  have hi : Integrable (fun y => ∑ i, conj (P.jac y i l) * P.dq a l y i) P.μ :=
    integrable_finsetSum _ fun i _ => (P.jac_L2 i l).star.integrable_mul (P.dq_L2 ha l i)
  refine hi.congr ?_
  filter_upwards [P.ae] with y hy
  rw [P.dW_eq hy ha]
  rfl

end PateAllOrders.Tilt.Model

end
