module

public import PateAllOrders.SpectralLog
public import PateAllOrders.MatrixExpectation

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Matrix Resolvent
open scoped Matrix ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) {z : E → ℂ} [DecidableEq I] {a : ℝ}

omit [DecidableEq I] in
theorem gram_joint (i j : I) :
    Measurable (fun y : (E → ℂ) × ℝ => (P.jac y.1 * (P.jac y.1)ᴴ) i j) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def]
  exact Finset.measurable_sum _ fun l _ => ((P.jac_meas i l).comp measurable_fst).mul
    (Complex.continuous_conj.measurable.comp ((P.jac_meas j l).comp measurable_fst))

theorem inv_joint (i j : I) :
    Measurable (fun y : (E → ℂ) × ℝ => (T (P.jac y.1) y.2)⁻¹ i j) := by
  apply meas_inverse
  intro k l
  simp only [T,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact measurable_const.add ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul
    (P.gram_joint k l))

theorem H_joint (i j : I) :
    Measurable (fun y : (E → ℂ) × ℝ => H (P.jac y.1) y.2 i j) := by
  change Measurable (fun y : (E → ℂ) × ℝ =>
    ∑ l, (P.jac y.1 * (P.jac y.1)ᴴ) i l * (T (P.jac y.1) y.2)⁻¹ l j)
  exact Finset.measurable_sum _ fun l _ => (P.gram_joint i l).mul (P.inv_joint l j)

def joint (z : E → ℂ) (a : ℝ) := centeredK (P.jac z) a

theorem joint_meas : Measurable (Function.uncurry P.joint) := by
  have hm (i : I) : Measurable (fun y : (E → ℂ) × ℝ => h (P.jac y.1) y.2 i) := by
    simp only [h,mulVec,dotProduct,Pi.one_apply,mul_one]
    exact Finset.measurable_sum _ fun j _ => P.H_joint i j
  change Measurable (fun y : (E → ℂ) × ℝ => centeredK (P.jac y.1) y.2)
  simp only [centeredK,k_sum]
  exact (Finset.measurable_sum _ fun i _ => Complex.continuous_re.measurable.comp
    (hm i)).sub (by fun_prop)

theorem joint_int [Nonempty I] [Nonempty E] :
    Integrable (Function.uncurry P.joint) (P.ν.prod (volume.restrict (Set.Ioi 0))) := by
  have hm : AEStronglyMeasurable (Function.uncurry P.joint)
      (P.ν.prod (volume.restrict (Set.Ioi 0))) := P.joint_meas.aestronglyMeasurable
  refine (integrable_prod_iff hm).mpr
    ⟨P.aeν.mono fun z hz => (absolute_log (P.jac_self hz)).1,?_⟩
  have hr : Integrable radiusSq P.μ := by simpa only [pow_one] using! P.radius_int 1
  have hi := (P.intν ((integrable_finsetSum univ fun i _ => P.int_u_inv i).add hr)).const_mul
    (Fintype.card I:ℝ)
  refine hi.mono' hm.norm.integral_prod_right' ?_
  filter_upwards [P.aeν] with z hz
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [Function.uncurry,joint,Pi.add_apply,P.jac_diag] using!
    (absolute_log (P.jac_self hz)).2

end PateAllOrders.Tilt.Model

end
