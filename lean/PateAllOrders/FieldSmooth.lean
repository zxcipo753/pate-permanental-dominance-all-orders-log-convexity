module

public import PateAllOrders.InverseRegularity
public import PateAllOrders.LogJacobian
public import PateAllOrders.HarmonicBound

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Matrix Resolvent
open scoped Matrix ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) {z : E → ℂ} [DecidableEq I] {a : ℝ}

theorem T_smooth (hz : z ∈ P.Ω) (a : ℝ) (i j : I) :
    ContDiffAt ℝ 1 (fun y => T (P.jac y) a i j) z := by
  simp only [T,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_apply,
    conjTranspose_apply,Complex.star_def]
  exact contDiffAt_const.add (contDiffAt_const.mul (ContDiffAt.sum fun l _ =>
    (P.jac_smooth hz i l).mul (smooth_conj (P.jac_smooth hz j l))))

theorem inv_smooth (hz : z ∈ P.Ω) (ha : 0 < a) (i j : I) :
    ContDiffAt ℝ 1 (fun y => (T (P.jac y) a)⁻¹ i j) z :=
  smooth_inverse (P.T_smooth hz a) (T_det _ ha) i j

theorem q_smooth (hz : z ∈ P.Ω) (ha : 0 < a) (i : I) :
    ContDiffAt ℝ 1 (fun y => q (P.jac y) a i) z := by
  simp only [q,mulVec,dotProduct,Pi.one_apply,mul_one]
  exact ContDiffAt.sum fun j _ => P.inv_smooth hz ha i j

theorem W_smooth (hz : z ∈ P.Ω) (ha : 0 < a) (l : E) :
    ContDiffAt ℝ 1 (fun y => W (P.jac y) a l) z := by
  simp only [W,mulVec,dotProduct,conjTranspose_apply,Complex.star_def]
  exact ContDiffAt.sum fun i _ =>
    (smooth_conj (P.jac_smooth hz i l)).mul (P.q_smooth hz ha i)

theorem h_smooth (hz : z ∈ P.Ω) (ha : 0 < a) (i : I) :
    ContDiffAt ℝ 1 (fun y => h (P.jac y) a i) z := by
  simp only [← field_eq,mulVec,dotProduct]
  exact ContDiffAt.sum fun l _ =>
    (P.jac_smooth hz i l).mul (P.W_smooth hz ha l)

theorem d_smooth (hz : z ∈ P.Ω) (ha : 0 < a) (i : I) :
    ContDiffAt ℝ 1 (fun y => H (P.jac y) a i i) z := by
  simp only [H,mul_apply,conjTranspose_apply,Complex.star_def]
  exact ContDiffAt.sum fun j _ =>
    (ContDiffAt.sum fun l _ =>
      (P.jac_smooth hz i l).mul (smooth_conj (P.jac_smooth hz j l))).mul
        (P.inv_smooth hz ha j i)

theorem W_L2 [Nonempty I] (ha : 0 < a) (l : E) :
    MemLp (fun z => W (P.jac z) a l) 2 P.μ := by
  refine MemLp.of_bound (P.meas_on fun z hz => (P.W_smooth hz ha l).continuousAt)
    (Real.sqrt (Fintype.card I / a)) ?_
  refine Eventually.of_forall fun z => Real.le_sqrt_of_sq_le ?_
  exact (single_le_sum (f := fun j => ‖W (P.jac z) a j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ l)).trans (field_bound _ ha)

end PateAllOrders.Tilt.Model

end
