module

public import PateAllOrders.ReferenceLog
public import PateAllOrders.MatrixODE
public import PateAllOrders.JointKernel

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Matrix Resolvent
open scoped Matrix ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) [DecidableEq I] {a : ℝ} [Nonempty I]
variable {s : ℝ} (hs : 0 < s)
open Set

def centeredMean (a : ℝ) := P.K a - Fintype.card I * (1/(1+a))

theorem center_eq :
    (fun a => ∫ z, P.joint z a ∂P.ν) =ᵐ[volume.restrict (Ioi (0:ℝ))] P.centeredMean := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  simp only [joint,centeredK,integral_sub (P.k_int ha) (integrable_const _),
    integral_const,probReal_univ,one_smul,centeredMean,K]

variable [Nonempty E]

theorem log_int : Integrable (fun z => logForm (P.jac z)) P.ν :=
  P.joint_int.integral_prod_left

theorem center_int : IntegrableOn P.centeredMean (Ioi 0) :=
  P.joint_int.integral_prod_right.congr P.center_eq

theorem center_log :
    (∫ a in Ioi (0:ℝ), P.centeredMean a) = ∫ z, logForm (P.jac z) ∂P.ν := by
  rw [← integral_congr_ae P.center_eq,← integral_integral_swap P.joint_int]
  rfl

theorem difference_log :
    IntegrableOn (P.difference hs) (Ioi 0) ∧
    (∫ a in Ioi (0:ℝ), P.difference hs a) =
      (∫ z, logForm (P.jac z) ∂P.ν) + Fintype.card I * deriv logGamma s := by
  have he : P.difference hs = fun a =>
      P.centeredMean a - Fintype.card I * ((scalar hs).totalU () a - 1/(1+a)) := by
    funext a
    unfold difference centeredMean
    ring
  obtain ⟨hi,ht⟩ := reference_log hs
  rw [he]
  refine ⟨P.center_int.sub (hi.const_mul _),?_⟩
  rw [integral_sub P.center_int (hi.const_mul _),integral_const_mul,P.center_log,ht,
    mul_neg,sub_neg_eq_add]

include hs in
theorem log_slope (he : ∀ i, P.p i = s) :
    1/2 * Real.exp (-4) * (4:ℝ)^(-2*s) * (∫ b in (1:ℝ)..2, P.gap s b) ≤
      (∫ z, logForm (P.jac z) ∂P.ν) + Fintype.card I * deriv logGamma s := by
  obtain ⟨hi,ht⟩ := P.difference_log hs
  exact (P.difference_slope hs he hi).trans_eq ht

end PateAllOrders.Tilt.Model

end
