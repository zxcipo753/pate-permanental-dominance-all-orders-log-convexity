module

public import PateAllOrders.InverseTest
public import PateAllOrders.KernelLog
public import PateAllOrders.BetaTest

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) (i : I)
open Real Set Resolvent

def centeredU (z : E → ℂ) (a : ℝ) := P.invU i a z - 1/(1+a)

variable [Nonempty I] [Nonempty E]

theorem centeredU_int :
    Integrable (Function.uncurry (P.centeredU i)) (P.ν.prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hm : Measurable (Function.uncurry (P.centeredU i)) := by
    change Measurable (fun y : (E → ℂ) × ℝ => 1/(P.u i y.1 + y.2) - 1/(1+y.2))
    exact (measurable_const.div (((P.u_meas i).comp measurable_fst).add measurable_snd)).sub
      (by fun_prop)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨P.aeν.mono fun _ hz => (inverse_integral (P.u_pos hz i)).1,?_⟩
  refine (P.intν ((P.log_L2 i).integrable (by norm_num))).norm.congr ?_
  filter_upwards [P.aeν] with z hz
  exact (inverse_integral (P.u_pos hz i)).2.2.symm

omit [Nonempty E] in
theorem centeredU_eq :
    (fun a => ∫ z, P.centeredU i z a ∂P.ν) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      fun a => P.totalU i a - 1/(1+a) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  rw [show (fun z => P.centeredU i z a) = fun z => P.invU i a z - 1/(1+a) from rfl,
    integral_sub (P.intν (P.invU_int i ha)) (integrable_const _),
    integral_const,probReal_univ,one_smul,totalU]

theorem average_inverse :
    IntegrableOn (fun a => P.totalU i a - 1/(1+a)) (Ioi (0:ℝ)) ∧
    (∫ a in Ioi (0:ℝ), P.totalU i a - 1/(1+a)) = -(∫ z, log (P.u i z) ∂P.ν) := by
  have h := P.centeredU_int i
  refine ⟨h.integral_prod_right.congr (P.centeredU_eq i),?_⟩
  rw [← integral_congr_ae (P.centeredU_eq i),← integral_integral_swap h,← integral_neg]
  exact integral_congr_ae (P.aeν.mono fun _ hz => (inverse_integral (P.u_pos hz i)).2.1)

theorem reference_log {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun a => (scalar hs).totalU () a - 1/(1+a)) (Ioi (0:ℝ)) ∧
    (∫ a in Ioi (0:ℝ), (scalar hs).totalU () a - 1/(1+a)) = -deriv logGamma s := by
  obtain ⟨hi,he⟩ := (scalar hs).average_inverse ()
  rw [integralν,scalar_mean,mul_div_cancel_right₀ _ (scalar hs).mass_pos.ne'] at he
  exact ⟨hi,he⟩

end PateAllOrders.Tilt.Model

end
