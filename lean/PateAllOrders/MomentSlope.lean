module

public import PateAllOrders.RayScale
public import PateAllOrders.TiltProbability

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)
open ProbabilityTheory Real

theorem value_ne {z : E → ℂ} (hz : z ∈ P.Ω) : value P.v z ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => hz i

theorem Y_sum {z : E → ℂ} (hz : z ∈ P.Ω) :
    Y P.v z = rayY P.v (fun _ => 1) z := by
  change log (‖∏ i, herm (P.v i) z‖^2) = _
  rw [norm_prod,← prod_pow,log_prod (fun i _ => pow_ne_zero _ (norm_ne_zero_iff.mpr (hz i)))]
  simp only [rayY,one_mul]

variable [Nonempty I] [Nonempty E]

theorem Y_int : Integrable (Y P.v) P.ν :=
  P.intν (((P.L2_Y (fun _ => 1)).integrable (by norm_num)).congr
    (P.ae.mono fun _ hz => (P.Y_sum hz).symm))

variable {s : ℝ} (hs : 0 < s) (he : ∀ i, P.p i = s)

omit [Nonempty I] [Nonempty E] in
include he in
theorem weight_const : P.w = fun z => gauss z * ‖value P.v z‖^(2*s) := by
  rw [w,show P.p = fun _ => s from funext he]
  exact funext (mixed_const P.v s)

include he hs in
theorem moment_slope :
    deriv (logMoment P.v) s = (∫ z, Y P.v z ∂P.ν) - Fintype.card I * deriv logGamma s := by
  have hi := interior_Y P.v P.gram P.pd hs
  have hL : logMoment P.v =ᶠ[𝓝 s] fun t =>
      cgf (Y P.v) (law E) t - (Fintype.card I:ℝ)*logGamma t := by
    filter_upwards [lt_mem_nhds hs] with t ht
    exact logMoment_eq P.v P.gram P.pd (le_of_lt ht)
  have hd := (analyticAt_cgf hi).differentiableAt.hasDerivAt.fun_sub
    ((logGamma_analytic hs).differentiableAt.hasDerivAt.const_mul (Fintype.card I:ℝ))
  rw [hL.deriv_eq,hd.deriv,deriv_cgf hi,law_integral,mgf_mass P.v P.gram P.pd,
    P.integralν,P.integral]
  have hm : Fock.mass P.v 0 s = mixedMass P.v P.p := by
    rw [mass_zero_weight]
    exact integral_congr_ae (Eventually.of_forall fun z => congrFun (P.weight_const he).symm z)
  rw [hm]
  congr 2
  apply integral_congr_ae
  filter_upwards [P.full] with z hz
  have hy : rayY P.v P.p z = s * Y P.v z := by
    rw [P.Y_sum hz]
    simp only [rayY,he,one_mul,mul_sum]
  rw [P.mixed_exp hz,hy,smul_eq_mul]
  ring

end PateAllOrders.Tilt.Model

end
