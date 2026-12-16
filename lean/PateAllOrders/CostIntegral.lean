module

public import PateAllOrders.CostLimit
public import PateAllOrders.TiltRadial

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) (i : I)

open Radial

theorem u_meas : Measurable (P.u i) := by unfold u X herm dotProduct; fun_prop

theorem test_meas {g : ℝ → ℝ} (hm : Measurable g) : Measurable (P.test i g) :=
  (show Measurable (fun z => (P.X i z)⁻¹) by unfold X herm dotProduct; fun_prop).mul
    (Complex.continuous_ofReal.measurable.comp (hm.comp (P.u_meas i)))

variable [Nonempty I] [Nonempty E]

theorem test_linear {g : ℝ → ℝ} {C D : ℝ} (hm : Measurable g)
    (hb : ∀ x, 0 < x → ‖g x‖ ≤ C*x+D) : MemLp (P.test i g) 2 P.μ := by
  refine (((P.L2_X i).norm.const_mul C).add ((P.L2_inv i).norm.const_mul D)).mono
    (P.test_meas i hm).aestronglyMeasurable ?_
  filter_upwards [P.ae] with z hz
  have hx := norm_pos_iff.mpr (P.X_ne hz i)
  simp only [test,Pi.add_apply,norm_mul,norm_inv,Complex.norm_real]
  refine (mul_le_mul_of_nonneg_left (hb _ (P.u_pos hz i)) (by positivity :
    0 ≤ ‖P.X i z‖⁻¹)).trans ?_
  refine le_trans (le_of_eq ?_) (le_abs_self _)
  unfold u
  field_simp

theorem linear_integrable (C D : ℝ) :
    Integrable (fun z => ‖P.cross i z‖ * (C*P.u i z+D)) P.μ := by
  have ht := P.test_linear i (g := id) (C := 1) (D := 0) measurable_id
    (fun x hx => by simp [Real.norm_of_nonneg hx.le])
  have hi := (((P.test_cross_int i ht).norm.mul_const C).add ((P.cross_int i).norm.mul_const D))
  refine hi.congr ?_
  refine Eventually.of_forall fun z => ?_
  have hx : 0 ≤ P.u i z := sq_nonneg _
  rw [Pi.add_apply,id_eq,norm_mul,Real.norm_of_nonneg hx]
  ring

theorem cost_measurable (d s : ℝ) :
    Measurable (smoothCost d s) ∧ Measurable (smoothFee d s) := by
  have hr := (ramp_smooth d (n := 1)).continuous.measurable
  have hg := (expNegInvGlue.contDiff (n := 1)).continuous.measurable
  have ha := aval_meas s
  have hb := bval_meas s
  unfold smoothFee smoothCost cap capD capR rampD baseD baseCost hinge
  constructor <;> fun_prop

theorem fee_identity {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    (∫ z, ‖P.score i z‖^2 * smoothCost d (P.p i) (P.u i z) ∂P.μ) =
      ∫ z, P.cross i z * smoothFee d (P.p i) (P.u i z) ∂P.μ := by
  have hs := P.pos i
  obtain ⟨hc,hf⟩ := cost_measurable d (P.p i)
  exact P.radial_second i (fun x hx => (base_smooth hs hx).add (cap_smooth hs hd x))
    hc (fun _ hx => (smooth_bounds hs hd hd' hx).1)
    (P.test_linear i hf (fun _ hx => (smooth_bounds hs hd hd' hx).2))
    (fun _ hx => smoothCost_deriv hs hd hx)

end PateAllOrders.Tilt.Model

end
