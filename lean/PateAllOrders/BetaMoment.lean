module

public import PateAllOrders.BetaTest
public import PateAllOrders.BetaODE
public import PateAllOrders.ScalarModel

@[expose] public section

noncomputable section

namespace PateAllOrders

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Radial Real

namespace Tilt.Model

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) [Nonempty I] [Nonempty E]

theorem beta_stein (i : I) {w g : ℝ → ℝ} {C : ℝ} (hw : UnitBound w C)
    (hg : Integrable (fun z => g (P.u i z)) P.μ)
    (he : ∀ x, 0 < x → (x-P.p i-1)*transK w x+transH w x = g x) :
    (∫ z, P.cross i z * (P.u i z * transK w (P.u i z)) ∂P.μ) =
      ∫ z, g (P.u i z) ∂P.μ := by
  refine P.radial_first i (fun _ hx => contDiffAt_id.mul (hw.smoothK hx)) (P.testK i hw) hg ?_
  intro x hx
  convert (hasDerivAt_id' x).mul (hw.derivK hx) using 1
  · rfl
  simp only [id_eq]
  rw [← he x hx]
  field_simp
  ring

end Tilt.Model

namespace Radial

open PateAllOrders.Tilt
variable {s u : ℝ}

theorem beta_log (hs : 0 < s) (hu : 0 < u) :
    (u-s-1)*beta s u+ell s u = log u - deriv logGamma s := by
  obtain ⟨c,hc⟩ := beta_const hs
  let P := scalar hs
  have hi := ((P.log_L2 ()).integrable (by norm_num)).sub (integrable_const c)
  have he := P.beta_stein () (g := fun x => log x-c) (powBound hs) hi hc
  have hz (z : Unit → ℂ) : P.cross () z = 0 := scalar_cross hs z
  simp only [hz,zero_mul,integral_zero] at he
  rw [integral_sub ((P.log_L2 ()).integrable (by norm_num)) (integrable_const c),
    ← show (fun _ : Unit → ℂ => c*1) = (fun _ => c) by simp,integral_const_mul,
    P.mass,scalar_mean,eq_comm,sub_eq_zero] at he
  have h := mul_right_cancel₀ P.mass_pos.ne' he.symm
  rw [hc _ hu,h]

theorem shape_eq (hs : 0 < s) (hu : 0 < u) :
    (u-s-1)*shape s u+shapeH s u = iteratedDeriv 2 logGamma s - beta s u := by
  have he : (fun t => (u-t-1)*beta t u+ell t u) =ᶠ[𝓝 s] fun t => log u-deriv logGamma t :=
    by filter_upwards [lt_mem_nhds hs] with t ht using beta_log ht hu
  have hd := ((((hasDerivAt_id' s).const_sub u).sub_const 1).mul (beta_shape hs hu)).add
    (ell_shape hs hu)
  have hd' := (logGamma_analytic hs).deriv.differentiableAt.hasDerivAt.const_sub (log u)
  have ht := hd.unique (hd'.congr_of_eventuallyEq he)
  rw [iteratedDeriv_eq_iterate,Function.iterate_succ_apply,Function.iterate_one]
  linarith

end Radial

end PateAllOrders

end
