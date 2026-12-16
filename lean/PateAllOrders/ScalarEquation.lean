module

public import PateAllOrders.InverseTest
public import PateAllOrders.StochasticGap

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) [Nonempty I] [Nonempty E]
open Stoch

theorem scalar_equation (i : I) (hi : ∀ z, P.cross i z = 0) {b : ℝ} (hb : 0 < b) :
    1 = (P.p i + b) * P.totalU i b + b * P.squareMean i b := by
  let φ (x : ℝ) := x/(x+b)
  let g (x : ℝ) := 1 - (P.p i+b)*(1/(x+b)) - b*Stoch.test b x
  have h1 := P.invU_int i hb
  have h2 := P.bdd_int i (g := Stoch.test b)
    (by unfold Stoch.test; fun_prop) (fun _ => test_bound hb)
  have hg : Integrable (fun z => g (P.u i z)) P.μ :=
    ((integrable_const _).sub (h1.const_mul _)).sub (h2.const_mul _)
  have ht : MemLp (P.test i φ) 2 P.μ := by
    refine P.test_L2 i (C := 1) (by unfold φ; fun_prop) ?_
    intro x hx
    unfold φ
    rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    linarith
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt φ ((1-P.p i/x)*φ x-g x) x := by
    convert (hasDerivAt_id' x).div ((hasDerivAt_id' x).add_const b) (by positivity) using 1
    unfold φ g Stoch.test
    field_simp
    ring
  have he := P.radial_first i (by intro x hx; unfold φ; fun_prop (disch := positivity)) ht hg hd
  simp only [hi,zero_mul,integral_zero] at he
  have hn : (∫ z, g (P.u i z) ∂P.ν) = 0 := by rw [P.integralν,← he,zero_div]
  change (∫ z, 1 - (P.p i+b)*P.invU i b z - b*Stoch.test b (P.u i z) ∂P.ν) = 0 at hn
  have hi' : Integrable (fun z => 1 - (P.p i+b)*P.invU i b z) P.ν :=
    (integrable_const _).sub ((P.intν h1).const_mul _)
  rw [integral_sub hi'
    ((P.intν h2).const_mul _),integral_sub (integrable_const _) ((P.intν h1).const_mul _),
    integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul] at hn
  unfold totalU squareMean
  linarith

omit [Nonempty I] [Nonempty E] in
theorem reference_equation {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    1 = (s+b)*(scalar hs).totalU () b + b*mean s b := by
  rw [← squareMean_scalar hs hb]
  exact (scalar hs).scalar_equation () (scalar_cross hs) hb

omit [Nonempty I] [Nonempty E] in
theorem reference_deriv {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    HasDerivAt ((scalar hs).totalU ()) (-mean s b) b := by
  rw [← squareMean_scalar hs hb]
  exact (scalar hs).totalU_deriv () hb

end PateAllOrders.Tilt.Model

end
