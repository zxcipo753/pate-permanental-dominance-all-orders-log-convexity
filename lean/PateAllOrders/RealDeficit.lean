module

public import PateAllOrders.TiltRadial

@[expose] public section

noncomputable section

namespace PateAllOrders

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock

namespace Tilt.Model

variable {I E : Type} [Fintype I] [Fintype E] [Nonempty I] [Nonempty E] (P : Model I E)

theorem deficit_eq (i : I) :
    (∫ z, P.cross i z ∂P.μ) = mixedMass P.v P.p * deficit P.M P.v P.p i := by
  let g (x : ℝ) := 1 - P.p i / x
  have hg : Integrable (fun z => g (P.u i z)) P.μ := by
    simp only [g,div_eq_mul_inv]
    exact (integrable_const _).sub ((P.int_u_inv i).const_mul _)
  have he := P.radial_first i (φ := fun _ => 1)
    (fun _ _ => contDiffAt_const) (P.test_L2 i measurable_const
      (C := 1) (fun _ _ => by simp)) hg
    (fun x _ => by simpa only [g,mul_one,sub_self] using hasDerivAt_const x (1:ℝ))
  simp only [mul_one,g,div_eq_mul_inv] at he
  rw [integral_sub (integrable_const _) ((P.int_u_inv i).const_mul _),
    integral_const_mul,P.mass,P.integral (fun z => (P.u i z)⁻¹)] at he
  simp only [smul_eq_mul,u_eq,w] at he
  rw [he,deficit]
  have hc := P.mass_pos
  rw [mul_sub,mul_one,mul_left_comm _ (P.p i),mul_div_cancel₀ _ hc.ne']
  simp only [inverseDensity,div_eq_mul_inv]

theorem deficit_sign (i : I) : 0 ≤ deficit P.M P.v P.p i ∧
    (0 < deficit P.M P.v P.p i ↔ P.partner i) := by
  have ht := P.radial_strict i (φ := fun _ => 1) measurable_const
    (by simpa using P.cross_int i) (Eventually.of_forall fun _ => zero_lt_one)
  simp only [mul_one,P.deficit_eq] at ht
  rw [mul_pos_iff_of_pos_left P.mass_pos] at ht
  exact ⟨nonneg_of_mul_nonneg_right ht.1 P.mass_pos,ht.2⟩

end Tilt.Model

namespace Fock

variable {I E : Type} [Fintype I] [Fintype E] [Nonempty I] [Nonempty E]
    {M : Matrix I I ℂ} (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (hd : PositiveDiag M) (p : I → ℝ) (hp : ∀ i, 0 < p i)

include hv hd hp in
theorem deficit_real (i : I) : 0 ≤ deficit M v p i ∧
    (0 < deficit M v p i ↔ ∃ j, i ≠ j ∧ M i j ≠ 0) :=
  (Tilt.Model.mk M v hv hd p hp).deficit_sign i

end Fock

end PateAllOrders

end
