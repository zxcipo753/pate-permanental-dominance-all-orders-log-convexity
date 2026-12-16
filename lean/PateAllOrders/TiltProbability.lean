module

public import PateAllOrders.ScalarModel
public import PateAllOrders.CostIntegral

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)

-- Use the normalized law for resolvent averages. The form estimates
-- use the original finite measure with its mass left explicit.
def ν := ENNReal.ofReal (mixedMass P.v P.p)⁻¹ • P.μ

theorem aeν : ∀ᵐ z ∂P.ν, z ∈ P.Ω := Measure.ae_smul_measure P.ae _

theorem intν {V : Type} [NormedAddCommGroup V] {f : (E → ℂ) → V}
    (h : Integrable f P.μ) : Integrable f P.ν :=
  h.smul_measure ENNReal.ofReal_ne_top

variable [Nonempty I]

theorem integralν (f : (E → ℂ) → ℝ) :
    (∫ z, f z ∂P.ν) = (∫ z, f z ∂P.μ) / mixedMass P.v P.p := by
  rw [ν,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr P.mass_pos.le),
    smul_eq_mul,div_eq_inv_mul]

instance prob : IsProbabilityMeasure P.ν := by
  have h := P.integralν (fun _ => 1)
  rw [P.mass,div_self P.mass_pos.ne',integral_const,smul_eq_mul,mul_one,Measure.real] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

theorem ν_sign {f : (E → ℂ) → ℝ} {p : Prop}
    (h : (0 ≤ ∫ z, f z ∂P.μ) ∧ ((0 < ∫ z, f z ∂P.μ) ↔ p)) :
    (0 ≤ ∫ z, f z ∂P.ν) ∧ ((0 < ∫ z, f z ∂P.ν) ↔ p) := by
  rw [P.integralν,lt_div_iff₀ P.mass_pos,zero_mul]
  exact ⟨div_nonneg h.1 P.mass_pos.le,h.2⟩

theorem squareν (i : I) (b : ℝ) :
    (∫ z, 1/(P.u i z + b)^2 ∂P.ν) =
      (∫ z, P.w z / (‖herm (P.v i) z‖^2/(P.M i i).re + b)^2) / mixedMass P.v P.p := by
  rw [P.integralν,P.integral]
  simp only [P.u_eq,smul_eq_mul,mul_one_div]

theorem bdd_int {g : ℝ → ℝ} {C : ℝ} (i : I) (hm : Measurable g)
    (hb : ∀ x, 0 < x → ‖g x‖ ≤ C) : Integrable (fun z => g (P.u i z)) P.μ :=
  (integrable_const C).mono' (hm.comp (P.u_meas i)).aestronglyMeasurable
    (P.ae.mono fun _ hz => hb _ (P.u_pos hz i))

end PateAllOrders.Tilt.Model

end
