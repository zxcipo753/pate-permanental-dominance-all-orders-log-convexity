module

public import PateAllOrders.TiltProbability
public import PateAllOrders.RealDeficit

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) (i : I)

def r (z : E → ℂ) := P.X i z * P.score i z

theorem r_real {z : E → ℂ} (hz : z ∈ P.Ω) :
    (P.r i z).re = P.cross i z * P.u i z := by
  rw [P.cross_eq i hz,div_mul_cancel₀ _ (P.u_pos hz i).ne',flow,P.drop_score]
  rfl

theorem r_sq (z : E → ℂ) : ‖P.r i z‖^2 = ‖P.score i z‖^2 * P.u i z := by
  rw [r,norm_mul,mul_pow,u,mul_comm]

variable [Nonempty I]

theorem restore_mass : ENNReal.ofReal (mixedMass P.v P.p) • P.ν = P.μ := by
  rw [ν,smul_smul,← ENNReal.ofReal_mul P.mass_pos.le,mul_inv_cancel₀ P.mass_pos.ne',
    ENNReal.ofReal_one,one_smul]

theorem ae_original {p : (E → ℂ) → Prop} (h : ∀ᵐ z ∂P.ν, p z) : ∀ᵐ z ∂P.μ, p z := by
  rw [← P.restore_mass]
  exact Measure.ae_smul_measure h _

variable [Nonempty E]

theorem circular_sign {φ : ℝ → ℝ} (hm : Measurable φ)
    (hp : ∀ᵐ z ∂P.ν, 0 ≤ φ (P.u i z))
    (hi : Integrable (fun z => ‖P.r i z‖ * φ (P.u i z)) P.ν) :
    (0 ≤ ∫ z, (P.r i z).re * φ (P.u i z) ∂P.ν) ∧
    ((∀ᵐ z ∂P.ν, 0 < φ (P.u i z)) →
      ((0 < ∫ z, (P.r i z).re * φ (P.u i z) ∂P.ν) ↔ P.partner i)) := by
  let f (x : ℝ) := x * φ x
  have hr : Measurable (P.r i) := by
    unfold r score X herm dotProduct
    fun_prop
  have hj : Integrable (fun z => (P.r i z).re * φ (P.u i z)) P.ν := by
    refine hi.mono ((hr.re.mul (hm.comp (P.u_meas i))).aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul,norm_mul,norm_norm,Real.norm_eq_abs (P.r i z).re]
    exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _)
  have he : (fun z => (P.r i z).re * φ (P.u i z)) =ᵐ[P.μ]
      fun z => P.cross i z * f (P.u i z) := by
    filter_upwards [P.ae] with z hz
    rw [P.r_real i hz,mul_assoc]
  have hj' := hj.smul_measure (ENNReal.ofReal_ne_top (r := mixedMass P.v P.p))
  rw [P.restore_mass] at hj'
  have ht := P.radial_sign i (measurable_id.mul hm) (hj'.congr he)
    (by filter_upwards [P.ae,P.ae_original hp] with z hz hh
        exact mul_nonneg (P.u_pos hz i).le hh)
  rw [P.integralν,integral_congr_ae he]
  refine ⟨div_nonneg ht.1 P.mass_pos.le,fun h => ?_⟩
  rw [lt_div_iff₀ P.mass_pos,zero_mul]
  apply ht.2
  filter_upwards [P.ae,P.ae_original h] with z hz hh
  exact mul_pos (P.u_pos hz i) hh

theorem circular_deficit :
    (∫ z, (P.r i z).re / P.u i z ∂P.ν) = deficit P.M P.v P.p i := by
  rw [P.integralν]
  have he : (fun z => (P.r i z).re / P.u i z) =ᵐ[P.μ] P.cross i := by
    filter_upwards [P.ae] with z hz
    rw [P.r_real i hz,mul_div_cancel_right₀ _ (P.u_pos hz i).ne']
  rw [integral_congr_ae he,P.deficit_eq,mul_div_cancel_left₀ _ P.mass_pos.ne']

end PateAllOrders.Tilt.Model

end
