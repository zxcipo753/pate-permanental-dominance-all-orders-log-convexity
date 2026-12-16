module

public import PateAllOrders.OmitFactor
public import PateAllOrders.FlowSign

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) (i : I)

theorem cross_int [Nonempty I] : Integrable (P.cross i) P.μ :=
  ((P.L2_A i).integrable_mul (P.L2_score i)).re

theorem same_ae {p : (E → ℂ) → Prop} (hp : ∀ᵐ z ∂P.μ, p z) :
    ∀ᵐ z ∂(P.drop i).μ, p z :=
  (withDensity_absolutelyContinuous _ _).ae_le (P.volume_ac.ae_le hp)

variable [Nonempty E]

-- Removing a factor converts the signed radial functional into a positive one.
theorem radial_sign {φ : ℝ → ℝ} (hm : Measurable φ)
    (hi : Integrable (fun z => P.cross i z * φ (P.u i z)) P.μ)
    (hp : ∀ᵐ z ∂P.μ, 0 ≤ φ (P.u i z)) :
    (0 ≤ ∫ z, P.cross i z * φ (P.u i z) ∂P.μ) ∧
    ((∀ᵐ z ∂P.μ, 0 < φ (P.u i z)) →
      ((0 < ∫ z, P.cross i z * φ (P.u i z) ∂P.μ) ↔ P.partner i)) := by
  by_cases hn : P.partner i
  · let Q := P.drop i
    let h := P.n i
    let g (u : ℝ) := u ^ P.p i / u * φ u
    have hj := P.drop_partner i hn
    let ne : Nonempty {j : I // j ≠ i} := hj.nonempty
    have hg : Measurable g := by unfold g; fun_prop
    have hc := Real.rpow_pos_of_pos (P.pd i) (P.p i)
    have hi' : Integrable (fun z => Q.flow h z * g (rad h z)) Q.μ := by
      rw [Q.integrable,← integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne')]
      rw [P.integrable] at hi
      exact hi.congr (P.transfer i φ)
    have hu : herm h h = 1 := P.unit i
    have hp' : ∀ᵐ z ∂Q.μ, 0 ≤ g (rad h z) := by
      filter_upwards [P.same_ae i hp,P.same_ae i P.ae] with z hz ha
      have ht := P.u_pos ha i
      exact mul_nonneg (div_nonneg (Real.rpow_nonneg ht.le _) ht.le) hz
    have he : (∫ z, P.cross i z * φ (P.u i z) ∂P.μ) =
        (P.M i i).re ^ P.p i * ∫ z, Q.flow h z * g (rad h z) ∂Q.μ := by
      rw [P.integral,Q.integral,integral_congr_ae (P.transfer i φ),integral_const_mul]
      rfl
    rw [he]
    refine ⟨mul_nonneg hc.le ((Q.flow_positive h hu).extend (Q.meas_flow _) (Q.flow_int _)
      (by unfold rad herm dotProduct; fun_prop) hg hp' hi'),fun hs =>
      ⟨fun _ => hn,fun _ => mul_pos hc (Q.flow_test h hu hj hg ?_ hi')⟩⟩
    filter_upwards [P.same_ae i hs,P.same_ae i P.ae] with z hz ha
    have ht := P.u_pos ha i
    exact mul_pos (div_pos (Real.rpow_pos_of_pos ht _) ht) hz
  · simp [cross,P.no_score i hn,hn]

theorem radial_strict {φ : ℝ → ℝ} (hm : Measurable φ)
    (hi : Integrable (fun z => P.cross i z * φ (P.u i z)) P.μ)
    (hp : ∀ᵐ z ∂P.μ, 0 < φ (P.u i z)) :
    (0 ≤ ∫ z, P.cross i z * φ (P.u i z) ∂P.μ) ∧
    ((0 < ∫ z, P.cross i z * φ (P.u i z) ∂P.μ) ↔ P.partner i) :=
  let H := P.radial_sign i hm hi (hp.mono fun _ h => h.le)
  ⟨H.1,H.2 hp⟩

end PateAllOrders.Tilt.Model

end
