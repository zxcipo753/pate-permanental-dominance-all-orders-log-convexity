module

public import Mathlib

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt

open Finset MeasureTheory Filter
open scoped Classical Topology Real

variable {D : Type} [MeasurableSpace D] {μ : Measure D} {b u : D → ℝ}

def TestsPositive (μ : Measure D) (b u : D → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
    0 ≤ ∫ z, b z * g (u z) ∂μ

theorem TestsPositive.extend (ht : TestsPositive μ b u) (hb : Measurable b)
    (hi : Integrable b μ) (hu : Measurable u) {φ : ℝ → ℝ}
    (hm : Measurable φ) (hp : ∀ᵐ z ∂μ, 0 ≤ φ (u z))
    (hj : Integrable (fun z => b z * φ (u z)) μ) :
    0 ≤ ∫ z, b z * φ (u z) ∂μ := by
  let ν := μ.withDensity fun z => ENNReal.ofReal |b z|
  have hf := hb.abs.ennreal_ofReal
  have hf' : ∀ᵐ z ∂μ, ENNReal.ofReal |b z| < ⊤ := Eventually.of_forall fun _ =>
    ENNReal.ofReal_lt_top
  let hν : IsFiniteMeasure ν := isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable hi.abs.aestronglyMeasurable
      (Eventually.of_forall fun _ => abs_nonneg _)).mpr hi.abs)
  have hφ : Integrable φ (ν.map u) := by
    rw [integrable_map_measure hm.aestronglyMeasurable hu.aemeasurable]
    unfold ν
    rw [integrable_withDensity_iff_integrable_smul' hf hf']
    simp only [Function.comp_apply,smul_eq_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
    exact hj.mono ((hb.abs.mul (hm.comp hu)).aestronglyMeasurable)
      (Eventually.of_forall fun z => by simp [norm_mul])
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g,hk,he,hc,_⟩ := hφ.exists_hasCompactSupport_integral_sub_le hε
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
  have hg : Integrable (fun z => b z * |g (u z)|) μ :=
    hi.mul_bdd (hc.measurable.comp hu).abs.aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa using hC (u z))
  have ht' := ht (fun x => |g x|) hc.abs (hk.comp_left (g := abs) abs_zero)
    (fun _ => abs_nonneg _)
  have hs : Integrable (fun z => b z * g (u z)) μ :=
    hi.mul_bdd (hc.measurable.comp hu).aestronglyMeasurable
      (Eventually.of_forall fun z => hC (u z))
  rw [integral_map hu.aemeasurable (hm.fun_sub hc.measurable).norm.aestronglyMeasurable] at he
  unfold ν at he
  rw [integral_withDensity_eq_integral_toReal_smul hf hf'] at he
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (abs_nonneg _)] at he
  have he' : (∫ z, ‖b z*φ (u z) - b z*g (u z)‖ ∂μ) ≤ ε := by
    simpa only [← mul_sub,norm_mul,Real.norm_eq_abs] using he
  have hh : (∫ z, b z*|g (u z)| - b z*φ (u z) ∂μ) ≤ ε := by
    refine le_trans (integral_mono_ae (hg.sub hj) (hj.sub hs).norm ?_) he'
    filter_upwards [hp] with z hz
    simp only [Pi.sub_apply,← mul_sub,norm_mul,Real.norm_eq_abs]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by
      simpa [abs_of_nonneg hz,abs_sub_comm] using
        abs_abs_sub_abs_le_abs_sub (g (u z)) (φ (u z))) (abs_nonneg _)
  rw [integral_sub hg hj] at hh
  linarith

end PateAllOrders.Tilt

end
