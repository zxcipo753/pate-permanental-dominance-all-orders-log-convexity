module

public import PateAllOrders.RadialExtension

@[expose] public section

noncomputable section

namespace PateAllOrders.WeakRadial

open MeasureTheory Filter
open scoped Classical Topology Real

open Set

variable {D : Type} [MeasurableSpace D] {μ : Measure D} {u A B : D → ℝ}

-- Rearrange a balance identity without assuming that its fourth
-- integrand is integrable. The pointwise relation proves this too.
theorem rearrange {U V : D → ℝ} (hA : Integrable A μ) (hB : Integrable B μ)
    (hU : Integrable U μ) (he : (∫ z, A z ∂μ) = ∫ z, B z ∂μ)
    (hh : ∀ᵐ z ∂μ, A z - B z + U z = V z) :
    Integrable V μ ∧ (∫ z, U z ∂μ) = ∫ z, V z ∂μ := by
  have hv : A - B + U =ᵐ[μ] V := hh
  refine ⟨((hA.sub hB).add hU).congr hv,?_⟩
  rw [← integral_congr_ae hv,integral_add' (hA.sub hB) hU,integral_sub' hA hB,
    he,sub_self,zero_add]

variable {f d : ℝ → ℝ} {k : ℕ} {C : ℝ}

theorem profile_int (hu : Measurable u) (hp : ∀ᵐ z ∂μ, 0 < u z) (hA : Integrable A μ)
    (hM : Integrable (fun z => ‖A z‖ * (C*(2+u z^k))) μ)
    (hc : 0 ≤ C) (hm : Measurable ((Ioi 0).indicator f))
    (hb : ∀ x, 0 < x → ‖f x‖ ≤ C*(1+x^k)) :
    Integrable (fun z => A z * f (u z)) μ := by
  have ht : AEMeasurable (fun z => f (u z)) μ :=
    (hm.comp hu).aemeasurable.congr (hp.mono fun _ hz => indicator_of_mem hz f)
  refine hM.mono' (hA.aestronglyMeasurable.mul ht.aestronglyMeasurable) ?_
  filter_upwards [hp] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hb _ hz).trans
    (mul_le_mul_of_nonneg_left (by linarith) hc)) (norm_nonneg _)

theorem Law.apply_profile [IsFiniteMeasure μ] (h : Law μ u A B)
    (hu : Measurable u) (hp : ∀ᵐ z ∂μ, 0 < u z)
    (hA : Integrable A μ) (hB : Integrable B μ)
    (ht : Profile f d C k)
    (hM : Integrable (fun z => ‖A z‖ * (C*(2+u z^k))) μ)
    (hN : Integrable (fun z => ‖B z‖ * (C*(2+u z^k))) μ)
    {U V : D → ℝ} (hU : Integrable U μ)
    (he : ∀ᵐ z ∂μ, A z * f (u z) - B z * (u z * d (u z)) + U z = V z) :
    Integrable V μ ∧ (∫ z, U z ∂μ) = ∫ z, V z ∂μ := by
  have hm : Measurable ((Ioi 0).indicator (fun x => x*d x)) := by
    rw [show (Ioi (0:ℝ)).indicator (fun x => x*d x) =
        (fun x => x * (Ioi 0).indicator d x) by funext x; rw [indicator_mul_right]]
    exact measurable_id.mul ht.meas
  exact rearrange (profile_int hu hp hA hM ht.nonneg
    (ht.cont.measurable_piecewise continuousOn_const measurableSet_Ioi) ht.value)
    (profile_int hu hp hB hN ht.nonneg hm ht.slope) hU
    (h.extend hu hp hA hB ht hM hN) he

end PateAllOrders.WeakRadial

end
