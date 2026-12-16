module

public import PateAllOrders.WeakRadial
public import PateAllOrders.RadialApprox

@[expose] public section

noncomputable section

namespace PateAllOrders.WeakRadial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set

variable {D : Type} [MeasurableSpace D] {μ : Measure D} {u A B : D → ℝ}
variable [IsFiniteMeasure μ]

theorem Law.primitive (h : Law μ u A B) (hu : Measurable u) (hp : ∀ᵐ z ∂μ, 0 < u z)
    (hA : Integrable A μ) (hB : Integrable B μ) (c : ℝ)
    {q : ℝ → ℝ} {C R : ℝ} (hR : 0 < R)
    (hm : Measurable q) (hb : ∀ x, ‖q x‖ ≤ C) (hk : ∀ x, R < x → q x = 0) :
    Pair μ u A B (fun x => c + ∫ t in (0:ℝ)..x, q t) (fun x => x * q x) := by
  obtain ⟨g,hc,hg,hs,hl⟩ := approx_cut (volume + μ.map u) hm hb hk
  rw [ae_add_measure_iff] at hl
  let F (n : ℕ) (x : ℝ) := c + ∫ t in (0:ℝ)..x, g n t
  let G (n : ℕ) (x : ℝ) := x * g n x
  let K := ‖c‖ + C*(R+1)
  have hd (n : ℕ) (x : ℝ) : HasDerivAt (F n) (g n x) x :=
    (intervalIntegral.integral_hasDerivAt_right ((hc n).intervalIntegrable 0 x)
      (hc n).aestronglyMeasurable.stronglyMeasurableAtFilter (hc n).continuousAt).const_add c
  have hcF (n) : Continuous (F n) := continuous_iff_continuousAt.mpr
    fun x => (hd n x).continuousAt
  have hcG (n) : Continuous (G n) := continuous_id.mul (hc n)
  have hf (n x) (hx : 0 < x) : ‖F n x‖ ≤ K :=
    (norm_add_le _ _).trans (add_le_add le_rfl
      (primitive_bounds (by positivity : 0 < R+1) (hg n) (hs n) hx).1)
  have hj (n x) (hx : 0 < x) : ‖G n x‖ ≤ K :=
    (primitive_bounds (by positivity : 0 < R+1) (hg n) (hs n) hx).2.trans
      (le_add_of_nonneg_left (norm_nonneg _))
  refine pass_pair hu hp (F := F) (G := G) (M := fun _ => K) hA hB
    (hA.norm.mul_const K) (hB.norm.mul_const K) (fun n => (hcF n).measurable)
    (fun n => (hcG n).measurable) hf hj ?_ ?_ ?_
  · filter_upwards [hp] with z hz
    simp only [F,intervalIntegral.integral_of_le hz.le]
    refine Tendsto.const_add _ (tendsto_integral_of_dominated_convergence _
      (fun n => (hc n).aestronglyMeasurable) (integrable_const C)
      (fun n => Eventually.of_forall (hg n)) (ae_restrict_of_ae hl.1))
  · exact (ae_of_ae_map hu.aemeasurable hl.2).mono fun z hz => hz.const_mul (u z)
  intro n
  apply h (F n) (G n) K (hcF n) (hcG n) _ (hf n) (hj n)
  intro x hx
  simpa only [G,mul_div_cancel_left₀ _ hx.ne'] using hd n x

end PateAllOrders.WeakRadial

end
