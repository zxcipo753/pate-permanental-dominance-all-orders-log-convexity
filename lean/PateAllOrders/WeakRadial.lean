module

public import Mathlib

@[expose] public section

noncomputable section

namespace PateAllOrders.WeakRadial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set

variable {D : Type} [MeasurableSpace D] {μ : Measure D} {u A B : D → ℝ}

-- The second test is the scaled derivative x f'(x). Keeping x
-- here gives the same weights for the two sides near the origin.
def Pair (μ : Measure D) (u A B : D → ℝ) (f d : ℝ → ℝ) : Prop :=
  (∫ z, A z * f (u z) ∂μ) = ∫ z, B z * d (u z) ∂μ

def Law (μ : Measure D) (u A B : D → ℝ) : Prop :=
  ∀ (f d : ℝ → ℝ) (C : ℝ), Continuous f → Continuous d →
    (∀ x, 0 < x → HasDerivAt f (d x / x) x) →
    (∀ x, 0 < x → ‖f x‖ ≤ C) → (∀ x, 0 < x → ‖d x‖ ≤ C) → Pair μ u A B f d

theorem pass_limit (hu : Measurable u) (hp : ∀ᵐ z ∂μ, 0 < u z)
    {F : ℕ → ℝ → ℝ} {f M : ℝ → ℝ}
    (hA : Integrable A μ) (hM : Integrable (fun z => ‖A z‖ * M (u z)) μ)
    (hm : ∀ n, Measurable (F n)) (hb : ∀ n x, 0 < x → ‖F n x‖ ≤ M x)
    (hl : ∀ᵐ z ∂μ, Tendsto (fun n => F n (u z)) atTop (𝓝 (f (u z)))) :
    Tendsto (fun n => ∫ z, A z * F n (u z) ∂μ) atTop (𝓝 (∫ z, A z * f (u z) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    hA.aestronglyMeasurable.mul ((hm n).comp hu).aestronglyMeasurable) hM ?_ ?_
  · intro n
    filter_upwards [hp] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb n _ hz) (norm_nonneg _)
  exact hl.mono fun z h => h.const_mul (A z)

theorem pass_pair (hu : Measurable u) (hp : ∀ᵐ z ∂μ, 0 < u z)
    {F G : ℕ → ℝ → ℝ} {f d M : ℝ → ℝ}
    (hA : Integrable A μ) (hB : Integrable B μ)
    (hM : Integrable (fun z => ‖A z‖ * M (u z)) μ)
    (hN : Integrable (fun z => ‖B z‖ * M (u z)) μ)
    (hm : ∀ n, Measurable (F n)) (hn : ∀ n, Measurable (G n))
    (hb : ∀ n x, 0 < x → ‖F n x‖ ≤ M x) (hc : ∀ n x, 0 < x → ‖G n x‖ ≤ M x)
    (hl : ∀ᵐ z ∂μ, Tendsto (fun n => F n (u z)) atTop (𝓝 (f (u z))))
    (hk : ∀ᵐ z ∂μ, Tendsto (fun n => G n (u z)) atTop (𝓝 (d (u z))))
    (he : ∀ n, Pair μ u A B (F n) (G n)) : Pair μ u A B f d :=
  tendsto_nhds_unique ((pass_limit hu hp hA hM hm hb hl).congr' (Eventually.of_forall he))
    (pass_limit hu hp hB hN hn hc hk)

end PateAllOrders.WeakRadial

end
