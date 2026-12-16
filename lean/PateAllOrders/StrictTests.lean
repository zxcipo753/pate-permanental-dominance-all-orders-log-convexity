module

public import PateAllOrders.RadialTests

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt

open Finset MeasureTheory Filter
open scoped Classical Topology Real

variable {D : Type} [MeasurableSpace D] {μ : Measure D} {b u : D → ℝ}

theorem TestsPositive.strict (ht : TestsPositive μ b u) (hb : Measurable b)
    (hi : Integrable b μ) (hu : Measurable u) (hs : 0 < ∫ z, b z ∂μ)
    {φ : ℝ → ℝ} (hm : Measurable φ) (hp : ∀ᵐ z ∂μ, 0 < φ (u z))
    (hj : Integrable (fun z => b z * φ (u z)) μ) :
    0 < ∫ z, b z * φ (u z) ∂μ := by
  let g (m : ℕ) (x : ℝ) := min 1 ((m:ℝ)*φ x)
  let F (m : ℕ) (z : D) := b z * g m (u z)
  have mg (m : ℕ) : Measurable (g m) :=
    measurable_const.min (measurable_const.mul hm)
  have hf (m : ℕ) : AEStronglyMeasurable (F m) μ :=
    (hb.mul ((mg m).comp hu)).aestronglyMeasurable
  have bd (m : ℕ) : ∀ᵐ z ∂μ, ‖F m z‖ ≤ ‖b z‖ := by
    filter_upwards [hp] with z hz
    rw [show F m z = b z * g m (u z) by rfl,norm_mul,Real.norm_eq_abs (g m (u z)),
      abs_of_nonneg (by unfold g; positivity : 0 ≤ g m (u z))]
    exact mul_le_of_le_one_right (norm_nonneg _) (min_le_left _ _)
  have hl : ∀ᵐ z ∂μ, Tendsto (fun m => F m z) atTop (𝓝 (b z)) := by
    filter_upwards [hp] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hz).eventually
      (eventually_ge_atTop 1)] with m he
    change 1 ≤ (m:ℝ)*φ (u z) at he
    simp [F,g,min_eq_left he]
  have ha := tendsto_integral_of_dominated_convergence _ hf hi.norm bd hl
  obtain ⟨m,hpos⟩ := (ha.eventually (lt_mem_nhds hs)).exists
  change 0 < ∫ z, F m z ∂μ at hpos
  have hI := hi.norm.mono' (hf m) (bd m)
  let q (x : ℝ) := (m:ℝ)*φ x - g m x
  have he : (fun z => b z * q (u z)) =
      (fun z => (m:ℝ)*(b z * φ (u z))) - F m := by
    funext z
    simp only [Pi.sub_apply,q,F]
    ring
  have hq := ht.extend hb hi hu (φ := q) ((measurable_const.mul hm).sub (mg m))
    (Eventually.of_forall fun _ => sub_nonneg.mpr (min_le_right _ _))
    (he.symm ▸ ((hj.const_mul (m:ℝ)).sub hI))
  rw [he,integral_sub' (hj.const_mul _) hI,integral_const_mul] at hq
  exact pos_of_mul_pos_right (hpos.trans_le (sub_nonneg.mp hq)) (Nat.cast_nonneg _)

end PateAllOrders.Tilt

end
