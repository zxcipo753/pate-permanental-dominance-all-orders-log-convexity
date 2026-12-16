module

public import Mathlib

@[expose] public section

noncomputable section

namespace PateAllOrders.Stoch

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set

-- One approximating sequence works for any specified sum of radial
-- measures. Passing to an equivalent finite measure preserves its null sets.
theorem bounded_approx (ν : Measure ℝ) [SFinite ν] {f : ℝ → ℝ} {C : ℝ}
    (hm : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) :
    ∃ g : ℕ → ℝ → ℝ, (∀ n, Continuous (g n)) ∧ (∀ n x, ‖g n x‖ ≤ C) ∧
      ∀ᵐ x ∂ν, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  have hp : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  have hf : MemLp f 1 ν.toFinite :=
    MemLp.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hb)
  choose g hg _ using fun n : ℕ => hf.exists_boundedContinuous_eLpNorm_sub_le
    ENNReal.one_ne_top (show (↑(n+1) : ENNReal)⁻¹ ≠ 0 by simp)
  have h : TendstoInMeasure ν.toFinite (fun n => ⇑(g n)) atTop f := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
      (fun _ => bot_le) ?_
    intro n
    exact (eLpNorm_sub_comm ⇑(g n) f 1 ν.toFinite).trans_le (hg n)
  obtain ⟨k, _, hk⟩ := h.exists_seq_tendsto_ae
  rw [ae_toFinite] at hk
  -- Clipping preserves the pointwise limit and makes the majorant
  -- independent of both the index and the underlying measure.
  refine ⟨fun n x => max (-C) (min C (g (k n) x)),
    fun n => continuous_const.max (continuous_const.min (g (k n)).continuous), ?_, ?_⟩
  · intro n x
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  filter_upwards [hk] with x hx
  have he := abs_le.mp (show |f x| ≤ C by simpa using hb x)
  have hl := (tendsto_const_nhds (x := -C)).max
    ((tendsto_const_nhds (x := C)).min hx)
  rwa [min_eq_right he.2,max_eq_right he.1] at hl

end PateAllOrders.Stoch

end
