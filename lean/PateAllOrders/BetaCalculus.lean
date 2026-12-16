module

public import PateAllOrders.BetaTransform

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set Real
variable {s u v y : ℝ}

theorem smooth_of_deriv {f g : ℝ → ℝ} {k : ℕ}
    (hd : ∀ x, 0 < x → HasDerivAt f (g x) x)
    (hc : ∀ x, 0 < x → ContDiffAt ℝ k g x) (hu : 0 < u) :
    ContDiffAt ℝ ((k:WithTop ℕ∞)+1) f u := by
  have ht : ContDiffOn ℝ ((k:WithTop ℕ∞)+1) f (Ioi 0) := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,
      fun he => False.elim (by simp at he),?_⟩
    exact ((isOpen_Ioi.contDiffOn_iff.mpr fun x hx => hc x hx)).congr
      fun x hx => (hd x hx).deriv
  exact ht.contDiffAt (lt_mem_nhds hu)

theorem smooth_one {f g : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt f (g x) x)
    (hc : ∀ x, 0 < x → ContinuousAt g x) (hu : 0 < u) : ContDiffAt ℝ 1 f u := by
  have h : ContDiffOn ℝ 0 g (Ioi 0) :=
    contDiffOn_zero.mpr fun x hx => (hc x hx).continuousWithinAt
  exact smooth_of_deriv (k := 0) hd (fun _ hx => h.contDiffAt (lt_mem_nhds hx)) hu

variable {w : ℝ → ℝ} {C : ℝ} (hw : UnitBound w C)
include hw

theorem UnitBound.contH (hu : 0 < u) : ContinuousAt (transH w) u := by
  refine continuousAt_of_dominated (F := fun x y => w y * H (x*y)) ?_ ?_
    (integrable_const C) ?_
  · filter_upwards [lt_mem_nhds hu] with x hx
    exact (hw.intH hx).aestronglyMeasurable
  · filter_upwards [lt_mem_nhds hu] with x hx
    filter_upwards [unit_ae] with y hy
    obtain ⟨h0,h1⟩ := H_bounds (mul_pos (show 0 < x from hx) hy.1)
    rw [norm_mul,Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (hw.le _ hy)
  filter_upwards [unit_ae] with y hy
  exact continuousAt_const.mul ((H_deriv (mul_pos hu hy.1)).continuousAt.comp
    (f := fun x => x*y) (x := u) (continuousAt_id.mul continuousAt_const))

theorem UnitBound.derivK (hu : 0 < u) :
    HasDerivAt (transK w) (-transH w u/u) u := by
  let F (x y : ℝ) := w y * kernel (x*y)
  let G (x y : ℝ) := -(w y * H (x*y))/x
  have h0 : 0 < u/2 := by positivity
  have hS : Ioi (u/2) ∈ 𝓝 u := lt_mem_nhds (by linarith)
  have hi : ∀ᶠ x in 𝓝 u, AEStronglyMeasurable (F x) unitMeasure := by
    filter_upwards [lt_mem_nhds hu] with x hx
    exact (hw.intK hx).aestronglyMeasurable
  have hg : Integrable (G u) unitMeasure := (hw.intH hu).neg.div_const _
  have hb : ∀ᵐ y ∂unitMeasure, ∀ x ∈ Ioi (u/2), ‖G x y‖ ≤ C/(u/2) := by
    filter_upwards [unit_ae] with y hy
    intro x hx
    have hx' := h0.trans hx
    obtain ⟨hl,hr⟩ := H_bounds (mul_pos hx' hy.1)
    unfold G
    rw [norm_div,norm_neg,Real.norm_of_nonneg hx'.le,norm_mul,
      Real.norm_of_nonneg hl]
    exact div_le_div₀ hw.pos ((mul_le_of_le_one_right (norm_nonneg _) hr).trans
      (hw.le _ hy)) h0 (mem_Ioi.mp hx).le
  have hd : ∀ᵐ y ∂unitMeasure, ∀ x ∈ Ioi (u/2), HasDerivAt (F · y) (G x y) x := by
    filter_upwards [unit_ae] with y hy
    intro x hx
    have hx' := h0.trans hx
    have hy' := hy.1
    convert ((kernel_deriv (mul_pos hx' hy')).comp x
      ((hasDerivAt_id' x).mul_const y)).const_mul (w y) using 1
    · rfl
    unfold G H
    field_simp
    ring
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    hS hi (hw.intK hu) hg.aestronglyMeasurable hb (integrable_const _) hd).2
  unfold G at ht
  rw [integral_div,integral_neg] at ht
  exact ht

theorem UnitBound.smoothK (hu : 0 < u) : ContDiffAt ℝ 1 (transK w) u :=
  smooth_one (g := fun x => -transH w x / x) (fun _ hx => hw.derivK hx)
    (fun _ hx => (hw.contH hx).neg.div continuousAt_id hx.ne') hu

end PateAllOrders.Radial

end
