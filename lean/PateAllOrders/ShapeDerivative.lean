module

public import PateAllOrders.BetaTransform

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set Real
variable {s u v y : ℝ}

theorem shape_deriv_aux {f : ℝ → ℝ} (hi : Integrable f unitMeasure) (hs : 0 < s) :
    HasDerivAt (fun x => ∫ y, powWeight x y * f y ∂unitMeasure)
      (-(∫ y, logWeight s y * f y ∂unitMeasure)) s := by
  let F (x y : ℝ) := powWeight x y * f y
  let G (x y : ℝ) := -(logWeight x y * f y)
  have h0 : 0 < s/2 := by positivity
  have hS : Ioi (s/2) ∈ 𝓝 s := lt_mem_nhds (by linarith)
  have hm : ∀ᶠ x in 𝓝 s, AEStronglyMeasurable (F x) unitMeasure := by
    filter_upwards [lt_mem_nhds hs] with x hx
    exact ((powBound hx).int_mul hi).aestronglyMeasurable
  have hg : Integrable (G s) unitMeasure := ((logBound hs).int_mul hi).neg
  have hb : ∀ᵐ y ∂unitMeasure, ∀ x ∈ Ioi (s/2), ‖G x y‖ ≤ 1/(s/2)*‖f y‖ := by
    filter_upwards [unit_ae] with y hy
    intro x hx
    have hx' := h0.trans hx
    unfold G
    rw [norm_neg,norm_mul]
    exact mul_le_mul_of_nonneg_right (((logBound hx').le _ hy).trans
      (one_div_le_one_div_of_le h0 (mem_Ioi.mp hx).le)) (norm_nonneg _)
  have hd : ∀ᵐ y ∂unitMeasure, ∀ x ∈ Ioi (s/2), HasDerivAt (F · y) (G x y) x := by
    filter_upwards [unit_ae] with y hy
    intro x _
    convert ((hasDerivAt_id' x).const_rpow (sub_pos.mpr hy.2)).mul_const (f y) using 1
    · rfl
    unfold G logWeight
    ring
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    hS hm ((powBound hs).int_mul hi) hg.aestronglyMeasurable hb
    (hi.norm.const_mul _) hd).2
  unfold G at ht
  rw [integral_neg] at ht
  exact ht

theorem beta_shape (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (fun t => beta t u) (-shape s u) s :=
  shape_deriv_aux (kernel_unit hu).1 hs

theorem ell_shape (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (fun t => ell t u) (-shapeH s u) s :=
  shape_deriv_aux (H_unit hu) hs

theorem ell_eq (s u : ℝ) : aval s u = s*ell s u := by
  simp only [aval,aw,weight,ell,transH,powWeight,mul_assoc,integral_const_mul]

theorem ell_deriv (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (ell s) (-bval s u/(s*u)) u := by
  have he : ell s = fun x => aval s x / s := by
    funext x
    rw [ell_eq,mul_div_cancel_left₀ _ hs.ne']
  rw [he]
  convert (aval_deriv hs hu).div_const s using 1
  ring

end PateAllOrders.Radial

end
