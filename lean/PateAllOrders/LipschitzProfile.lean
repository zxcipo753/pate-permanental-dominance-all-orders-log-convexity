module

public import PateAllOrders.RadialTruncation

@[expose] public section

noncomputable section

namespace PateAllOrders.WeakRadial

open MeasureTheory Filter
open scoped Classical Topology Real

open Set

def size (φ : ℝ → ℝ) (x : ℝ) := ‖φ x‖ + ‖x * deriv φ x‖
def scaled (φ : ℝ → ℝ) (x : ℝ) := x * φ x
def slope (φ : ℝ → ℝ) (x : ℝ) := φ x + x * deriv φ x

variable {φ : ℝ → ℝ} {k : ℕ} {C : ℝ}

theorem scaled_ftc (h : LocallyLipschitzOn (Ioi 0) φ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, slope φ t) = scaled φ b - scaled φ a := by
  have hs : uIcc a b ⊆ Ioi 0 := by
    rw [uIcc_of_le hab]
    exact fun _ hx => ha.trans_le hx.1
  obtain ⟨K,hK⟩ := (h.mono hs).exists_lipschitzOnWith_of_compact isCompact_uIcc
  have hf := hK.absolutelyContinuousOnInterval
  have hg : AbsolutelyContinuousOnInterval (fun x => x) a b :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have ht : AbsolutelyContinuousOnInterval (scaled φ) a b := hg.fun_mul hf
  rw [← ht.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hf.ae_differentiableAt] with x hx h'
  have hd := (hasDerivAt_id' x).mul (hx (uIoc_subset_uIcc h')).hasDerivAt
  simpa only [one_mul,slope,Pi.mul_def] using! hd.deriv.symm

theorem scaled_profile (h : LocallyLipschitzOn (Ioi 0) φ)
    (hc : 0 ≤ C) (hb : ∀ x, 0 < x → x * size φ x ≤ C*(1+x^k)) :
    Profile (scaled φ) (slope φ) C k := by
  refine ⟨hc,continuousOn_id.mul h.continuousOn,?_,fun _ _ => scaled_ftc h,?_,?_⟩
  · have hm : Measurable ((Ioi 0).indicator φ) :=
      h.continuousOn.measurable_piecewise continuousOn_const measurableSet_Ioi
    unfold slope
    rw [indicator_add]
    exact hm.add ((measurable_id.mul (measurable_deriv φ)).indicator measurableSet_Ioi)
  · intro x hx
    rw [scaled,norm_mul,Real.norm_of_nonneg hx.le]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hx.le).trans
      (hb _ hx)
  intro x hx
  rw [norm_mul,Real.norm_of_nonneg hx.le]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hx.le).trans (hb x hx)

end PateAllOrders.WeakRadial

end
