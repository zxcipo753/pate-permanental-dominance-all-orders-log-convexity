module

public import PateAllOrders.KernelBounds
public import PateAllOrders.RadialMargin

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open Set Real

abbrev unitMeasure := (volume : Measure ℝ).restrict (Ioo 0 1)

def weight (s y : ℝ) := s * (1-y)^s
def aw (s u y : ℝ) := weight s y * H (u*y)
def bw (s u y : ℝ) := weight s y * (1-(1+u*y)*H (u*y))
def cw (s u y : ℝ) := u*y*aw s u y

def aval (s u : ℝ) := ∫ y, aw s u y ∂unitMeasure
def bval (s u : ℝ) := ∫ y, bw s u y ∂unitMeasure
def cval (s u : ℝ) := ∫ y, cw s u y ∂unitMeasure

variable {s u : ℝ}

theorem unit_ae : ∀ᵐ y ∂unitMeasure, y ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo

theorem unit_pos {f : ℝ → ℝ} (hi : Integrable f unitMeasure)
    (hp : ∀ y ∈ Ioo (0:ℝ) 1, 0 < f y) : 0 < ∫ y, f y ∂unitMeasure := by
  have hn : 0 ≤ᵐ[unitMeasure] f := unit_ae.mono fun y hy => (hp y hy).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn hi).mpr
  have h : Ioo (0:ℝ) 1 ⊆ Function.support f := fun y hy => (hp y hy).ne'
  rw [inter_eq_self_of_subset_right h,Real.volume_Ioo]
  norm_num

theorem weight_pos (hs : 0 < s) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    0 < weight s y := mul_pos hs (Real.rpow_pos_of_pos (sub_pos.mpr hy.2) _)

theorem weight_integrable (hs : 0 < s) : Integrable (weight s) unitMeasure := by
  have hc : Continuous (weight s) := continuous_const.mul
    ((continuous_const.sub continuous_id').rpow_const (fun _ => Or.inr hs.le))
  exact (hc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self

theorem beta_integral (hs : 0 < s) :
    (∫ y, (1-y)^s ∂unitMeasure) = 1/(s+1) := by
  rw [unitMeasure,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^s) 1,sub_self,sub_zero,
    integral_rpow (Or.inl (by linarith : -1 < s)),Real.one_rpow,
    Real.zero_rpow (by positivity : s+1 ≠ 0),sub_zero]

theorem weight_mass (hs : 0 < s) : (∫ y, weight s y ∂unitMeasure) = rho s := by
  unfold weight rho
  rw [integral_const_mul,beta_integral hs]
  ring

theorem weight_y_int (hs : 0 < s) (n : ℕ) :
    Integrable (fun y => weight s y * y^n) unitMeasure := by
  have hc : Continuous (fun y => weight s y * y^n) :=
    (continuous_const.mul ((continuous_const.sub continuous_id').rpow_const
      (fun _ => Or.inr hs.le))).mul (continuous_id'.pow n)
  exact (hc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self

theorem weight_y (hs : 0 < s) :
    (∫ y, weight s y * y ∂unitMeasure) = rho s/(s+2) := by
  have he : (fun y => weight s y * y) = fun y => weight s y - s*(1-y)^(s+1) := by
    funext y
    by_cases hy : 1-y = 0
    · simp only [weight,hy,Real.zero_rpow hs.ne',Real.zero_rpow (by positivity : s+1 ≠ 0)]
      ring
    rw [Real.rpow_add_one hy,weight]
    ring
  have hi : Integrable (fun y => (1-y)^(s+1)) unitMeasure :=
    Integrable.of_integral_ne_zero (by rw [beta_integral (by positivity : 0 < s+1)]; positivity)
  rw [he,integral_sub (weight_integrable hs) (hi.const_mul _),weight_mass hs,
    integral_const_mul,beta_integral (by positivity : 0 < s+1),rho]
  field_simp
  ring

theorem weight_y2 (hs : 0 < s) :
    (∫ y, weight s y * y^2 ∂unitMeasure) = 2*rho s/((s+2)*(s+3)) := by
  have he : (fun y => weight s y * y^2) =
      fun y => weight s y*y - s/(s+1)*(weight (s+1) y*y) := by
    funext y
    by_cases hy : 1-y = 0
    · simp only [weight,hy,Real.zero_rpow hs.ne',Real.zero_rpow (by positivity : s+1 ≠ 0)]
      ring
    unfold weight
    rw [Real.rpow_add_one hy]
    field_simp
    ring
  have hi (t : ℝ) (ht : 0 < t) : Integrable (fun y => weight t y*y) unitMeasure := by
    simpa only [pow_one] using weight_y_int ht 1
  rw [he,integral_sub (hi s hs) ((hi (s+1) (by positivity)).const_mul _),weight_y hs,
    integral_const_mul,weight_y (by positivity : 0 < s+1),rho,rho]
  field_simp
  ring

theorem H_cont (hu : 0 < u) : ContinuousOn (fun y => H (u*y)) (Ioo (0:ℝ) 1) := by
  intro y hy
  exact ((H_deriv (mul_pos hu hy.1)).continuousAt.comp
    (continuousAt_const.mul continuousAt_id)).continuousWithinAt

theorem aw_integrable (hs : 0 < s) (hu : 0 < u) : Integrable (aw s u) unitMeasure := by
  apply (weight_integrable hs).mono' ((weight_integrable hs).aestronglyMeasurable.mul
    ((H_cont hu).aestronglyMeasurable measurableSet_Ioo))
  filter_upwards [unit_ae] with y hy
  have hp := weight_pos hs hy
  obtain ⟨h0,h1⟩ := H_bounds (mul_pos hu hy.1)
  change ‖weight s y * H (u*y)‖ ≤ weight s y
  rw [Real.norm_of_nonneg (mul_nonneg hp.le h0)]
  exact mul_le_of_le_one_right hp.le h1

theorem cw_integrable (hs : 0 < s) (hu : 0 < u) : Integrable (cw s u) unitMeasure := by
  have ha := aw_integrable hs hu
  apply (ha.const_mul u).mono' ((by fun_prop : AEStronglyMeasurable
    (fun y : ℝ => u*y) unitMeasure).mul ha.aestronglyMeasurable)
  filter_upwards [unit_ae] with y hy
  have hp : 0 ≤ aw s u y := mul_nonneg (weight_pos hs hy).le (H_bounds (mul_pos hu hy.1)).1
  change ‖u*y*aw s u y‖ ≤ u*aw s u y
  rw [Real.norm_of_nonneg (mul_nonneg (mul_pos hu hy.1).le hp)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hu.le hy.2.le) hp

theorem bw_eq (s u : ℝ) : bw s u = fun y => (weight s y - aw s u y) - cw s u y := by
  funext y
  unfold bw cw aw
  ring

theorem bw_integrable (hs : 0 < s) (hu : 0 < u) : Integrable (bw s u) unitMeasure := by
  rw [bw_eq]
  exact ((weight_integrable hs).sub (aw_integrable hs hu)).sub (cw_integrable hs hu)

theorem cval_eq (hs : 0 < s) (hu : 0 < u) : cval s u = rho s - aval s u - bval s u := by
  have hi : Integrable (fun y => weight s y-aw s u y) unitMeasure :=
    (weight_integrable hs).sub (aw_integrable hs hu)
  rw [bval,bw_eq,integral_sub hi (cw_integrable hs hu),
    integral_sub (weight_integrable hs) (aw_integrable hs hu),weight_mass hs,aval,cval]
  ring

end PateAllOrders.Radial

end
