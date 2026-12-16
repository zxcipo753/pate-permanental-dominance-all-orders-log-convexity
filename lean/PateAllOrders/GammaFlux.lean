module

public import PateAllOrders.GammaStein

@[expose] public section

noncomputable section

namespace PateAllOrders.Stoch

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set Real
variable {s u C : ℝ} {f : ℝ → ℝ}

theorem flux_pos (hs : 0 < s) (hf : BoundedTest f C)
    (hd : StrictAntiOn f (Ioi 0)) (hu : 0 < u) : 0 < flux s f u := by
  rcases le_or_gt (f u) (average s f) with h | h
  · rw [upper_flux hs hf hu]
    have hp (x) (hx : x ∈ Ioi u) : 0 < source s f x :=
      mul_pos (w_pos (hu.trans hx) s) (sub_pos.mpr ((hd hu (hu.trans hx) hx).trans_le h))
    have hn : 0 ≤ᵐ[volume.restrict (Ioi u)] source s f :=
      (ae_restrict_mem measurableSet_Ioi).mono fun x hx => (hp x hx).le
    apply (setIntegral_pos_iff_support_of_nonneg_ae hn
      ((source_int hs hf).mono_set (Ioi_subset_Ioi hu.le))).mpr
    have hsub : Ioi u ⊆ Function.support (source s f) := fun x hx => (hp x hx).ne'
    rw [inter_eq_self_of_subset_right hsub,Real.volume_Ioi]
    simp
  rw [flux,intervalIntegral.integral_of_le hu.le,integral_Ioc_eq_integral_Ioo,← integral_neg]
  have hp (x) (hx : x ∈ Ioo 0 u) : 0 < -source s f x :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (w_pos hx.1 s)
      (sub_neg.mpr (h.trans (hd hx.1 hu hx.2))))
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 u)] (fun x => -source s f x) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx => (hp x hx).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn
    ((source_int hs hf).mono_set Ioo_subset_Ioi_self).neg).mpr
  have hsub : Ioo 0 u ⊆ Function.support (fun x => -source s f x) :=
    fun x hx => (hp x hx).ne'
  rw [inter_eq_self_of_subset_right hsub,Real.volume_Ioo,sub_zero]
  exact ENNReal.ofReal_pos.mpr hu

theorem sol_eq (hu : 0 < u) : sol s f u = flux s f u / w s u :=
  indicator_of_mem hu _

theorem sol_nonneg (hs : 0 < s) (hf : BoundedTest f C)
    (hd : AntitoneOn f (Ioi 0)) (hu : 0 < u) : 0 ≤ sol s f u := by
  rw [sol_eq hu]
  refine div_nonneg ?_ (w_pos hu s).le
  rcases le_or_gt (f u) (average s f) with h | h
  · rw [upper_flux hs hf hu]
    exact setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (w_pos (hu.trans hx) s).le
        (sub_nonneg.mpr ((hd hu (hu.trans hx) (le_of_lt hx)).trans h))
  rw [flux,intervalIntegral.integral_of_le hu.le,← integral_neg]
  exact setIntegral_nonneg measurableSet_Ioc fun x hx =>
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (w_pos hx.1 s).le
      (sub_nonpos.mpr (h.le.trans (hd hx.1 hu hx.2))))

theorem sol_pos (hs : 0 < s) (hf : BoundedTest f C)
    (hd : StrictAntiOn f (Ioi 0)) (hu : 0 < u) : 0 < sol s f u := by
  rw [sol_eq hu]
  exact div_pos (flux_pos hs hf hd hu) (w_pos hu s)

theorem flux_deriv (hs : 0 < s) (hf : BoundedTest f C)
    (ht : ∀ x, 0 < x → ContinuousAt f x) (hu : 0 < u) :
    HasDerivAt (flux s f) (-source s f u) u := by
  refine (intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).mpr
      ((source_int hs hf).mono_set Ioc_subset_Ioi_self))
    (source_meas s hf).aestronglyMeasurable.stronglyMeasurableAtFilter ?_).neg
  have := ht u hu
  unfold source w centered
  fun_prop (disch := positivity)

theorem w_deriv (s : ℝ) (hu : 0 < u) :
    HasDerivAt (w s) ((s/u-1)*w s u) u := by
  convert ((hasDerivAt_id' u).rpow_const (p := s) (Or.inl hu.ne')).mul
    (hasDerivAt_id' u).neg.exp using 1
  · rfl
  rw [Real.rpow_sub_one hu.ne',w,Pi.neg_apply]
  ring

theorem sol_deriv (hs : 0 < s) (hf : BoundedTest f C)
    (ht : ∀ x, 0 < x → ContinuousAt f x) (hu : 0 < u) :
    HasDerivAt (sol s f) ((1-s/u)*sol s f u - centered s f u) u := by
  have hw := w_pos hu s
  have hd := (flux_deriv hs hf ht hu).div (w_deriv s hu) hw.ne'
  have he : sol s f =ᶠ[𝓝 u] fun x => flux s f x / w s x :=
    (eventually_gt_nhds hu).mono fun _ hx => sol_eq hx
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hd using 1
  rw [sol_eq hu,source]
  field_simp
  ring

theorem sol_meas (hs : 0 < s) (hf : BoundedTest f C) : Measurable (sol s f) := by
  have hc : ContinuousOn (fun x => flux s f x / w s x) (Ioi 0) := by
    intro u hu
    have hu' : 0 < u := hu
    have ht := (intervalIntegrable_iff_integrableOn_Ioc_of_le (show (0:ℝ) ≤ u+1 by linarith)).mpr
      ((source_int hs hf).mono_set Ioc_subset_Ioi_self)
    have hk := intervalIntegral.continuousOn_primitive_interval' ht left_mem_uIcc
    rw [uIcc_of_le (by linarith : 0 ≤ u+1)] at hk
    have h := (hk.continuousAt (Icc_mem_nhds hu' (by linarith))).neg
    exact (h.div (w_deriv _ hu).continuousAt (w_pos hu s).ne').continuousWithinAt
  exact hc.measurable_piecewise continuousOn_const measurableSet_Ioi

theorem sol_smooth (hs : 0 < s) (hf : BoundedTest f C)
    (ht : ∀ x, 0 < x → ContinuousAt f x) (hu : 0 < u) :
    ContDiffAt ℝ 1 (sol s f) u := by
  refine Radial.smooth_one (g := fun x => (1-s/x)*sol s f x - centered s f x)
    (fun _ hx => sol_deriv hs hf ht hx) (fun x hx => ?_) hu
  have hc := (sol_deriv hs hf ht hx).continuousAt
  have := ht x hx
  unfold centered
  fun_prop (disch := positivity)

end PateAllOrders.Stoch

end
