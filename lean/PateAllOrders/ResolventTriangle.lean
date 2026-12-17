module

public import PateAllOrders.ResolventGrowth

@[expose] public section

noncomputable section

namespace PateAllOrders

open Finset MeasureTheory Filter Set Real
open scoped Classical Topology Real ENNReal

namespace Resolvent

variable {s m b : ℝ} {B g r : ℝ → ℝ}

theorem green_slice_lower (hs : 0 < s) (hb : 0 < b) :
    b / (2 * s + 2 * b + 1) ≤ ∫ a in Ioo 0 b, green s a b := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb.le]
  have hsub := intervalIntegral.integral_comp_mul_left (fun a => green s a b) (a := (0:ℝ)) (b := 1) hb.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  have heq : (∫ a in (0:ℝ)..b, green s a b) = b * ∫ x in (0:ℝ)..1, green s (b * x) b := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  rw [heq]
  have hrpow : (∫ x in (0:ℝ)..1, x ^ (2 * s + 2 * b)) = 1 / (2 * s + 2 * b + 1) := by
    rw [integral_rpow (Or.inl (by linarith))]
    rw [Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
  have hle : (∫ x in (0:ℝ)..1, x ^ (2 * s + 2 * b)) ≤ ∫ x in (0:ℝ)..1, green s (b * x) b := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun x hx => ?_
    · exact (ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr (by linarith)).intervalIntegrable_of_Icc zero_le_one
    · have hcont : ContinuousOn (fun x => green s (b * x) b) (Icc 0 1) := by
        unfold green
        refine ContinuousOn.mul ?_ ?_
        · exact (continuous_exp.comp (by fun_prop)).continuousOn
        · exact (ContinuousOn.rpow_const (by fun_prop) fun _ _ => Or.inr (by linarith)).mono subset_rfl
      exact hcont.intervalIntegrable_of_Icc zero_le_one
    · rcases hx.1.eq_or_lt with rfl | hxpos
      · unfold green
        rw [mul_zero, zero_div, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), mul_zero]
      · unfold green
        rw [mul_div_cancel_left₀ x hb.ne', Real.rpow_add hxpos, mul_comm (x ^ (2 * s))]
        refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hxpos.le _)
        rw [Real.rpow_def_of_pos hxpos]
        apply exp_le_exp.mpr
        have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hxpos
        nlinarith
  calc
    b / (2 * s + 2 * b + 1) = b * (1 / (2 * s + 2 * b + 1)) := by ring
    _ = b * ∫ x in (0:ℝ)..1, x ^ (2 * s + 2 * b) := by rw [hrpow]
    _ ≤ b * ∫ x in (0:ℝ)..1, green s (b * x) b := mul_le_mul_of_nonneg_left hle hb.le

theorem green_slice_int (hs : 0 < s) :
    IntegrableOn (fun a => green s a b) (Ioo 0 b) := by
  have hcont : ContinuousOn (fun a => green s a b) (Icc 0 b) := by
    unfold green
    refine ContinuousOn.mul ?_ ?_
    · exact (continuous_exp.comp (by fun_prop)).continuousOn
    · exact ContinuousOn.rpow_const (by fun_prop) fun _ _ => Or.inr (by linarith)
  exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem triangle_slope_factor (hs : 0 < s) (hb : ∀ x, 0 < x → |B x| ≤ m / x)
    (hd : ∀ x, 0 < x → HasDerivAt B (2 * (s + x) / x * B x - (g x + r x)) x)
    (hg : ∀ x, 0 < x → 0 ≤ g x) (hr : ∀ x, 0 < x → 0 ≤ r x)
    (hc : ContinuousOn g (Ioi 0)) (hi : IntegrableOn B (Ioi (0:ℝ))) :
    IntegrableOn (fun b => b * g b / (2 * s + 2 * b + 1)) (Ioi 0) ∧
    (1 / (2 * s + 3)) * (∫ b in (1:ℝ)..2, g b) ≤
      ∫ b in Ioi (0:ℝ), b * g b / (2 * s + 2 * b + 1) ∧
    (∫ b in Ioi (0:ℝ), b * g b / (2 * s + 2 * b + 1)) ≤ ∫ a in Ioi (0:ℝ), B a := by
  let μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  have hB_nn : 0 ≤ᵐ[μ] B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    obtain ⟨_, h1, h2⟩ := green_bound hs hb hd hg hr hc ha
    exact h1.trans h2
  let tri : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let F : ℝ × ℝ → ℝ≥0∞ :=
    tri.indicator fun p => ENNReal.ofReal (green s p.1 p.2 * g p.2)
  have hgreen_meas : Measurable (fun p : ℝ × ℝ => green s p.1 p.2) := by
    unfold green
    fun_prop
  have hg_aemeas : AEMeasurable g μ :=
    (hc.aestronglyMeasurable measurableSet_Ioi).aemeasurable
  have hF_meas : AEMeasurable F (μ.prod μ) := by
    have hprod : AEMeasurable (fun p : ℝ × ℝ => green s p.1 p.2 * g p.2) (μ.prod μ) :=
      hgreen_meas.aemeasurable.mul hg_aemeas.comp_snd
    exact hprod.ennreal_ofReal.indicator (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hswap : (∫⁻ b, ∫⁻ a, F (a, b) ∂μ ∂μ) = ∫⁻ a, ∫⁻ b, F (a, b) ∂μ ∂μ :=
    (lintegral_lintegral_swap (f := fun a b => F (a, b)) hF_meas).symm
  have hrhs : (∫⁻ a, ∫⁻ b, F (a, b) ∂μ ∂μ) ≤ ENNReal.ofReal (∫ a in Ioi (0:ℝ), B a) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi hB_nn]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha0 : 0 < a := ha
    obtain ⟨hi', _, h2⟩ := green_bound hs hb hd hg hr hc ha0
    have hnn' : 0 ≤ᵐ[volume.restrict (Ioi a)] fun b => green s a b * g b := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb'
      have hb0 : 0 < b := lt_trans ha0 hb'
      exact mul_nonneg (by unfold green; positivity) (hg b hb0)
    have hslice : (∫⁻ b, F (a, b) ∂μ) = ∫⁻ b in Ioi a, ENNReal.ofReal (green s a b * g b) := by
      have hsub : Ioi a ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi ha0.le
      rw [← Measure.restrict_restrict_of_subset hsub,
        ← lintegral_indicator (μ := μ) measurableSet_Ioi]
      refine setLIntegral_congr_fun measurableSet_Ioi fun b _ => ?_
      by_cases hab : a < b
      · simp [F, tri, hab]
      · simp [F, tri, hab]
    rw [hslice, ← ofReal_integral_eq_lintegral_ofReal hi' hnn']
    exact ENNReal.ofReal_le_ofReal h2
  have hlhs : (∫⁻ b, ENNReal.ofReal (b * g b / (2 * s + 2 * b + 1)) ∂μ) ≤
      ∫⁻ b, ∫⁻ a, F (a, b) ∂μ ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb0
    have hbpos : 0 < b := hb0
    have hslice : (∫⁻ a, F (a, b) ∂μ) =
        ENNReal.ofReal (g b) * ∫⁻ a in Ioo 0 b, ENNReal.ofReal (green s a b) := by
      have h1' : (∫⁻ a, F (a, b) ∂μ) =
          ∫⁻ a in Ioo 0 b, ENNReal.ofReal (green s a b * g b) := by
        have hsub : Ioo (0:ℝ) b ⊆ Ioi 0 := fun _ h => h.1
        rw [← Measure.restrict_restrict_of_subset hsub,
          ← lintegral_indicator (μ := μ) measurableSet_Ioo]
        refine setLIntegral_congr_fun measurableSet_Ioi fun a ha0 => ?_
        by_cases hab : a < b
        · have hmem : a ∈ Ioo (0:ℝ) b := ⟨ha0, hab⟩
          simp [F, tri, hab, Set.indicator_of_mem hmem]
        · simp [F, tri, hab]
      rw [h1', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun a _ => ?_
      rw [mul_comm (green s a b), ENNReal.ofReal_mul (hg b hbpos)]
    rw [hslice]
    have hgnn : 0 ≤ᵐ[volume.restrict (Ioo 0 b)] fun a => green s a b := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
      have ha0 : 0 < a := ha.1
      unfold green
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (green_slice_int hs) hgnn,
      ← ENNReal.ofReal_mul (hg b hbpos)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul := mul_le_mul_of_nonneg_left (green_slice_lower hs hbpos) (hg b hbpos)
    linarith [show b * g b / (2 * s + 2 * b + 1) = g b * (b / (2 * s + 2 * b + 1)) by ring]
  have hbound_enn : (∫⁻ b, ENNReal.ofReal (b * g b / (2 * s + 2 * b + 1)) ∂μ) ≤
      ENNReal.ofReal (∫ a in Ioi (0:ℝ), B a) := (hlhs.trans_eq hswap).trans hrhs
  have hf_cont : ContinuousOn (fun b => b * g b / (2 * s + 2 * b + 1)) (Ioi 0) := by
    refine ContinuousOn.div (continuousOn_id.mul hc) (by fun_prop) fun b hb0 => ?_
    have : 0 < b := hb0
    linarith
  have hf_nn : 0 ≤ᵐ[μ] fun b => b * g b / (2 * s + 2 * b + 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb0
    have : 0 < b := hb0
    have := hg b hb0
    positivity
  have hf_int : IntegrableOn (fun b => b * g b / (2 * s + 2 * b + 1)) (Ioi 0) := by
    refine ⟨hf_cont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (∫⁻ b, ‖b * g b / (2 * s + 2 * b + 1)‖ₑ ∂μ) =
        ∫⁻ b, ENNReal.ofReal (b * g b / (2 * s + 2 * b + 1)) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hf_nn] with b hb0
      rw [Real.enorm_eq_ofReal hb0]
    rw [hnorm]
    exact lt_of_le_of_lt hbound_enn ENNReal.ofReal_lt_top
  have hB_int_nn : 0 ≤ ∫ a in Ioi (0:ℝ), B a := integral_nonneg_of_ae hB_nn
  have hmain : (∫ b in Ioi (0:ℝ), b * g b / (2 * s + 2 * b + 1)) ≤ ∫ a in Ioi (0:ℝ), B a := by
    rw [← ENNReal.ofReal_le_ofReal_iff hB_int_nn, ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
    exact hbound_enn
  have hsub : Ioc (1:ℝ) 2 ⊆ Ioi 0 := fun _ h => lt_trans zero_lt_one h.1
  have hj : IntegrableOn g (Ioc (1:ℝ) 2) :=
    ((hc.mono (fun _ h => lt_of_lt_of_le zero_lt_one h.1)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h12 : (1 / (2 * s + 3)) * (∫ b in (1:ℝ)..2, g b) ≤
      ∫ b in Ioi (0:ℝ), b * g b / (2 * s + 2 * b + 1) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2), ← integral_const_mul]
    refine (setIntegral_mono_on (hj.const_mul _) (hf_int.mono_set hsub) measurableSet_Ioc
      fun b hb12 => ?_).trans (setIntegral_mono_set hf_int hf_nn (Eventually.of_forall hsub))
    have hgb := hg b (hsub hb12)
    have hrat : 1 / (2 * s + 3) ≤ b / (2 * s + 2 * b + 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith [hb12.1])]
      nlinarith [hb12.1]
    have := mul_le_mul_of_nonneg_right hrat hgb
    linarith [show b * g b / (2 * s + 2 * b + 1) = b / (2 * s + 2 * b + 1) * g b by ring]
  exact ⟨hf_int, h12, hmain⟩

end Resolvent

namespace Tilt.Model

open Fock Resolvent

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [Nonempty I] [Nonempty E]
    (P : Model I E) {s : ℝ} (hs : 0 < s) (he : ∀ i, P.p i = s)

include hs he in
theorem difference_triangle (hi : IntegrableOn (P.difference hs) (Ioi 0)) :
    IntegrableOn (fun b => b * P.gap s b / (2 * s + 2 * b + 1)) (Ioi 0) ∧
    (1 / (2 * s + 3)) * (∫ b in (1:ℝ)..2, P.gap s b) ≤
      ∫ b in Ioi (0:ℝ), b * P.gap s b / (2 * s + 2 * b + 1) ∧
    (∫ b in Ioi (0:ℝ), b * P.gap s b / (2 * s + 2 * b + 1)) ≤
      ∫ a in Ioi (0:ℝ), P.difference hs a :=
  triangle_slope_factor hs (fun _ => P.difference_bound hs) (fun _ => P.difference_ode hs he)
    (fun _ hb => (P.gap_sign he hb).1) (fun _ => P.remainder_nn) (P.gap_cont hs) hi

include hs he in
theorem slope_triangle :
    IntegrableOn (fun b => b * P.gap s b / (2 * s + 2 * b + 1)) (Ioi 0) ∧
    (1 / (2 * s + 3)) * (∫ b in (1:ℝ)..2, P.gap s b) ≤
      ∫ b in Ioi (0:ℝ), b * P.gap s b / (2 * s + 2 * b + 1) ∧
    (∫ b in Ioi (0:ℝ), b * P.gap s b / (2 * s + 2 * b + 1)) ≤
      log (R P.v) - deriv (logMoment P.v) s := by
  obtain ⟨hi, hlog⟩ := P.difference_log hs
  obtain ⟨hf, h12, hmain⟩ := P.difference_triangle hs he hi
  have hh : ∀ᵐ z ∂P.ν, logForm (P.jac z) ≤ log (R P.v) - Y P.v z :=
    P.aeν.mono fun _ hz => P.scaled_log hz
  have ht := integral_mono_ae P.log_int ((integrable_const _).sub P.Y_int) hh
  rw [integral_sub' (integrable_const _) P.Y_int, integral_const, probReal_univ, one_smul] at ht
  rw [P.moment_slope hs he]
  exact ⟨hf, h12, by linarith⟩

end Tilt.Model

namespace Fock

open Resolvent

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [Nonempty I] [Nonempty E]
    {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ k, star (v i k) * v j k) (hd : PositiveDiag M)

include hv hd in
theorem resolved_triangle {s : ℝ} (hs : 0 < s) :
    let g (b : ℝ) := Fintype.card I * Stoch.mean s b -
      ∑ i, (∫ z, gauss z * ‖value v z‖^(2*s) / (‖herm (v i) z‖^2/(M i i).re+b)^2) /
        (∫ z, gauss z * ‖value v z‖^(2*s))
    let G := ∫ b in (1:ℝ)..2, g b
    let T := ∫ b in Ioi (0:ℝ), b * g b / (2 * s + 2 * b + 1)
    (∀ b, 0 < b → 0 ≤ g b) ∧
    IntegrableOn (fun b => b * g b / (2 * s + 2 * b + 1)) (Ioi 0) ∧
    0 ≤ G ∧ (0 < G ↔ ¬Diag M) ∧
    0 ≤ T ∧ (0 < T ↔ ¬Diag M) ∧
    1 / (2 * s + 3) * G ≤ T ∧
    T ≤ log (R v) - deriv (logMoment v) s ∧
    (Diag M → deriv (logMoment v) s = log (R v)) := by
  let P : Tilt.Model I E := ⟨M, v, hv, hd, fun _ => s, fun _ => hs⟩
  have he (i) : P.p i = s := rfl
  have hh := P.gap_total he hs
  obtain ⟨hf, h12, hmain⟩ := P.slope_triangle hs he
  have hT_nn : 0 ≤ ∫ b in Ioi (0:ℝ), b * P.gap s b / (2 * s + 2 * b + 1) :=
    (mul_nonneg (by positivity) hh.1).trans h12
  have hT_pos : (0 < ∫ b in Ioi (0:ℝ), b * P.gap s b / (2 * s + 2 * b + 1)) ↔ ¬Diag M := by
    refine ⟨fun hpos hdiag => ?_, fun hnd =>
      lt_of_lt_of_le (mul_pos (by positivity) (hh.2.mpr hnd)) h12⟩
    have h0 := ((diagonal_slope v hv hd hdiag).2.1 s hs).1
    linarith
  have ht : (∀ b, 0 < b → 0 ≤ P.gap s b) ∧
      IntegrableOn (fun b => b * P.gap s b / (2 * s + 2 * b + 1)) (Ioi 0) ∧
      0 ≤ (∫ b in (1:ℝ)..2, P.gap s b) ∧ ((0 < ∫ b in (1:ℝ)..2, P.gap s b) ↔ ¬Diag M) ∧
      0 ≤ (∫ b in Ioi (0:ℝ), b * P.gap s b / (2 * s + 2 * b + 1)) ∧
      ((0 < ∫ b in Ioi (0:ℝ), b * P.gap s b / (2 * s + 2 * b + 1)) ↔ ¬Diag M) ∧
      1 / (2 * s + 3) * (∫ b in (1:ℝ)..2, P.gap s b) ≤
        (∫ b in Ioi (0:ℝ), b * P.gap s b / (2 * s + 2 * b + 1)) ∧
      (∫ b in Ioi (0:ℝ), b * P.gap s b / (2 * s + 2 * b + 1)) ≤ log (R v) - deriv (logMoment v) s ∧
      (Diag M → deriv (logMoment v) s = log (R v)) :=
    ⟨fun _ hb => (P.gap_sign he hb).1, hf, hh.1, hh.2, hT_nn, hT_pos, h12, hmain,
      fun h => ((diagonal_slope v hv hd h).2.1 s hs).1⟩
  simp only [P.gap_explicit, P.weight_const he, mixedMass, show P.p = fun _ => s from rfl,
    mixed_const] at ht
  exact ht

end Fock

end PateAllOrders

end
