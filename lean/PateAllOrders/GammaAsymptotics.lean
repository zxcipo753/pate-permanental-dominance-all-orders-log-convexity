module

public import PateAllOrders.Polar
public import PateAllOrders.MixedLaws
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

noncomputable section

namespace PateAllOrders

open Finset MeasureTheory Filter Set Real
open scoped Classical Topology Real

namespace Fock

variable {I E : Type} [Fintype I] [Fintype E]

theorem volumeIoiPow_integral (n : ℕ) (f : ℝ → ℝ) :
    (∫ r : Ioi (0 : ℝ), f r ∂Measure.volumeIoiPow n) =
      ∫ r in Ioi (0 : ℝ), r ^ n * f r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
    ((measurable_subtype_coe.pow_const n).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi fun a => Real.toNNReal (a ^ n) • f a]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le n), smul_eq_mul]

theorem finrank_ballSpace (E : Type) [Fintype E] :
    Module.finrank ℝ (BallSpace E) = 2 * Fintype.card E := by
  rw [(eucl E).symm.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype,
    sum_const, card_univ, smul_eq_mul, Complex.finrank_real_complex, mul_comm]

theorem radius_rpow_moment [Nonempty E] {s : ℝ} (hs : -(Fintype.card E : ℝ) < s) :
    (∫ z : E → ℂ, gauss z * (radiusSq z) ^ s) =
      Real.Gamma (Fintype.card E + s) / Real.Gamma (Fintype.card E) := by
  let d := Fintype.card E
  have hd : 0 < d := Fintype.card_pos
  have hdim : Module.finrank ℝ (BallSpace E) - 1 = 2 * d - 1 := by
    rw [finrank_ballSpace E]
  have hrad (t : ℝ) (ht : -(d : ℝ) < t) :
      (∫ z : E → ℂ, gauss z * (radiusSq z) ^ t) =
        (area E).real Set.univ / π ^ d * ((1 / 2 : ℝ) * Real.Gamma (d + t)) := by
    let b (r : ℝ) := Real.exp (-(r ^ 2)) / π ^ d * (r ^ 2) ^ t
    have hsep := polar_separate (E := E) (fun z => gauss z * (radiusSq z) ^ t) (fun _ => 1) b
      (fun x r => by rw [gauss_radius, scaled_radius, one_mul])
    rw [integral_const, smul_eq_mul, mul_one, hdim, volumeIoiPow_integral] at hsep
    have hint : (∫ r in Ioi (0 : ℝ), r ^ (2 * d - 1) * b r) =
        (1 / π ^ d) * ∫ r in Ioi (0 : ℝ), r ^ ((2 * d - 1 : ℕ) + 2 * t) * Real.exp (-(r ^ (2 : ℝ))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr0 : 0 < r := hr
      unfold b
      rw [← Real.rpow_natCast r (2 * d - 1), Real.rpow_add hr0, Real.rpow_two,
        ← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le, show (2 : ℕ) = (2 : ℝ) by norm_num]
      ring
    have hq : (-1 : ℝ) < (2 * d - 1 : ℕ) + 2 * t := by
      have hcast : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [hcast]
      linarith
    have hgam := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (2 * d - 1 : ℕ) + 2 * t)
      (by norm_num) hq
    have harg : (((2 * d - 1 : ℕ) : ℝ) + 2 * t + 1) / 2 = (d : ℝ) + t := by
      have hcast : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [hcast]
      ring
    rw [harg] at hgam
    rw [hsep, hint, hgam]
    ring
  have h0 := hrad 0 (by linarith [show (0 : ℝ) < d by positivity])
  simp only [rpow_zero, mul_one, gauss_total, add_zero] at h0
  have h1 := hrad s hs
  have hgd : 0 < Real.Gamma (d : ℝ) := Gamma_pos_of_pos (by positivity)
  have hc : (area E).real Set.univ / π ^ d * (1 / 2) = 1 / Real.Gamma (d : ℝ) := by
    have : (area E).real Set.univ / π ^ d * (1 / 2) * Real.Gamma (d : ℝ) = 1 := by
      linarith [h0]
    exact eq_one_div_of_mul_eq_one_left this
  calc
    (∫ z : E → ℂ, gauss z * (radiusSq z) ^ s)
        = ((area E).real Set.univ / π ^ d * (1 / 2)) * Real.Gamma (d + s) := by linarith [h1]
    _ = Real.Gamma (d + s) / Real.Gamma (d : ℝ) := by rw [hc, one_div_mul_eq_div]

theorem polar_ray_moment [Nonempty E] (v : I → E → ℂ) (α : I → ℝ) (ha : ∀ i, 0 < α i)
    {t : ℝ} (ht : 0 ≤ t) :
    let A := ∑ i, α i
    let W (z : E → ℂ) := ∏ i, (‖herm (v i) z‖ ^ 2) ^ (α i)
    mixedMass v (fun i => t * α i) =
      (Real.Gamma (Fintype.card E + t * A) / Real.Gamma (Fintype.card E)) *
        ((∫ x : Dir E, (W x.val.ofLp) ^ t ∂area E) / (area E).real Set.univ) := by
  intro A W
  have hA : 0 ≤ t * A := mul_nonneg ht (sum_nonneg fun i _ => (ha i).le)
  let b (r : ℝ) := Real.exp (-(r ^ 2)) / π ^ Fintype.card E * (r ^ 2) ^ (t * A)
  have h1 := polar_separate (E := E) (productWeight v (fun i => t * α i))
    (fun x => (W x.val.ofLp) ^ t) b (fun x r => by
      have hex : (r • x.val).ofLp = fun j => (r : ℂ) * x.val.ofLp j := by
        funext j; exact Complex.real_smul
      have hW : (∏ i, (‖herm (v i) (r • x.val).ofLp‖ ^ 2) ^ (t * α i)) =
          (r ^ 2) ^ (t * A) * (W x.val.ofLp) ^ t := by
        have hi (i : I) : ‖herm (v i) (r • x.val).ofLp‖ ^ 2 =
            r ^ 2 * ‖herm (v i) x.val.ofLp‖ ^ 2 := by
          have hl : herm (v i) (r • x.val).ofLp = (r : ℂ) * herm (v i) x.val.ofLp := by
            rw [hex]; exact herm_smul_right (r : ℂ) (v i) x.val.ofLp
          rw [hl, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        simp_rw [hi, Real.mul_rpow (sq_nonneg r) (sq_nonneg _), prod_mul_distrib]
        congr 1
        · rw [← Real.rpow_sum_of_nonneg (sq_nonneg r) (fun i _ => mul_nonneg ht (ha i).le),
            ← mul_sum]
        · unfold W
          rw [← Real.finsetProd_rpow _ _ (fun i _ => rpow_nonneg (sq_nonneg _) _)]
          refine prod_congr rfl fun i _ => ?_
          rw [← Real.rpow_mul (sq_nonneg _), mul_comm (α i) t]
      rw [productWeight, gauss_radius, scaled_radius, hW]
      unfold b
      ring)
  have h2 := polar_separate (E := E) (fun z => gauss z * (radiusSq z) ^ (t * A)) (fun _ => 1) b
    (fun x r => by rw [gauss_radius, scaled_radius, one_mul])
  rw [radius_rpow_moment (by linarith [show (0 : ℝ) < Fintype.card E by positivity]),
    integral_const, smul_eq_mul, mul_one] at h2
  have hp := area_pos E
  rw [mixedMass, h1]
  have hrad : (∫ r : Ioi (0 : ℝ), b r ∂Measure.volumeIoiPow (Module.finrank ℝ (BallSpace E) - 1)) =
      (Real.Gamma (Fintype.card E + t * A) / Real.Gamma (Fintype.card E)) /
        (area E).real Set.univ := by
    rw [eq_div_iff hp.ne', mul_comm]
    exact h2.symm
  rw [hrad]
  ring

end Fock

namespace GammaAsymp

theorem log_Gamma_mono : MonotoneOn (fun x => Real.log (Real.Gamma x)) (Ici 2) := by
  intro x hx y hy hxy
  have hc := Real.convexOn_log_Gamma
  have h1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := zero_lt_one
  have h2 : (2 : ℝ) ∈ Ioi (0 : ℝ) := by norm_num
  have hx' : x ∈ Ioi (0 : ℝ) := lt_of_lt_of_le (by norm_num) hx
  have hy' : y ∈ Ioi (0 : ℝ) := lt_of_lt_of_le (by norm_num) hy
  have hx2 : (2 : ℝ) ≤ x := hx
  have hy2 : (2 : ℝ) ≤ y := hy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hs1 := hc.secant_mono h1 h2 hy' (by norm_num) (by linarith) (le_trans hx hlt.le)
  have hs2 := hc.secant_mono hy' h1 hx' (by linarith) (by linarith) (by linarith : (1 : ℝ) ≤ x)
  simp only [Function.comp_apply, Real.Gamma_one, Real.Gamma_two, Real.log_one, sub_self,
    zero_div] at hs1 hs2
  have hflip1 : (0 - Real.log (Real.Gamma y)) / (1 - y) = (Real.log (Real.Gamma y) - 0) / (y - 1) := by
    have : y - 1 ≠ 0 := by linarith
    have : 1 - y ≠ 0 := by linarith
    field_simp
    ring
  have hflip2 : (Real.log (Real.Gamma x) - Real.log (Real.Gamma y)) / (x - y) =
      (Real.log (Real.Gamma y) - Real.log (Real.Gamma x)) / (y - x) := by
    have : x - y ≠ 0 := by linarith
    have : y - x ≠ 0 := by linarith
    field_simp
    ring
  rw [hflip1, hflip2] at hs2
  have hnn : 0 ≤ (Real.log (Real.Gamma y) - Real.log (Real.Gamma x)) / (y - x) := hs1.trans hs2
  exact sub_nonneg.mp ((div_nonneg_iff.mp hnn).resolve_right (fun h => by linarith)).1

theorem log_stirlingSeq_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Real.sqrt π) ≤ Real.log (Stirling.stirlingSeq n) ∧
    Real.log (Stirling.stirlingSeq n) ≤ Real.log (Stirling.stirlingSeq 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hanti := Stirling.log_stirlingSeq'_antitone
  have htend : Tendsto (fun j => Real.log (Stirling.stirlingSeq (j + 1))) atTop
      (𝓝 (Real.log (Real.sqrt π))) :=
    (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1))
  refine ⟨le_of_tendsto htend (eventually_atTop.mpr ⟨k, fun j hj => hanti hj⟩),
    hanti (Nat.zero_le k)⟩

private theorem hasDerivAt_xlogx_sub {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t => t * Real.log t - t) (Real.log x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log hx)
  have h2 := h1.sub (hasDerivAt_id x)
  have hval : 1 * Real.log x + x * x⁻¹ - 1 = Real.log x := by
    rw [one_mul, mul_inv_cancel₀ hx, add_sub_cancel_right]
  rwa [hval] at h2

theorem xlogx_sub_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a * Real.log a - a ≤ b * Real.log b - b := by
  have hmono : MonotoneOn (fun t => t * Real.log t - t) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx => (hasDerivAt_xlogx_sub (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx => (hasDerivAt_xlogx_sub (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    rw [(hasDerivAt_xlogx_sub (by linarith [(interior_subset hx).1])).deriv]
    exact Real.log_nonneg (le_trans ha (interior_subset hx).1)
  exact hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

theorem xlogx_sub_step {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hba : b ≤ a + 1) :
    (b * Real.log b - b) - (a * Real.log a - a) ≤ Real.log b := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [Real.log_nonneg ha]
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun t => t * Real.log t - t) Real.log hlt
    (fun x hx => (hasDerivAt_xlogx_sub (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => hasDerivAt_xlogx_sub (by linarith [hx.1]))
  have hc_pos : 0 < c := by linarith [hc.1]
  have hlogc : Real.log c ≤ Real.log b := Real.log_le_log hc_pos hc.2.le
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hce
  have hlogb_nn : 0 ≤ Real.log b := Real.log_nonneg (le_trans ha hab)
  nlinarith

theorem log_Gamma_stirling_bounds {x : ℝ} (hx : 2 ≤ x) :
    |Real.log (Real.Gamma x) - (x * Real.log x - x)| ≤ 3 * Real.log x + 4 := by
  let n := Nat.floor x
  have hn2 : 2 ≤ n := Nat.le_floor hx
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn1 : 1 ≤ n := by omega
  have hnp : (0 : ℝ) < n := by positivity
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogn_le : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log hnp hnx
  have hupper : Real.log (Real.Gamma x) ≤ Real.log (n.factorial : ℝ) := by
    have h1 := log_Gamma_mono hx (show (2 : ℝ) ≤ (n : ℝ) + 1 by linarith) hxn.le
    dsimp only at h1
    rwa [Real.Gamma_nat_eq_factorial] at h1
  have hlower : Real.log (n.factorial : ℝ) - Real.log (n : ℝ) ≤ Real.log (Real.Gamma x) := by
    have h1 := log_Gamma_mono (show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2) hx hnx
    dsimp only at h1
    have hfac : Real.Gamma (n : ℝ) * (n : ℝ) = (n.factorial : ℝ) := by
      rw [mul_comm, ← Real.Gamma_add_one hnp.ne', Real.Gamma_nat_eq_factorial]
    have hlogfac : Real.log (n.factorial : ℝ) = Real.log (Real.Gamma (n : ℝ)) + Real.log (n : ℝ) := by
      rw [← hfac, Real.log_mul (Gamma_pos_of_pos hnp).ne' hnp.ne']
    linarith
  have hst := Stirling.log_stirlingSeq_formula n
  rw [Real.log_div hnp.ne' (exp_pos 1).ne', Real.log_exp] at hst
  have hlog2n : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log (n : ℝ) :=
    Real.log_mul (by norm_num) hnp.ne'
  rw [hlog2n] at hst
  obtain ⟨hst_lo, hst_hi⟩ := log_stirlingSeq_bounds hn1
  have hpi_lo : 0 ≤ Real.log (Real.sqrt π) := by
    apply Real.log_nonneg
    rw [Real.le_sqrt zero_le_one Real.pi_pos.le]
    linarith [Real.pi_gt_three]
  have hs1_hi : Real.log (Stirling.stirlingSeq 1) ≤ 1 := by
    rw [Stirling.stirlingSeq_one, Real.log_div (exp_pos 1).ne' (Real.sqrt_pos.mpr (by norm_num)).ne',
      Real.log_exp]
    have : 0 ≤ Real.log (Real.sqrt 2) := Real.log_nonneg (by
      rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num)
    linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hstep1 := xlogx_sub_mono (by exact_mod_cast hn1 : (1 : ℝ) ≤ n) hnx
  have hstep2 := xlogx_sub_step (by exact_mod_cast hn1 : (1 : ℝ) ≤ n) hnx hxn.le
  rw [abs_le]
  constructor <;> linarith

theorem tendsto_log_Gamma_linear {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    Tendsto (fun t : ℝ => (Real.log (Real.Gamma (c + t * a)) - t * a * Real.log t) / t)
      atTop (𝓝 (a * Real.log a - a)) := by
  have hlin_top : Tendsto (fun t : ℝ => c + t * a) atTop atTop :=
    tendsto_atTop_add_const_left atTop c (tendsto_id.atTop_mul_const ha)
  have hmain : Tendsto (fun t : ℝ =>
      ((c + t * a) * Real.log (c + t * a) - (c + t * a) - t * a * Real.log t) / t)
      atTop (𝓝 (a * Real.log a - a)) := by
    have h1 : Tendsto (fun t : ℝ => a * Real.log (c / t + a)) atTop (𝓝 (a * Real.log a)) := by
      have ht : Tendsto (fun t : ℝ => c / t + a) atTop (𝓝 (0 + a)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
      rw [zero_add] at ht
      exact tendsto_const_nhds.mul ((Real.continuousAt_log ha.ne').tendsto.comp ht)
    have h2 : Tendsto (fun t : ℝ => c * Real.log (c + t * a) / t) atTop (𝓝 0) := by
      have hlogt : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hcomp : Tendsto (fun t : ℝ => (Real.log (c + t * a) / (c + t * a)) * ((c + t * a) / t))
          atTop (𝓝 (0 * a)) := by
        refine (hlogt.comp hlin_top).mul ?_
        have : Tendsto (fun t : ℝ => c / t + a) atTop (𝓝 (0 + a)) :=
          (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
        rw [zero_add] at this
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp
      rw [zero_mul] at hcomp
      have hmul := hcomp.const_mul c
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hpos : 0 < c + t * a := by positivity
      field_simp
    have h3 : Tendsto (fun t : ℝ => c / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hcomb := ((h1.add h2).sub h3).sub (tendsto_const_nhds (x := a))
    rw [add_zero, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hpos : 0 < c + t * a := by positivity
    have hdiv : c + t * a = t * (c / t + a) := by field_simp
    rw [hdiv, Real.log_mul ht.ne' (by positivity : 0 < c / t + a).ne']
    field_simp
    ring
  have herr : Tendsto (fun t : ℝ =>
      (Real.log (Real.Gamma (c + t * a)) - ((c + t * a) * Real.log (c + t * a) - (c + t * a))) / t)
      atTop (𝓝 0) := by
    have hbound : Tendsto (fun t : ℝ => (3 * Real.log (c + t * a) + 4) / t) atTop (𝓝 0) := by
      have hlogt : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h1 : Tendsto (fun t : ℝ => 3 * (Real.log (c + t * a) / (c + t * a)) * ((c + t * a) / t))
          atTop (𝓝 (3 * 0 * a)) := by
        refine ((hlogt.comp hlin_top).const_mul 3).mul ?_
        have : Tendsto (fun t : ℝ => c / t + a) atTop (𝓝 (0 + a)) :=
          (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
        rw [zero_add] at this
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp
      have h2 : Tendsto (fun t : ℝ => (4 : ℝ) / t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hsum := h1.add h2
      simp only [mul_zero, zero_mul, add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hpos : 0 < c + t * a := by positivity
      field_simp
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_ge_atTop (max 1 (2 / a))] with t ht
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hta : 2 ≤ t * a := by
      have := le_trans (le_max_right _ _) ht
      rwa [div_le_iff₀ ha] at this
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0]
    exact div_le_div_of_nonneg_right (log_Gamma_stirling_bounds (by linarith)) ht0.le
  have hadd := hmain.add herr
  rw [add_zero] at hadd
  refine hadd.congr fun t => ?_
  ring

theorem tendsto_log_Gamma_prefactor {I : Type} [Fintype I] [Nonempty I] {c : ℝ} (hc : 0 < c)
    (α : I → ℝ) (ha : ∀ i, 0 < α i) :
    let A := ∑ i, α i
    Tendsto (fun t : ℝ =>
      (Real.log (Real.Gamma (c + t * A) / Real.Gamma c) -
        ∑ i, Real.log (Real.Gamma (1 + t * α i))) / t)
      atTop (𝓝 (Real.log (A ^ A / ∏ i, (α i) ^ (α i)))) := by
  intro A
  have hA : 0 < A := sum_pos (fun i _ => ha i) univ_nonempty
  have h1 := tendsto_log_Gamma_linear hc hA
  have h2 := tendsto_finsetSum univ fun i _ => tendsto_log_Gamma_linear zero_lt_one (ha i)
  have h3 : Tendsto (fun t : ℝ => Real.log (Real.Gamma c) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hcomb := (h1.sub h2).sub h3
  have hlim : (A * Real.log A - A) - (∑ i, (α i * Real.log (α i) - α i)) - 0 =
      Real.log (A ^ A / ∏ i, (α i) ^ (α i)) := by
    rw [sum_sub_distrib, show (∑ i, α i) = A from rfl,
      Real.log_div (rpow_pos_of_pos hA A).ne' (prod_pos fun i _ => rpow_pos_of_pos (ha i) _).ne',
      Real.log_rpow hA, Real.log_prod (fun i _ => (rpow_pos_of_pos (ha i) _).ne')]
    simp_rw [fun i => Real.log_rpow (ha i)]
    ring
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hgc : Real.Gamma c ≠ 0 := (Gamma_pos_of_pos hc).ne'
  have hgA : Real.Gamma (c + t * A) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  rw [Real.log_div hgA hgc, ← sum_div, ← sub_div, ← sub_div, sum_sub_distrib]
  have hsum : (∑ i, t * α i * Real.log t) = t * A * Real.log t := by
    simp only [A, mul_sum, sum_mul]
  rw [hsum]
  ring

theorem gamma_ratio_log_bound {m : ℕ} (hm : 0 < m) :
    ∃ C : ℝ, ∀ s : ℝ, 2 ≤ s →
      Real.log ((m : ℝ) ^ ((m : ℝ) * s) * Real.Gamma (1 + s) ^ m /
        Real.Gamma (1 + (m : ℝ) * s)) ≤ C * Real.log s := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨20 * m + 20 + 6 * Real.log m, fun s hs => ?_⟩
  have hs0 : 0 < s := by linarith
  have h1s : 2 ≤ 1 + s := by linarith
  have h1ms : 2 ≤ 1 + (m : ℝ) * s := by nlinarith
  have hlogs_pos : 0 < Real.log s := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log s := Real.log_le_log (by norm_num) hs
  have hlog2_pos : 1/2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hb1 := (abs_le.mp (log_Gamma_stirling_bounds h1s)).2
  have hb2 := (abs_le.mp (log_Gamma_stirling_bounds h1ms)).1
  have hlog_lhs : Real.log ((m : ℝ) ^ ((m : ℝ) * s) * Real.Gamma (1 + s) ^ m /
      Real.Gamma (1 + (m : ℝ) * s)) =
      (m : ℝ) * s * Real.log m + m * Real.log (Real.Gamma (1 + s)) -
        Real.log (Real.Gamma (1 + (m : ℝ) * s)) := by
    rw [Real.log_div (mul_pos (rpow_pos_of_pos hm_pos _)
        (pow_pos (Gamma_pos_of_pos (by linarith)) _)).ne'
        (Gamma_pos_of_pos (by linarith)).ne',
      Real.log_mul (rpow_pos_of_pos hm_pos _).ne'
        (pow_pos (Gamma_pos_of_pos (by linarith)) _).ne',
      Real.log_rpow hm_pos, Real.log_pow]
  rw [hlog_lhs]
  have h1s_le : 1 + s ≤ 2 * s := by linarith
  have hlog1s : Real.log (1 + s) ≤ Real.log s + 1 := by
    calc Real.log (1 + s) ≤ Real.log (2 * s) := Real.log_le_log (by linarith) h1s_le
    _ = Real.log 2 + Real.log s := Real.log_mul (by norm_num) hs0.ne'
    _ ≤ Real.log s + 1 := by linarith [Real.log_two_lt_d9]
  have hlog1s_diff : (1 + s) * Real.log (1 + s) - (1 + s) - (s * Real.log s - s) ≤ Real.log (1 + s) :=
    xlogx_sub_step (by linarith) (by linarith) (by linarith)
  have hlog1ms_ge : ((m : ℝ) * s) * Real.log ((m : ℝ) * s) - (m : ℝ) * s ≤
      (1 + (m : ℝ) * s) * Real.log (1 + (m : ℝ) * s) - (1 + (m : ℝ) * s) :=
    xlogx_sub_mono (by nlinarith) (by linarith)
  have hlogms_eq : Real.log ((m : ℝ) * s) = Real.log m + Real.log s :=
    Real.log_mul hm_pos.ne' hs0.ne'
  rw [hlogms_eq] at hlog1ms_ge
  have hlog1ms_le : Real.log (1 + (m : ℝ) * s) ≤ Real.log m + Real.log s + 1 := by
    have hle : 1 + (m : ℝ) * s ≤ 2 * ((m : ℝ) * s) := by nlinarith
    calc Real.log (1 + (m : ℝ) * s) ≤ Real.log (2 * ((m : ℝ) * s)) :=
          Real.log_le_log (by linarith) hle
    _ = Real.log 2 + (Real.log m + Real.log s) := by
          rw [Real.log_mul (by norm_num) (mul_pos hm_pos hs0).ne', hlogms_eq]
    _ ≤ Real.log m + Real.log s + 1 := by linarith [Real.log_two_lt_d9]
  have h1_le_2logs : (1 : ℝ) ≤ 2 * Real.log s := by linarith
  have hlogm_nn : 0 ≤ Real.log m := Real.log_nonneg hm_ge1
  have hm_hb1 : (m : ℝ) * Real.log (Real.Gamma (1 + s)) ≤
      (m : ℝ) * (s * Real.log s - s) + 4 * (m : ℝ) * Real.log s + 8 * (m : ℝ) := by
    have hstep : Real.log (Real.Gamma (1 + s)) ≤ (s * Real.log s - s) + 4 * Real.log s + 8 := by
      linarith
    have := mul_le_mul_of_nonneg_left hstep hm_pos.le
    linarith
  have hm_one : (m : ℝ) ≤ 2 * (m : ℝ) * Real.log s := by
    have := mul_le_mul_of_nonneg_left h1_le_2logs hm_pos.le
    linarith
  have hlogm_one : Real.log m ≤ 2 * Real.log m * Real.log s := by
    have := mul_le_mul_of_nonneg_left h1_le_2logs hlogm_nn
    linarith
  linarith

end GammaAsymp

end PateAllOrders

end
