module

public import PateAllOrders.RadialBonus

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Real

def kappaUnif (s : ℝ) := 1 / (4 * (1 + s + s^2))
def highCoeff (s : ℝ) := (7 * s - 3) / (24 * (s + 1))

def bonusFor (K : ℝ → ℝ) (s u : ℝ) :=
  s * profit s u - s^2 * (u * shape s u) - fee s u - s^2 * K s

def bonusUnif (s u : ℝ) := bonusFor kappaUnif s u
def bonusHigh (s u : ℝ) := bonusFor (fun t => highCoeff t / t^2) s u

variable {s u a b : ℝ}

theorem kappaUnif_pos (hs : 0 < s) : 0 < kappaUnif s := by
  unfold kappaUnif
  positivity

theorem highCoeff_pos (hs : 1 ≤ s) : 0 < highCoeff s := by
  unfold highCoeff
  have : 0 < 7 * s - 3 := by linarith
  have : 0 < s + 1 := by linarith
  positivity

theorem highCoeff_eq (hs : 0 < s) : 5 * rho s / 12 - 1 / 8 = highCoeff s := by
  unfold rho highCoeff
  field_simp
  ring

theorem highCoeff_ge_kappaUnif (hs : 1 ≤ s) : s^2 * kappaUnif s ≤ highCoeff s := by
  unfold kappaUnif highCoeff
  have h1 : 0 < 4 * (1 + s + s^2) := by positivity
  have h2 : 0 < 24 * (s + 1) := by positivity
  rw [mul_one_div, div_le_div_iff₀ h1 h2]
  have hq : 0 ≤ (s - 1) * ((s - 1/2)^2 + 11/4) := mul_nonneg (by linarith) (by positivity)
  nlinarith

theorem rho_sq_div_three_ge (hs : 0 < s) : s^2 * kappaUnif s ≤ (rho s)^2 / 3 := by
  unfold kappaUnif rho
  have h1 : 0 < 4 * (1 + s + s^2) := by positivity
  have h2 : 0 < (s + 1)^2 * 3 := by positivity
  rw [mul_one_div, div_pow, div_div, div_le_div_iff₀ h1 h2]
  nlinarith [sq_nonneg (s * (1 - s))]

theorem margin_high (hs : 1 ≤ s) (hu : 0 < u) (hb' : b < a)
    (hbig : 1/2 < a → u < s) : highCoeff s < margin s u a b := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hr := rho_pos hs0
  have hτ := tau_pos hs0.le
  rw [← highCoeff_eq hs0, margin]
  have hD : -rho s / 12 ≤ correction s u := by
    unfold correction
    split
    next h =>
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [mul_nonneg hr.le (show 0 ≤ s - u + tau s by linarith)]
    next =>
      have hl := div_nonpos_of_nonpos_of_nonneg (by linarith : 1 - s ≤ 0) hu.le
      nlinarith
  rcases le_or_gt a (1/2) with he | he
  · rw [max_eq_right (by linarith : a - 1/2 ≤ 0)]
    have h2 : -1/8 < (a - 1/2) * (a + b) := by
      rcases he.eq_or_lt with rfl | h
      · norm_num
      · nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr hb'), sq_nonneg (a - 1/4)]
    linarith
  · rw [max_eq_left (by linarith : 0 ≤ a - 1/2)]
    nlinarith [mul_pos (sub_pos.mpr he) (sub_pos.mpr hb'),
      mul_pos (sub_pos.mpr (hbig he)) (sq_pos_of_pos (sub_pos.mpr he))]

private theorem ftau_pos (hs : 0 < s) :
    0 < rho s / 4 + (1/2 - rho s) * ((s + 3) / (2 * (s + 2))) *
      (tau s / (tau s + (s + 3))) - (1 + (1 - s) / tau s) / 12 := by
  have h1 : 0 < s + 1 := by linarith
  have h2 : 0 < s + 2 := by linarith
  have h3 : 0 < s^2 + 5 * s + 5 := by positivity
  have heq : rho s / 4 + (1/2 - rho s) * ((s + 3) / (2 * (s + 2))) *
      (tau s / (tau s + (s + 3))) - (1 + (1 - s) / tau s) / 12 =
      (s^5 + 8 * s^4 + 19 * s^3 + 10 * s^2 - 8 * s + 3) /
        (12 * (s + 1) * (s + 2) * (s^2 + 5 * s + 5)) := by
    unfold rho tau
    have ht : (s + 2) / (s + 1) + (s + 3) = (s^2 + 5 * s + 5) / (s + 1) := by
      field_simp; ring
    rw [ht]
    field_simp
    ring
  rw [heq]
  apply div_pos _ (by positivity)
  have hq : 0 < 10 * s^2 - 8 * s + 3 := by nlinarith [sq_nonneg (s - 2/5)]
  have hp : 0 < s^5 + 8 * s^4 + 19 * s^3 := by positivity
  linarith

theorem margin_low (hs : 0 < s) (ht : s < 1) (hu : 0 < u) (ha : 0 < a) (ha' : a < rho s)
    (hb : 0 < b) (hbt : b ≤ a * (1 - a / rho s))
    (hsmall : rho s * u / ((s + 2) * (2 + 2 * u / (s + 3))) ≤ rho s - a - b) :
    (rho s)^2 / 3 < margin s u a b := by
  have hr := rho_pos hs
  have hτ := tau_pos hs.le
  have hr_half : rho s < 1/2 := by
    unfold rho
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have ha_half : a < 1/2 := ha'.trans hr_half
  let c := rho s - a - b
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hsmall
  have hc_sq : rho s * (1 - a / rho s)^2 ≤ c := by
    have h1 : rho s * (1 - a / rho s)^2 = rho s - 2 * a + a^2 / rho s := by
      field_simp; ring
    have h2 : a * (1 - a / rho s) = a - a^2 / rho s := by field_simp
    dsimp only [c]
    linarith
  let x := Real.sqrt (c / rho s)
  have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
  have hx_sq : x^2 = c / rho s := Real.sq_sqrt (div_nonneg hc_pos.le hr.le)
  have h1ma_pos : 0 < 1 - a / rho s := sub_pos.mpr ((div_lt_one hr).mpr ha')
  have h1ma_le_x : 1 - a / rho s ≤ x := by
    have hsq : (1 - a / rho s)^2 ≤ x^2 := by
      rw [hx_sq, le_div_iff₀ hr, mul_comm]
      exact hc_sq
    nlinarith
  have ha_ge : rho s * (1 - x) ≤ a := by
    have := mul_le_mul_of_nonneg_left h1ma_le_x hr.le
    have hmul : rho s * (1 - a / rho s) = rho s - a := by field_simp
    linarith
  have hab_eq : a + b = rho s * (1 - x^2) := by
    have : rho s * x^2 = c := by rw [hx_sq, mul_div_cancel₀ _ hr.ne']
    dsimp only [c] at this
    linarith
  have hcubic : 7/12 < 1 - x + x^3 := by
    have hpoly : (1 - x + x^3) - 7/12 = (x - 7/12)^2 * (x + 7/6) + x / 48 + 17 / 864 := by ring
    have hterm : 0 ≤ (x - 7/12)^2 * (x + 7/6) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hquad : 7/12 * (rho s)^2 + (1/2 - rho s) * c < a * (a + b) + c / 2 := by
    have hab_pos : 0 < a + b := add_pos ha hb
    have hprod : (rho s)^2 * (1 - x - x^2 + x^3) ≤ a * (a + b) := by
      have h0 := mul_le_mul_of_nonneg_right ha_ge hab_pos.le
      rw [hab_eq] at h0 ⊢
      linarith
    have hcx : rho s * x^2 = c := by rw [hx_sq, mul_div_cancel₀ _ hr.ne']
    have hcx2 : (rho s)^2 * x^2 = rho s * c := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left hcubic (sq_pos_of_pos hr)]
  have hsmall' : rho s * ((s + 3) / (2 * (s + 2))) * (u / (u + (s + 3))) ≤ c := by
    refine le_trans (le_of_eq ?_) hsmall
    field_simp
    ring
  have hF_pos : 0 < rho s / 4 + (1/2 - rho s) * ((s + 3) / (2 * (s + 2))) *
      (u / (u + (s + 3))) + (if u < tau s then (s - u) / (12 * tau s)
        else -(1 + (1 - s) / u) / 12) := by
    split
    next hu' =>
      have hchord : (u / tau s) * (tau s / (tau s + (s + 3))) ≤ u / (u + (s + 3)) := by
        have hc := chord hu.le hτ (by positivity : 0 < s + 3)
        have h3 : 0 ≤ u * (tau s - u) / ((u + (s + 3)) * (tau s + (s + 3))) := by
          have : 0 ≤ tau s - u := by linarith
          positivity
        linarith
      have hA : 0 < rho s / 4 + s / (12 * tau s) := by positivity
      have hB : 0 < rho s / 4 + (1/2 - rho s) * ((s + 3) / (2 * (s + 2))) *
          (tau s / (tau s + (s + 3))) + (s - tau s) / (12 * tau s) := by
        have hft := ftau_pos hs
        have hdiff : (s - tau s) / (12 * tau s) = -(1 + (1 - s) / tau s) / 12 + 1 / (12 * tau s) := by
          field_simp; ring
        rw [hdiff]
        have : 0 < 1 / (12 * tau s) := by positivity
        linarith
      have hw1 : 0 < 1 - u / tau s := sub_pos.mpr ((div_lt_one hτ).mpr hu')
      have hw2 : 0 < u / tau s := div_pos hu hτ
      have hcomb := add_pos (mul_pos hw1 hA) (mul_pos hw2 hB)
      have hlin : (1 - u / tau s) * (s / (12 * tau s)) +
          (u / tau s) * ((s - tau s) / (12 * tau s)) = (s - u) / (12 * tau s) := by
        field_simp; ring
      have hterm : 0 ≤ (1/2 - rho s) * ((s + 3) / (2 * (s + 2))) :=
        mul_nonneg (by linarith) (by positivity)
      have hmono := mul_le_mul_of_nonneg_left hchord hterm
      nlinarith
    next hu' =>
      have hh : tau s ≤ u := le_of_not_gt hu'
      have h1 : tau s / (tau s + (s + 3)) ≤ u / (u + (s + 3)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h2 : (1 - s) / u ≤ (1 - s) / tau s :=
        div_le_div_of_nonneg_left (by linarith) hτ hh
      have hterm : 0 ≤ (1/2 - rho s) * ((s + 3) / (2 * (s + 2))) :=
        mul_nonneg (by linarith) (by positivity)
      have hmono := mul_le_mul_of_nonneg_left h1 hterm
      linarith [ftau_pos hs]
  have hcorr : correction s u = rho s * (if u < tau s then (s - u) / (12 * tau s)
      else -(1 + (1 - s) / u) / 12) := by
    unfold correction
    split <;> ring
  rw [margin, max_eq_right (by linarith : a - 1/2 ≤ 0)]
  have hident : rho s / 2 + (a - 1/2) * (a + b) + (s - u) * 0^2 - 2 * b * 0 =
      a * (a + b) + c / 2 := by
    dsimp only [c]; ring
  rw [hident, hcorr]
  have hF_mul := mul_pos hr hF_pos
  have hc_mul := mul_le_mul_of_nonneg_left hsmall' (by linarith : 0 ≤ 1/2 - rho s)
  nlinarith

theorem strict_unified_margin (hs : 0 < s) (hu : 0 < u) (ha : 0 < a) (ha' : a < rho s)
    (hb : 0 < b) (hb' : b < a) (hbt : b ≤ a * (1 - a / rho s))
    (hbig : 1/2 < a → u < s)
    (hsmall : rho s * u / ((s + 2) * (2 + 2 * u / (s + 3))) ≤ rho s - a - b) :
    s^2 * kappaUnif s < margin s u a b := by
  by_cases h1 : s < 1
  · exact (rho_sq_div_three_ge hs).trans_lt (margin_low hs h1 hu ha ha' hb hbt hsmall)
  · have hs1 : 1 ≤ s := le_of_not_gt h1
    exact (highCoeff_ge_kappaUnif hs1).trans_lt (margin_high hs1 hu hb' hbig)

theorem raw_margin_ge (hs : 0 < s) (hu : 0 < u) :
    margin s u (aval s u) (bval s u) ≤
      s * profit s u - s^2 * (u * shape s u) - fee s u := by
  unfold margin fee cost baseCost baseD hinge profit
  have h1 := shape_bound hs hu
  have h2 := cap_correction hs hu
  have h3 := beta_recurrence hs hu
  have h4 := gamma_gap hs hu
  linear_combination h1 + h2 - (1 - aval s u) * h3 + h4

theorem bonusUnif_pos (hs : 0 < s) (hu : 0 < u) : 0 < bonusUnif s u := by
  obtain ⟨ha, hb, _, hr⟩ := abc_pos hs hu
  have hc := cval_lower hs hu
  rw [cval_eq hs hu] at hc
  have hm := strict_unified_margin hs hu ha hr hb (ab_order hs hu).2.1
    (bval_tangent hs hu) (aval_threshold hs hu) hc
  unfold bonusUnif bonusFor
  linarith [raw_margin_ge hs hu]

theorem bonusHigh_pos (hs : 1 ≤ s) (hu : 0 < u) : 0 < bonusHigh s u := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hm := margin_high hs hu (ab_order hs0 hu).2.1 (aval_threshold hs0 hu)
  unfold bonusHigh bonusFor
  have heq : s^2 * (highCoeff s / s^2) = highCoeff s := by field_simp
  rw [heq]
  linarith [raw_margin_ge hs0 hu]

theorem bonusFor_eq_add (K : ℝ → ℝ) (s u : ℝ) :
    bonusFor K s u = bonus s u + s^2 * (kappa s - K s) := by
  unfold bonusFor bonus
  ring

theorem bonusFor_meas (K : ℝ → ℝ) (s : ℝ) : Measurable (bonusFor K s) := by
  have heq : bonusFor K s = fun u => bonus s u + s^2 * (kappa s - K s) :=
    funext (bonusFor_eq_add K s)
  rw [heq]
  exact (bonus_meas s).add measurable_const

end PateAllOrders.Radial

end
