module

public import Mathlib

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

def rho (s : ℝ) := s / (s+1)
def tau (s : ℝ) := (s+2)/(s+1)
def delta (s : ℝ) := (s^4+4*s^3-5*s+3)/(12*(s+2)*(s^2+5*s+5))
def coeff (s : ℝ) := rho s / s^2 * min (s/(12*tau s)) (delta s)
def kappa (s : ℝ) := if s < 1 then coeff s else 1/(12*s^2)
def eta (s u : ℝ) := rho s / (12*max u (tau s))
def correction (s u : ℝ) := if u < tau s then rho s*(s-u)/(12*tau s)
    else -rho s*(1+(1-s)/u)/12
def mainTerm (s u : ℝ) := (s+3)/(4*(s+2))*(u/(u+s+3))
def margin (s u a b : ℝ) := rho s/2 + (a-1/2)*(a+b) +
    (s-u)*(max (a-1/2) 0)^2 - 2*b*max (a-1/2) 0 + correction s u

variable {s u a b : ℝ}

theorem rho_pos (hs : 0 < s) : 0 < rho s := by unfold rho; positivity
theorem tau_pos (hs : 0 ≤ s) : 0 < tau s := by unfold tau; positivity
theorem rho_lt (hs : 0 < s) : rho s < 1 :=
  (div_lt_one (by positivity : 0 < s+1)).mpr (by linarith)

theorem delta_pos (hs : 0 ≤ s) (ht : s < 1) : 0 < delta s := by
  apply div_pos _ (by positivity)
  rw [show s^4+4*s^3-5*s+3 = (2*s-1)^2*(s+1)+s^4+2*(1-s) by ring]
  have : 0 < 1-s := by linarith
  positivity

theorem coeff_pos (hs : 0 < s) (ht : s < 1) : 0 < coeff s :=
  mul_pos (div_pos (rho_pos hs) (by positivity)) (lt_min
    (div_pos hs (mul_pos (by norm_num) (tau_pos hs.le))) (delta_pos hs.le ht))

theorem kappa_pos (hs : 0 < s) : 0 < kappa s := by
  unfold kappa
  split
  · exact coeff_pos hs ‹_›
  · positivity

theorem coeff_limit : Tendsto coeff (𝓝[>] 0) (𝓝 (1/24)) := by
  have hc : ContinuousAt (fun t : ℝ => t/(12*tau t)) 0 := by
    unfold tau
    fun_prop (disch := norm_num)
  have hd : ContinuousAt delta 0 := by
    unfold delta
    fun_prop (disch := norm_num)
  have he := hc.eventually_lt hd (by norm_num [delta,tau])
  have hl : ContinuousAt (fun t : ℝ => 1/(12*(t+2))) 0 := by
    fun_prop (disch := norm_num)
  have hlim : Tendsto (fun t : ℝ => 1/(12*(t+2))) (𝓝[>] 0) (𝓝 (1/24)) := by
    rw [show (1:ℝ)/24 = 1/(12*(0+2)) by norm_num]
    exact hl.continuousWithinAt.tendsto
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with t ht ht'
  have ht0 : 0 < t := ht
  rw [coeff,min_eq_left ht'.le,rho,tau]
  field_simp

theorem chord {h v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (hh : 0 < h) :
    u/(u+h)-(u/v)*(v/(v+h)) = u*(v-u)/((u+h)*(v+h)) := by
  field_simp
  ring

theorem endpoints (hs : 0 < s) :
    mainTerm s (tau s) - (1+(1-s)/tau s)/12 = delta s ∧
    mainTerm s (tau s) + (s-tau s)/(12*tau s) = delta s + 1/(12*tau s) := by
  unfold mainTerm tau delta
  constructor <;> field_simp <;> ring

theorem envelope (hs : 0 < s) (ht : s < 1) (hu : 0 < u) :
    s^2 * coeff s ≤ rho s * mainTerm s u + correction s u := by
  have hr := rho_pos hs
  have hτ := tau_pos hs.le
  have h0 := min_le_left (s/(12*tau s)) (delta s)
  have h1 := min_le_right (s/(12*tau s)) (delta s)
  let f := min (s/(12*tau s)) (delta s)
  have he : s^2 * coeff s = rho s * f := by unfold f coeff; field_simp
  rw [he,correction]
  split
  next hu' =>
    have h2 : (u/tau s)*mainTerm s (tau s) ≤ mainTerm s u := by
      have hc := chord hu.le hτ (by positivity : 0 < s+3)
      have h3 := (sub_nonneg.mpr (show u ≤ tau s from hu'.le))
      have h4 := sub_nonneg.mp (hc.symm ▸ (show 0 ≤ u*(tau s-u)/((u+(s+3))*(tau s+(s+3))) by positivity) : 0 ≤ u/(u+(s+3)) - u/tau s*(tau s/(tau s+(s+3))))
      unfold mainTerm
      rw [add_assoc u,add_assoc (tau s),mul_left_comm]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    have h3 : f ≤ mainTerm s (tau s) + (s-tau s)/(12*tau s) := by
      rw [(endpoints hs).2]
      exact h1.trans (le_add_of_nonneg_right (by positivity))
    have h4 : 0 ≤ 1-u/tau s := sub_nonneg.mpr ((div_le_one hτ).mpr hu'.le)
    have h5 := mul_le_mul_of_nonneg_left (show f ≤ _ from h0) h4
    have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ u/tau s)
    rw [mul_div_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ hr.le
    have heq : (1-u/tau s)*(s/(12*tau s)) + (u/tau s)*((s-tau s)/(12*tau s)) =
        (s-u)/(12*tau s) := by field_simp; ring
    linarith only [h5,h6,h2,heq]
  next hu' =>
    have hh := le_of_not_gt hu'
    have h2 : mainTerm s (tau s) ≤ mainTerm s u := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h3 := div_le_div_of_nonneg_left (by linarith : 0 ≤ 1-s) hτ hh
    have h4 : f ≤ mainTerm s u - (1+(1-s)/u)/12 := by
      exact h1.trans (by rw [← (endpoints hs).1]; linarith)
    rw [neg_mul,neg_div,← sub_eq_add_neg,mul_div_assoc,← mul_sub]
    exact mul_le_mul_of_nonneg_left h4 hr.le

theorem strict_margin (hs : 0 < s) (hu : 0 < u) (ha : 0 < a) (ha' : a < rho s)
    (hb : 0 < b) (hb' : b < a) (hbig : 1/2 < a → u < s)
    (hsmall : rho s*u/((s+2)*(2+2*u/(s+3))) ≤ rho s-a-b) :
    s^2 * kappa s < margin s u a b := by
  have hr := rho_pos hs
  have hτ := tau_pos hs.le
  rw [kappa,margin]
  split
  next ht =>
    have h : a < 1/2 := ha'.trans (by unfold rho; rw [div_lt_iff₀ (by positivity)]; linarith)
    rw [max_eq_right (by linarith : a-1/2 ≤ 0)]
    have he : 2 * (rho s * mainTerm s u) = rho s*u/((s+2)*(2+2*u/(s+3))) := by
      unfold mainTerm
      field_simp
      ring
    rw [← he] at hsmall
    apply lt_of_le_of_lt (envelope hs ht hu)
    nlinarith [mul_pos ha (add_pos ha hb)]
  next ht =>
    have h1 : 1 ≤ s := le_of_not_gt ht
    have hρ : 1/2 ≤ rho s := by unfold rho; rw [le_div_iff₀ (by positivity)]; linarith
    have hD : -rho s/12 ≤ correction s u := by
      unfold correction
      split
      next h =>
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [mul_nonneg hr.le (show 0 ≤ s-u+tau s by linarith)]
      next =>
        have hl := div_nonpos_of_nonpos_of_nonneg (by linarith : 1-s ≤ 0) hu.le
        nlinarith
    rw [show s^2 * (1/(12*s^2)) = (1:ℝ)/12 by field_simp]
    rcases le_or_gt a (1/2) with he | he
    · rw [max_eq_right (by linarith : a-1/2 ≤ 0)]
      have h2 : -1/8 < (a-1/2)*(a+b) := by
        rcases he.eq_or_lt with e | h
        · rw [e]; norm_num
        · nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr hb'),sq_nonneg (a-1/4)]
      linarith
    · rw [max_eq_left (by linarith : 0 ≤ a-1/2)]
      nlinarith [mul_pos (sub_pos.mpr he) (sub_pos.mpr hb'),
        mul_pos (sub_pos.mpr (hbig he)) (sq_pos_of_pos (sub_pos.mpr he))]

end PateAllOrders.Radial

end
