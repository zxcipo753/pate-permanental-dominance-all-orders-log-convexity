module

public import PateAllOrders.RadialMargin

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

variable {s u a b c : ℝ}

def loss (u a b : ℝ) := b^2 / (4*u*a^2*(1-a)^2)

theorem scale_floor (hs : 0 < s) (ha : a ≤ rho s) (ha' : a ≤ 1/2) :
    3/4 ≤ (s+2)*(1-a)^2 := by
  rcases le_total 1 s with h | h
  · have h1 : 1/4 ≤ (1-a)^2 := by nlinarith [sq_nonneg (a-1/2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (1-a))]
  · have he : 1/(s+1) ≤ 1-a := by
      unfold rho at ha
      rw [le_div_iff₀ (by positivity)] at ha
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hq := pow_le_pow_left₀ (by positivity) he 2
    apply le_trans _ (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ s+2))
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ 3*s+5)]

theorem loss_bound (hs : 0 < s) (hu : 0 < u) (ha : 0 < a)
    (ha' : a ≤ rho s) (ht : a ≤ 1/2)
    (hb : b^2 ≤ 2/7*a*c) (hc : c ≤ u*a/(s+2)) :
    loss u a b ≤ 2/21 := by
  have hp : 0 < 1-a := by linarith
  have h := hb.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at h
  rw [loss,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < s+2)
  nlinarith only [h,mul_le_mul_of_nonneg_left (scale_floor hs ha' ht)
    (by positivity : 0 ≤ u*a^2)]

theorem excess_bounds (hs : 0 < s) (hu : 0 < u) (ha : 0 < a)
    (ha' : a ≤ rho s) (ht : a ≤ 1/2) (hb0 : 0 ≤ b)
    (hab : b ≤ a*(1-a/rho s)) (hb : b^2 ≤ 2/7*a*c) (hc : c ≤ u*a/(s+2)) :
    b^2/(4*u*a*(1-a)*(1-loss u a b)) ≤ eta s u := by
  have hp : 0 < 1-a := by linarith
  have hz := loss_bound hs hu ha ha' ht hb hc
  have hz' : 9/10 ≤ 1-loss u a b := by linarith
  have hk : 0 < 1-loss u a b := by linarith
  have hr := rho_pos hs
  have hτ := tau_pos hs.le
  have hm : 0 < max u (tau s) := lt_max_of_lt_left hu
  rw [eta,div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hz' (by positivity)) hr.le)
  rcases le_total u (tau s) with h|h
  · rw [max_eq_right h]
    have hb' := hb.trans (mul_le_mul_of_nonneg_left hc (by positivity))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hb'
    have ha1 : a ≤ s*(1-a) := by
      rw [rho,le_div_iff₀ (by positivity)] at ha'
      linarith
    rw [tau,rho,← mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff_of_pos_right (by positivity)]
    nlinarith only [hb',mul_le_mul_of_nonneg_left ha1 (by positivity : 0 ≤ u*a),
      show 0 ≤ u*a^2 by positivity]
  · rw [max_eq_left h]
    have h0 : 0 ≤ 1-a/rho s := sub_nonneg.mpr ((div_le_one hr).mpr ha')
    have h1 : 1-a/rho s ≤ 1-a := sub_le_sub_left
      (le_div_iff₀ hr |>.mpr (mul_le_of_le_one_right ha.le (rho_lt hs).le)) _
    have h2 : b^2 ≤ rho s/4*a*(1-a) := by
      calc
        _ ≤ (a*(1-a/rho s))^2 := pow_le_pow_left₀ hb0 hab _
        _ = (a*(1-a/rho s))*a*(1-a/rho s) := by ring
        _ ≤ (rho s/4)*a*(1-a/rho s) := by
          apply mul_le_mul_of_nonneg_right _ h0
          apply mul_le_mul_of_nonneg_right _ ha.le
          field_simp
          nlinarith [sq_nonneg (2*a-rho s)]
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right h2 hu.le,
      show 0 ≤ u*(rho s)*a*(1-a) by positivity]

theorem pointwise_cost (hs : 0 < s) (hu : 0 < u) (ha : 0 < a)
    (ha' : a ≤ rho s) (hb0 : 0 ≤ b) (hab : b ≤ a*(1-a/rho s))
    (hb : b^2 ≤ 2/7*a*c) (hc : c ≤ u*a/(s+2)) :
    let q := s * max (1/a-2) 0
    let z := if a < 1/2 then loss u a b else 0
    s*(1+q*(a/s))^2/(4*(s+q)*(1-z)) ≤ a*(1-a) + (max (a-1/2) 0)^2 + eta s u := by
  dsimp only
  split
  next ht =>
    have hp : 0 < 1-a := by linarith
    have hk : 0 < 1-loss u a b := by linarith [loss_bound hs hu ha ha' ht.le hb hc]
    have hq : 0 < 1/a-2 := by rw [sub_pos,lt_div_iff₀ ha]; linarith
    rw [max_eq_left hq.le,max_eq_right (by linarith : a-1/2 ≤ 0),zero_pow (by decide : 2 ≠ 0),
      add_zero]
    refine le_trans ?_ (add_le_add_right (excess_bounds hs hu ha ha' ht.le hb0 hab hb hc) _)
    have he : s+s*(1/a-2) = s*(1-a)/a := by field_simp; ring
    rw [he]
    apply le_of_eq
    field_simp
    unfold loss
    field_simp
    ring
  next ht =>
    have hq : 1/a-2 ≤ 0 := by rw [sub_nonpos,div_le_iff₀ ha]; linarith
    rw [max_eq_right hq,max_eq_left (by linarith : 0 ≤ a-1/2)]
    have hr := rho_pos hs
    have he : 0 < eta s u := by unfold eta; positivity
    field_simp
    linarith

theorem square_energy {T w d p : ℝ} (ht : 0 < T) (hu : 0 ≤ u) :
    T * (1-u*p^2/(4*T^2))*w^2 ≤ T*w^2 + T*d^2 - Real.sqrt u*|p| * w*d := by
  field_simp
  have h := sq_nonneg (2*T*d - Real.sqrt u*|p| * w)
  rw [sub_sq,mul_pow (Real.sqrt u * |p|),mul_pow (Real.sqrt u),Real.sq_sqrt hu,sq_abs] at h
  linarith

theorem square_source {T w z r : ℝ} (ht : 0 < T) (hz : z < 1) :
    r*w-T*(1-z)*w^2 ≤ r^2/(4*T*(1-z)) := by
  have : 0 < 1-z := by linarith
  rw [le_div_iff₀ (by positivity)]
  linarith [sq_nonneg (r-2*T*(1-z)*w)]

theorem cancel_gamma {β γ l l' B : ℝ} (hal : a = s*l) (hb : b = -(s*u*l'))
    (hu : u*β = 1 + (u-s-1)*l - u*l') (hB : B = β-l-s*γ) :
    s*((1-a)*(1-l)-u*a*l'-s*u*γ) = a^2-(1-a)*b+s*u*B := by
  rw [hB,hb,hal]
  linear_combination -s*hu

theorem resolvent_subtract {m K K' K₀ D D₀ H : ℝ}
    (h : m = (s+u)*K + u/2*(D-K'-H)) (h0 : m = (s+u)*K₀ + u/2*(D₀-(-D₀))) :
    (s+u)*(K-K₀) - u/2*(K'-(-D₀)) = u/2*(D₀-D+H) := by
  linarith

end PateAllOrders.Radial

end
