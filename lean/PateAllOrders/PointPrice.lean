module

public import PateAllOrders.PointEnergy

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Radial
variable {s u d r : ℝ} {E : Type} [Fintype E]

theorem point_price (hs : 0 < s) (hu : 0 < u) (hd : 0 < d)
    {H G : ℂ} (hh : ‖H‖ = r) (hf : ‖G‖ = ell s u*r)
    (x : ℂ) (v g : E → ℂ) (a : E → ℝ) (ha : ∑ k, a k ^ 2 = 1)
    (hg : ∀ k, ‖g k‖ = Real.sqrt u*|multD d s u| * a k) :
    let q := mult d s u
    rdot H x - s * energy x v + (rdot (q*x) G -
      pairing (q*x) (fun k => q*v k+g k*x) x v) ≤ r^2 * price s u q := by
  intro q
  have hq : 0 ≤ q := (mult_bounds hs hd hu).1
  have ht := add_pos_of_pos_of_nonneg hs hq
  have hb := weighted_energy hs hu hd x v g a ha hg
  have hc := square_source (w := ‖x‖) (r := (1+q*ell s u)*r) ht (zeta_lt hs hu)
  rw [mul_pow,mul_comm _ (r^2),mul_div_assoc] at hc
  refine le_trans ?_ hc
  have h1 := (le_abs_self _).trans (rdot_abs H x)
  have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (rdot_abs x G)) hq
  rw [hh] at h1
  rw [hf] at h2
  rw [rdot_scale]
  unfold q at *
  linarith only [h1,h2,hb]

theorem energy_mul_bound {q K : ℝ} (hq : 0 ≤ q) (ht : q ≤ K)
    (x : ℂ) (v g : E → ℂ) (a : E → ℝ) (ha : ∑ k, a k ^ 2 = 1)
    (hg : ∀ k, ‖g k‖ ≤ K*a k) :
    energy (q*x) (fun k => q*v k+g k*x) ≤ 3*K^2 * energy x v := by
  have hk := hq.trans ht
  have hx (y : ℂ) : ‖(q:ℂ)*y‖ ≤ K*‖y‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hq]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  have he (k) : ‖(q:ℂ)*v k+g k*x‖^2 ≤
      2*K^2*‖v k‖^2 + (2*K^2*‖x‖^2)*a k^2 := by
    have h1 := (norm_add_le ((q:ℂ)*v k) (g k*x)).trans (add_le_add (hx _)
      (show ‖g k*x‖ ≤ K*a k*‖x‖ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hg k) (norm_nonneg _)))
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    linarith [sq_nonneg (K*‖v k‖-K*a k*‖x‖)]
  have h := sum_le_sum (s := univ) fun k _ => he k
  rw [sum_add_distrib,← mul_sum,← mul_sum,ha] at h
  unfold energy
  have h0 : 0 ≤ K^2 * ∑ k, ‖v k‖^2 := by positivity
  linarith [pow_le_pow_left₀ (norm_nonneg _) (hx x) 2]

end PateAllOrders.Tilt

end
