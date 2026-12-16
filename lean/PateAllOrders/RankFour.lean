module

public import PateAllOrders.DerivativeCount

@[expose] public section

noncomputable section

namespace PateAllOrders.Contractions

open Finset

def B (x : ℝ) := 2*(x-1)*(x+1)^3
def tail (x : ℝ) := 1/(4*x^3)
def loss (x : ℝ) := 1/(4*x^3) + 1/(8*x^2)
def coeff (x : ℝ) := x^2 / (B x * (4*x-3))

theorem B_pos {x : ℝ} (hx : 2 ≤ x) : 0 < B x := by
  have : 0 < x-1 := by linarith
  have hx' : 0 < x := by linarith
  unfold B
  positivity

theorem tail_step {x : ℝ} (hx : 2 ≤ x) : tail (x+1) + 1/B x ≤ tail x := by
  have h : 0 < x-1 := by linarith
  have hx' : 0 < x := by linarith
  have h3 : 0 ≤ x^3 - 2*x - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg x), sq_nonneg (x-2)]
  unfold tail B
  field_simp
  nlinarith

theorem loss_step {x : ℝ} (hx : 2 ≤ x) : loss (x+1) + tail x ≤ loss x := by
  have hx' : 0 < x := by linarith
  unfold tail loss
  field_simp
  nlinarith

theorem coeff_bound {x : ℝ} (hx : 2 ≤ x) : tail x ≤ 4 * coeff x := by
  have h : 0 < x-1 := by linarith
  have h' : 0 < 4*x-3 := by linarith
  have hx' : 0 < x := by linarith
  have hB := B_pos hx
  have h1 : B x ≤ 4*x^4 := by
    unfold B
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (pow_nonneg hx'.le 3)]
  have h2 : B x * (4*x-3) ≤ 16*x^5 := by
    nlinarith [mul_le_mul_of_nonneg_right h1 hx'.le]
  unfold tail coeff
  field_simp
  nlinarith

theorem charge {x δ s v c : ℝ} (hx : 2 ≤ x) (hd : 0 ≤ δ)
    (hs : 0 ≤ s) (hs' : s ≤ tail x) (hv : 0 ≤ v) (hc : 4*c ≤ v + 4*δ) :
    s*c ≤ coeff x * v + tail x * δ := by
  have h1 := mul_le_mul_of_nonneg_left hc hs
  have h2 := mul_le_mul_of_nonneg_right (hs'.trans (coeff_bound hx)) hv
  have h3 := mul_le_mul_of_nonneg_right hs' hd
  linarith

/-- The dual parameter s represents the total weight of as-yet uncounted
future linear terms. Keeping an interval for s avoids any infinite summation. -/
theorem quartic_budget (r v c : ℕ → ℝ) (δ : ℝ) (hd : 0 ≤ δ)
    (base : 1 + δ/8 ≤ r 2) (c2 : c 2 = δ)
    (hv : ∀ k, 2 ≤ k → 0 ≤ v k)
    (cross : ∀ k, 2 ≤ k → 4*(c (k+1)-c k) ≤ v k + 4*δ)
    (step : ∀ k, 2 ≤ k → 1 ≤ r k →
      r k + coeff k * v k - c (k+1) / B k ≤ r (k+1))
    (k : ℕ) (hk : 2 ≤ k) : 1 + δ/32 ≤ r k := by
  have strong (t : ℕ) (ht : 2 ≤ t) :
      ∀ s : ℝ, 0 ≤ s → s ≤ tail t →
        1 + δ/32 + loss t * δ + s*c t ≤ r t := by
    induction t, ht using Nat.le_induction with
    | base =>
      intro s _ hs
      rw [c2]
      norm_num [loss, tail] at hs ⊢
      nlinarith
    | succ t ht ih =>
      intro s hs hs'
      have hx : (2 : ℝ) ≤ t := by exact_mod_cast ht
      have hb := B_pos hx
      rw [Nat.cast_succ] at hs' ⊢
      have h0 : 0 ≤ tail t := by unfold tail; positivity
      have hl : 0 ≤ loss t := by unfold loss; positivity
      have hr : 1 ≤ r t := by nlinarith [ih 0 le_rfl h0]
      have hq : 0 ≤ s + 1/B t := by positivity
      have hu := (add_le_add_left hs' (1/B t)).trans (tail_step hx)
      have hc := charge hx hd hq hu (hv t ht) (cross t ht)
      have hg := mul_le_mul_of_nonneg_right (loss_step hx) hd
      have hstep := step t ht hr
      rw [div_eq_mul_one_div (c (t+1))] at hstep
      linarith [ih _ hq hu]
  have hh := strong k hk 0 le_rfl (by unfold tail; positivity)
  have h0 : 0 ≤ loss k := by unfold loss; positivity
  nlinarith

def C (x : ℝ) := (3*x-2)*(x+1)^4

theorem quintic_step {x : ℝ} (hx : 2 ≤ x) :
    1/(x+1)^4 + 75/(22*C x) ≤ 1/x^4 := by
  have h : 0 < 3*x-2 := by linarith
  have hx' : 0 < x := by linarith
  have hden : 0 < 22 * (3*x - 2) * (x+1)^4 * x^4 := by positivity
  have hmul : (1/(x+1)^4 + 75/(22*C x)) * (22*(3*x-2)*(x+1)^4*x^4) ≤
      (1/x^4) * (22*(3*x-2)*(x+1)^4*x^4) := by
    unfold C
    have h1 : 1/(x+1)^4 * (22*(3*x-2)*(x+1)^4*x^4) = 22*(3*x-2)*x^4 := by field_simp
    have h2 : 75/(22*((3*x-2)*(x+1)^4)) * (22*(3*x-2)*(x+1)^4*x^4) = 75*x^4 := by
      have h3 : 3*x - 2 ≠ 0 := h.ne'
      field_simp [h3]
    have heq1 : (1/(x+1)^4 + 75/(22*((3*x-2)*(x+1)^4))) * (22*(3*x-2)*(x+1)^4*x^4) =
        (22*(3*x-2) + 75) * x^4 := by rw [add_mul, h1, h2]; ring
    have heq2 : (1/x^4) * (22*(3*x-2)*(x+1)^4*x^4) = 22*(3*x-2)*(x+1)^4 := by field_simp
    rw [heq1, heq2]
    have hpoly : 22*(3*x-2)*(x+1)^4 - (22*(3*x-2)+75)*x^4 = 189*x^4 + 220*x^3 - 110*x - 44 := by
      ring
    have hx2 : 4 ≤ x^2 := by nlinarith
    have hx3 : 8 ≤ x^3 := by nlinarith
    have hx4 : 8 * x ≤ x^4 := by nlinarith
    linarith
  exact le_of_mul_le_mul_right hmul hden

theorem quintic_budget (r : ℕ → ℝ) (η : ℝ) (he : 0 ≤ η)
    (base : 1 + 5/64 + η/16 ≤ r 2)
    (step : ∀ k, 2 ≤ k → 1 ≤ r k →
      -75*η/22 ≤ C k * (r (k+1) - r k))
    (k : ℕ) (hk : 2 ≤ k) : 1 + 5/64 ≤ r k := by
  have strong (t : ℕ) (ht : 2 ≤ t) : 1 + 5/64 + 1/(t : ℝ)^4*η ≤ r t := by
    induction t, ht using Nat.le_induction with
    | base => norm_num; linarith
    | succ t ht ih =>
      have hx : (2 : ℝ) ≤ t := by exact_mod_cast ht
      have hc : 0 < C t := by
        have h : 0 < 3*(t : ℝ)-2 := by linarith
        unfold C
        positivity
      have hr : 1 ≤ r t := by linarith [show 0 ≤ 1/(t : ℝ)^4*η by positivity]
      have hs : -(75/(22*C t))*η ≤ r (t+1) - r t := by
        apply le_of_mul_le_mul_left _ hc
        refine le_trans ?_ (step t ht hr)
        exact le_of_eq (by field_simp)
      rw [Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_right (quintic_step hx) he]
  linarith [strong k hk, show 0 ≤ 1/(k : ℝ)^4*η by positivity]

theorem square_completion {η t x : ℝ} (ht : 2 ≤ t) (hx : x^2 ≤ 75*η/4) :
    -75*η/22 ≤ 2*t^2 - 5*t/4 - t*x := by
  nlinarith [sq_nonneg (11*t - 4*x)]

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

theorem quartic_ratios (hm : Fintype.card I = 4) (v c : ℕ → ℝ) (δ : ℝ) (hd : 0 ≤ δ)
    (base : 1 + δ/8 ≤ ratio A 2) (c2 : c 2 = δ)
    (hv : ∀ k, 2 ≤ k → 0 ≤ v k)
    (cross : ∀ k, 2 ≤ k → 4*(c (k+1)-c k) ≤ v k + 4*δ)
    (projection : ∀ k : ℕ, 2 ≤ k →
      (2*(k : ℝ)^4 + 4*(k : ℝ)^3 + (k : ℝ)^2/(4*k-3)*v k) * ratio A k ≤
        2*W A k 0 + W A k 1)
    (top : ∀ k : ℕ, 2 ≤ k → W A k 3 + 2*W A k 4 = 4*(k : ℝ) + c (k+1) + 2)
    (k : ℕ) (hk : 2 ≤ k) : 1 + δ/32 ≤ ratio A k := by
  refine quartic_budget _ _ _ _ hd base c2 hv cross ?_ k hk
  intro t ht hr
  have hx : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hp : 0 < 4*(t : ℝ)-3 := by linarith
  have hb := B_pos hx
  have hv' := hv t ht
  have he : B t * coeff t = (t : ℝ)^2/(4*t-3) := by
    unfold coeff
    field_simp
  have hL : 0 ≤ 4*(t : ℝ) + 2 + (t : ℝ)^2/(4*t-3)*v t := by positivity
  have hu := mul_le_mul_of_nonneg_left hr hL
  apply le_of_mul_le_mul_left _ hb
  rw [mul_sub, mul_add, ← mul_assoc (B t) (coeff t), he, mul_div_cancel₀ _ hb.ne']
  unfold B
  linarith [projection t ht, top t ht, eliminate_four (A := A) hm t]

end PateAllOrders.Contractions

end
