module

public import PateAllOrders.TraceForm
public import PateAllOrders.SphericalRatios

@[expose] public section

noncomputable section

namespace PateAllOrders.Wirtinger

open Fock MvPolynomial Finset MeasureTheory
open scoped Classical

variable {D I : Type} [Fintype D] [Fintype I]

def mixedPower (p : Poly D) (t : ℕ) := p^(t+1)*adj p

theorem energy_power {p : Poly D} {m : ℕ} (hp : holo m p) (hf : anti 0 p) (t : ℕ) :
    ((t : ℝ)+2) * tracePair m (mixedPower p t) (mixedPower p t) =
      m * ((t:ℝ)+1) * pair (adj p ^ (t+2)) (adj p ^ (t+2)) := by
  let g := mixedPower p t
  let q := adj p ^ (t+2)
  have e (z : D → ℂ) : ‖ev z g‖ = ‖ev z q‖ := by
    simp only [g, mixedPower, q, map_mul, map_pow, ev_adj, norm_mul, norm_star, norm_pow]
    rw [pow_succ _ (t+1)]
  have eg : pair g g = pair q q := by simp_rw [pair_self, e]
  have he (i : D) :
      pair (db i q) (db i q) = ((t:ℝ)+2)^2 * pair (db i g) (db i g) := by
    have hf' : db i (p^(t+1)) = 0 := by
      rw [db, pderiv_pow, grade_zero hf i, mul_zero]
    have dg : db i g = p^(t+1) * db i (adj p) := by
      unfold g mixedPower
      rw [db, pderiv_mul, hf', zero_mul, zero_add]
    have dq : db i q = ((t+2 : ℕ) : Poly D)* (adj p)^(t+1) * db i (adj p) := by
      unfold q
      rw [db, pderiv_pow, show t + 2 - 1 = t + 1 by omega]
    rw [dg, dq, pair_self, pair_self, ← integral_const_mul]
    congr 1
    funext z
    simp only [map_mul, map_pow, ev_adj, norm_mul, norm_star, norm_pow]
    rw [map_natCast, Complex.norm_natCast, Nat.cast_add, Nat.cast_ofNat]
    ring
  have hh : pair q (number q) = ((t:ℝ)+2)^2 * pair g (number g) := by
    rw [energy, energy, mul_sum]
    exact sum_congr rfl fun i _ => he i
  have pure : holo 0 (adj p) := grade_free fun i => by
    change dz i (adj p) = 0
    rw [adj_dz, db, grade_zero hf i, map_zero]
  have hq : holo 0 q := by simpa only [mul_zero] using grade_pow pure (t+2)
  have hn := pure_energy (grade_pow (anti_adjoint hp) (t+2)) hq
  change pair q (number q) = (((t+2)*m : ℕ) : ℝ)*pair q q at hn
  rw [hh] at hn
  push_cast at hn
  change ((t:ℝ)+2)*((m:ℝ)*pair g g - pair g (number g)) = _ * pair q q
  rw [eg]
  apply mul_left_cancel₀ (by positivity : (t:ℝ)+2 ≠ 0)
  linarith

variable [DecidableEq I] {A : Matrix I I ℂ}

theorem power_pair (v : I → D → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x)*v j x) (t : ℕ) :
    pair (adj (splitForm v)^t) (adj (splitForm v)^t) = F A t := by
  have h := radial_product_integral v hv t 0
  simp only [radialProduct, pow_zero, mul_one, Nat.ascFactorial_zero, Nat.cast_one, one_mul] at h
  rw [pair_self]
  refine Eq.trans ?_ h
  congr 1
  funext z
  rw [map_pow, ev_adj, split_eval, norm_pow, norm_star, ← pow_mul, Nat.mul_comm t 2, pow_mul]

theorem mixed_pair (v : I → D → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x)*v j x)
    (s t : ℕ) :
    pair (mixedPower (splitForm v) t) (radial^s * (splitForm v)^t) =
      ((Fintype.card D + (t+1)*Fintype.card I).ascFactorial s : ℝ) * F A (t+1) := by
  rw [pair_integral, ← radial_product_integral v hv]
  congr 1
  funext z
  have e (x : ℂ) (y : ℝ) :
      star (x^(t+1) * star x) * ((y:ℂ)^s * x^t) = (((‖x‖^2)^(t+1)*y^s : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← norm_square, Complex.ofReal_pow,
      star_mul, star_star, pow_succ x t, star_mul, star_pow, pow_succ, mul_pow]
    ring
  simp only [mixedPower, map_mul, map_pow, radial_eval, ev_adj, split_eval, e,
    Complex.ofReal_re, radialProduct, mul_assoc]

theorem radius_pair (v : I → D → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x)*v j x)
    (s t : ℕ) :
    pair (radial^(s+1) * (splitForm v)^t) (radial^s * (splitForm v)^t) =
      ((Fintype.card D + t*Fintype.card I).ascFactorial (s+1+s) : ℝ) * F A t := by
  rw [pair_integral, ← radial_product_integral v hv]
  congr 1
  funext z
  have e (x : ℂ) (y : ℝ) :
      star ((y:ℂ)^(s+1) * x^t) * ((y:ℂ)^s * x^t) = (((‖x‖^2)^t*y^(s+1+s) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← norm_square, Complex.ofReal_pow,
      star_mul, star_pow, star_pow, pow_add _ (s+1) s, mul_pow]
    have hy : star (y : ℂ) = y := by simp
    rw [hy]
    ring
  simp only [map_mul, map_pow, radial_eval, split_eval, e, Complex.ofReal_re,
    radialProduct, mul_assoc]

theorem trace_arithmetic {m t c u w f g h r : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hu : 0 < u) (ht : 0 < t+2) (eq : (t+2)*r = m*(t+1)*h)
    (cs : (m*c*(u*g))^2 ≤ r * (m*c*(c*w*u*f))) :
    g^2 * ((t+2)*u) ≤ f*h*((t+1)*w) := by
  apply le_of_mul_le_mul_left _ (show 0 < m^2*c^2*u by positivity)
  have a := mul_le_mul_of_nonneg_left cs ht.le
  have b := congrArg (fun x => m*c^2*w*u*f*x) eq
  linarith

/-- Gaussian form of S1. The two rising factorials have length m - 1. -/
theorem tangential [Nonempty D] (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x)*v j x) (hd : PositiveDiag A)
    {s : ℕ} (hm : Fintype.card I = s+1) (t : ℕ) :
    F A (t+1)^2 * (((t:ℝ)+2) * ((Fintype.card D + (t+1)*Fintype.card I).ascFactorial s : ℝ))
      ≤ F A t * F A (t+2) *
        (((t:ℝ)+1) * ((Fintype.card D + t*Fintype.card I).ascFactorial s : ℝ)) := by
  let p := splitForm v
  let g := mixedPower p t
  let q := radial^(s+1)*p^t
  let c := Fintype.card D + t*Fintype.card I + s
  let u := (Fintype.card D + (t+1)*Fintype.card I).ascFactorial s
  let w := (Fintype.card D + t*Fintype.card I).ascFactorial s
  have hp := split_holo v
  have hf := split_anti v
  have ht (j : ℕ) : anti 0 (p^j) := by simpa only [mul_zero] using grade_pow hf j
  have hg : anti (s+1) g := by
    unfold g mixedPower
    simpa only [zero_add, hm] using grade_mul (ht (t+1)) (anti_adjoint hp)
  have hq : anti (s+1) q := by
    simpa only [mul_one, add_zero] using grade_mul (grade_pow (anti_radial (D := D)) (s+1)) (ht t)
  have tr (f : Poly D) : tracePair (s+1) f q =
      ((s+1:ℕ):ℝ) * c * pair f (radial^s*p^t) := by
    rw [trace_lap f hq]
    unfold q
    rw [lap_power (grade_pow hp t) (ht t), pair_nat, Nat.cast_mul]
  have tg : tracePair (s+1) g q = ((s+1:ℕ):ℝ)*c*((u:ℝ)*F A (t+1)) := by
    rw [tr]
    exact congrArg (_ * ·) (mixed_pair v hv s t)
  have tq : tracePair (s+1) q q = ((s+1:ℕ):ℝ)*c*((c:ℝ)*w*u*F A t) := by
    rw [tr]
    have e := radius_pair v hv s t
    rw [← Nat.ascFactorial_mul_ascFactorial, Nat.ascFactorial_succ,
      show Fintype.card D + t*Fintype.card I + (s+1) =
        Fintype.card D + (t+1)*Fintype.card I by rw [Nat.add_one_mul]; omega,
      Nat.cast_mul, Nat.cast_mul] at e
    exact congrArg (_ * ·) e
  have hc : 0 < c := by unfold c; positivity
  have hu : 0 < u := (pow_pos (by positivity) s).trans_le (Nat.pow_succ_le_ascFactorial _ _)
  have hw : 0 < w := (pow_pos (by positivity) s).trans_le (Nat.pow_succ_le_ascFactorial _ _)
  have hf0 : 0 < F A t := P_pos (copies_psd (of_gram v hv) t) (fun x => hd x.2)
  have he := energy_power hp hf t
  rw [power_pair v hv, hm] at he
  have cs := trace_cs hg hq (by rw [tq]; positivity)
  rw [tg,tq] at cs
  exact trace_arithmetic (by positivity) (by positivity) (by positivity) (by positivity) he cs

end PateAllOrders.Wirtinger

end
