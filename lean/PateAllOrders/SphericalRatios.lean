module

public import PateAllOrders.MixedMoments
public import PateAllOrders.LogConvexity

@[expose] public section

noncomputable section

namespace PateAllOrders

open Finset MeasureTheory
open scoped Classical ComplexOrder

def risingStep (m d t : ℕ) : ℝ := ((d+t*m).ascFactorial m : ℝ)

theorem risingStep_pos (m : ℕ) {d : ℕ} (hd : 0 < d) (t : ℕ) :
    0 < risingStep m d t := by
  unfold risingStep
  exact_mod_cast (pow_pos (show 0 < d+t*m by omega) m).trans_le
    (Nat.pow_succ_le_ascFactorial _ _)

namespace Fock

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [Nonempty D]
variable {A : Matrix I I ℂ}

theorem positive_integral (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag A)
    (t k : ℕ) : 0 < ∫ z, radialProduct v t k z := by
  rw [radial_product_integral v hv]
  apply mul_pos _ (P_pos (copies_psd (of_gram v hv) t) (fun x => hd x.2))
  have h : 0 < Fintype.card D + t * Fintype.card I := by positivity
  exact_mod_cast (pow_pos h k).trans_le (Nat.pow_succ_le_ascFactorial _ _)

theorem radial_cs (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag A)
    (t l : ℕ) :
    (∫ z, radialProduct v (t+1) l z)^2 ≤
      (∫ z, radialProduct v (t+2) 0 z) * ∫ z, radialProduct v t (l+l) z := by
  let f := radialProduct v (t+2) 0
  let g := radialProduct v (t+1) l
  let h := radialProduct v t (l+l)
  let b := ∫ z, g z
  let c := ∫ z, h z
  have hc : 0 < c := positive_integral v hv hd _ _
  have i (r k : ℕ) : Integrable (radialProduct v r k) :=
    Integrable.of_integral_ne_zero (positive_integral v hv hd r k).ne'
  have hf : Integrable (fun z => c^2 * f z) := (i _ _).const_mul _
  have hh : Integrable (fun z => b^2 * h z) := (i _ _).const_mul _
  have hg : Integrable (fun z => (2*b*c) * g z) := (i _ _).const_mul _
  have H : (∫ z, (2*b*c)*g z) ≤ ∫ z, c^2*f z + b^2*h z := by
    apply integral_mono hg (hf.add hh)
    intro z
    change (2*b*c) * g z ≤ c^2*f z + b^2*h z
    have e := mul_nonneg (mul_nonneg (gauss_nonneg z) (pow_nonneg (sq_nonneg ‖value v z‖) t))
      (sq_nonneg (c*‖value v z‖^2-b*radiusSq z^l))
    unfold f g h radialProduct
    rw [pow_add _ l l, pow_add _ t 2, pow_succ _ t, pow_zero]
    linarith
  rw [integral_add hf hh, integral_const_mul, integral_const_mul, integral_const_mul] at H
  change 2*b*c*b ≤ c^2*(∫ z, f z) + b^2*c at H
  change b^2 ≤ (∫ z, f z) * c
  apply le_of_mul_le_mul_left _ hc
  linarith

theorem spherical_ratio (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag A)
    (t : ℕ) :
    F A (t+1)^2 * risingStep (Fintype.card I) (Fintype.card D) (t+1) ≤
      (F A t * F A (t+2)) * risingStep (Fintype.card I) (Fintype.card D) t := by
  let m := Fintype.card I
  let d := Fintype.card D
  have hp := risingStep_pos m (show 0 < d from Fintype.card_pos) (t+1)
  have h := radial_cs v hv hd t m
  rw [radial_product_integral v hv, radial_product_integral v hv,
    radial_product_integral v hv, Nat.ascFactorial_zero, Nat.cast_one, one_mul,
    ← Nat.ascFactorial_mul_ascFactorial, Nat.cast_mul] at h
  have e : d+t*Fintype.card I+m = d+(t+1)*Fintype.card I := by unfold m; ring
  rw [show Fintype.card D + t*Fintype.card I+m = _ from e] at h
  apply le_of_mul_le_mul_left _ hp
  unfold risingStep at *
  dsimp only [m, d] at *
  linarith

end Fock

/-- Pair terms equidistant from the ends of the rising factorial. Both the
arithmetic mean and the product of a reflected pair improve after scaling. -/
theorem reflected_pair {m a b : ℝ} (hm : 0 ≤ m) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b ≤ 2*m) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (hs' : s ≤ 1)
    (ht' : t ≤ 1) :
    (m+(a-m)*t)*(m+(b-m)*t) ≤ (m+(a-m)*s)*(m+(b-m)*s) := by
  have e : 0 ≤ m * (2*m-a-b) - (s+t)*(a-m)*(b-m) := by
    have ht : 0 ≤ 2*m-a-b := by linarith
    rcases le_total ((a-m)*(b-m)) 0 with h | h
    · nlinarith [mul_nonneg hm ht, mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ s+t by linarith) h]
    · have hp := mul_le_mul_of_nonneg_right (show s+t ≤ 2 by linarith) h
      nlinarith [mul_nonneg (add_pos ha hb).le ht, sq_nonneg (a-b)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hst) e]

def radialRatio (m d t : ℕ) := risingStep m d t / (t+1 : ℝ)^m

theorem radialRatio_product (m d t : ℕ) :
    radialRatio m d t = ∏ i ∈ range m,
      ((m : ℝ)+((d : ℝ)+i-m) * (1/((t : ℝ)+1))) := by
  unfold radialRatio risingStep
  rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
  have he : (t+1 : ℝ)^m = ∏ _i ∈ range m, (t+1 : ℝ) := by rw [prod_const,card_range]
  rw [he, ← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  push_cast
  field_simp
  ring

theorem radialRatio_mono {m d : ℕ} (hd : 0 < d) (hr : 2*d ≤ m+1) :
    Monotone (radialRatio m d) := by
  intro p q hpq
  let x (t i : ℕ) := (m : ℝ)+((d : ℝ)+i-m) * (1/((t : ℝ)+1))
  have he (t : ℕ) : radialRatio m d t ^ 2 =
      ∏ i ∈ range m, x t i * x t (m-1-i) := by
    rw [prod_mul_distrib, prod_range_reflect, pow_two, radialRatio_product]
  have hh (t : ℕ) : 0 < radialRatio m d t :=
    div_pos (risingStep_pos _ hd _) (by positivity)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (hh q).le
  rw [he, he]
  have hx (i : ℕ) : 0 ≤ x p i := by
    have e : x p i = ((m : ℝ)*p+d+i)/((p : ℝ)+1) := by
      unfold x
      field_simp
      ring
    rw [e]
    positivity
  apply prod_le_prod₀ (fun _ _ => mul_nonneg (hx _) (hx _))
  intro i hi
  have hl : d+i+(d+(m-1-i)) ≤ 2*m := by
    have := mem_range.mp hi
    omega
  exact reflected_pair (Nat.cast_nonneg m) (by positivity) (by positivity)
    (by exact_mod_cast hl) (by positivity)
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hpq 1))
    ((div_le_one₀ (by positivity)).mpr (by simp))
    ((div_le_one₀ (by positivity)).mpr (by simp))


theorem normalize_lc {f g p : ℕ → ℝ} (hp : ∀ t, 0 < p t)
    (hg : ∀ t, 0 < g t) (he : ∀ t, g (t+1) = p t * g t)
    (hc : ∀ t, f (t+1)^2 * p (t+1) ≤ f t * f (t+2) * p t) (t : ℕ) :
    (f (t+1) / g (t+1))^2 ≤ f t / g t * (f (t+2) / g (t+2)) := by
  have h1 := hp t
  have h2 := hp (t+1)
  have h3 := hg t
  rw [he (t+1), he t]
  field_simp
  linarith [hc t]

namespace Fock

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [Nonempty D]
variable {A : Matrix I I ℂ}

theorem spherical_lc (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag A)
    (hr : 2 * Fintype.card D ≤ Fintype.card I + 1) (t : ℕ) :
    Q A (t+1)^2 ≤ Q A t * Q A (t+2) := by
  let m := Fintype.card I
  let d := Fintype.card D
  let p (j : ℕ) := ((j : ℝ)+1)^m
  have hp (j : ℕ) : 0 < p j := by unfold p; positivity
  let g (j : ℕ) := (j.factorial : ℝ)^m
  have hg (j : ℕ) : 0 < g j := by unfold g; positivity
  have he (j : ℕ) : g (j+1) = p j * g j := by
    simp only [g, p, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
  apply normalize_lc (f := F A) hp hg he _ t
  intro i
  have hh : 0 < d := Fintype.card_pos
  have hc := spherical_ratio v hv hd i
  have hx : risingStep m d i / p i ≤ risingStep m d (i+1) / p (i+1) :=
    radialRatio_mono hh hr (Nat.le_succ i)
  rw [div_le_div_iff₀ (hp i) (hp (i+1))] at hx
  apply le_of_mul_le_mul_left _ (risingStep_pos m hh (i+1))
  have hf : 0 ≤ F A i * F A (i+2) := mul_nonneg
    (permanent_re_nonneg (copies_psd (of_gram v hv) _))
    (permanent_re_nonneg (copies_psd (of_gram v hv) _))
  have h1 := mul_le_mul_of_nonneg_right hc (hp (i+1)).le
  have h2 := mul_le_mul_of_nonneg_left hx hf
  change F A (i+1)^2 * risingStep m d (i+1) * p (i+1) ≤
    F A i * F A (i+2) * risingStep m d i * p (i+1) at h1
  linarith

theorem rising_lower (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag A) (k : ℕ) :
    (((Fintype.card D).ascFactorial (k*Fintype.card I) : ℝ) /
      ((Fintype.card D).ascFactorial (Fintype.card I) : ℝ)^k) * P A ^ k ≤ F A k := by
  let m := Fintype.card I
  let d := Fintype.card D
  have hp : 0 < d := Fintype.card_pos
  let g (t : ℕ) := (d.ascFactorial (t*m) : ℝ)
  have hg (t : ℕ) : 0 < g t := by
    unfold g
    exact_mod_cast (pow_pos hp (t*m)).trans_le (Nat.pow_succ_le_ascFactorial _ _)
  have he (t : ℕ) : g (t+1) = risingStep m d t * g t := by
    unfold g risingStep
    rw [Nat.add_one_mul, ← Nat.ascFactorial_mul_ascFactorial, Nat.cast_mul, mul_comm]
  let w (t : ℕ) := F A t / g t
  have h0 : w 0 = 1 := by simp [w, F_zero, g]
  have hw (t : ℕ) : 0 < w t :=
    div_pos (P_pos (copies_psd (of_gram v hv) t) (fun x => hd x.2)) (hg t)
  have h := supermultiplicative_of_log_convex hw h0
    (normalize_lc (f := F A) (risingStep_pos m hp) hg he (spherical_ratio v hv hd))
  have pow (t : ℕ) : w 1 ^ t ≤ w t := by
    induction t with
    | zero => rw [pow_zero, h0]
    | succ t ih => rw [pow_succ]; exact (mul_le_mul_of_nonneg_right ih (hw 1).le).trans (h t 1)
  have h1 : w 1 = P A / (d.ascFactorial m : ℝ) := by simp [w, g, F_one]
  have e := pow k
  rw [h1, div_pow] at e
  change _ ≤ F A k / g k at e
  rw [le_div_iff₀' (hg k)] at e
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact e

end Fock

end PateAllOrders

end
