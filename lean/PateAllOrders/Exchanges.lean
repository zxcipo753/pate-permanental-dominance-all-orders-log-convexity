module

public import PateAllOrders.Creation

@[expose] public section

noncomputable section

namespace PateAllOrders.Bargmann

open Finset MvPolynomial
open scoped Classical

variable {D : Type} [Fintype D]

/-- Normal ordering by the number of internal pairings. At level h we
sum over ordered strings of h derivatives and divide by h factorial. -/
def K : ℕ → Form D → Form D → Form D → Form D → ℂ :=
  Nat.rec (motive := fun _ => Form D → Form D → Form D → Form D → ℂ)
    (fun f g p q => ip (ann f g) (ann p q))
    (fun n prev f g p q =>
      (∑ i, prev (pderiv i f) g (pderiv i p) q) / ((n:ℂ)+1))

variable (f g p q r : Form D) (a : ℂ)

theorem K_zero : K 0 f g p q = ip g (f * ann p q) := apply_ann' _ _ _
theorem K_zero' : K 0 f g p q = ip (p * ann f g) q := apply_ann _ _ _

theorem K_succ (n : ℕ) : K (n+1) f g p q =
    (∑ i, K n (pderiv i f) g (pderiv i p) q) / ((n:ℂ)+1) := rfl

theorem K_nn (h : ℕ) : 0 ≤ (K h f g f g).re := by
  induction h generalizing f with
  | zero => exact sq_nn _
  | succ h ih =>
    rw [K_succ, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.div_ofReal_re, Complex.re_sum]
    exact div_nonneg (sum_nonneg fun i _ => ih _) (by positivity)

theorem K_add (h : ℕ) : K h (f+r) g p q = K h f g p q + K h r g p q := by
  induction h generalizing f p r with
  | zero => simp only [K_zero, add_mul, ip_add]
  | succ n ih => simp only [K_succ, map_add, ih, sum_add_distrib, add_div]

theorem K_scale (h : ℕ) : K h (C a*f) g p q = a * K h f g p q := by
  induction h generalizing f p with
  | zero => rw [K_zero, mul_assoc, ip_scale, K_zero]
  | succ n ih => simp only [K_succ, pderiv_C_mul, ih, ← mul_sum, mul_div_assoc]

theorem K_empty (h : ℕ) : K h 0 g p q = 0 := by
  simpa only [map_zero, zero_mul] using K_scale 1 g p q 0 h

theorem K_sum {I : Type} (s : Finset I) (u : I → Form D) (h : ℕ) :
    K h (∑ j ∈ s, u j) g p q = ∑ j ∈ s, K h (u j) g p q := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, K_empty]
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, K_add, ih]

theorem K_sum_g {I : Type} (s : Finset I) (u : I → Form D) (c : I → ℂ) (h : ℕ) :
    K h f (∑ j ∈ s, C (c j) * u j) p q = ∑ j ∈ s, star (c j) * K h f (u j) p q := by
  induction h generalizing f p with
  | zero => simp only [K_zero, ip_sum', ip_scale']
  | succ n ih =>
    simp only [K_succ, ih, mul_div_assoc', ← sum_div]
    simp only [mul_sum]
    rw [sum_comm]

theorem K_sum_p {I : Type} (s : Finset I) (u : I → Form D) (c : I → ℂ) (h : ℕ) :
    K h f g (∑ j ∈ s, C (c j) * u j) q = ∑ j ∈ s, star (c j) * K h f g (u j) q := by
  induction h generalizing f u with
  | zero => simp only [K_zero', sum_mul, mul_assoc, ip_sum', ip_scale']
  | succ n ih =>
    simp only [K_succ, map_sum, pderiv_C_mul, ih, mul_div_assoc', ← sum_div]
    simp only [mul_sum]
    rw [sum_comm]

theorem K_X_zero (a : D) :
    K 0 (X a * f) g p q = K 0 f (pderiv a g) p q := by
  rw [K_zero, mul_assoc, raise, K_zero]

/-- Commuting a creation past the marked derivatives gives exactly
one additional way to consume a marked column. -/
theorem K_X (a : D) (h : ℕ) :
    K (h+1) (X a * f) g p q =
      K (h+1) f (pderiv a g) p q + K h f g (pderiv a p) q := by
  have step (n : ℕ) (u w : Form D) :
      K (n+1) (X a * u) g w q =
        (K n u g (pderiv a w) q +
          ∑ i, K n (X a*pderiv i u) g (pderiv i w) q) / ((n:ℂ)+1) := by
    rw [K_succ]
    simp only [pderiv_mul, K_add, sum_add_distrib]
    congr 2
    rw [sum_eq_single a]
    · rw [pderiv_X_self, one_mul]
    · intro i _ hi
      rw [pderiv_X_of_ne (Ne.symm hi), zero_mul, K_empty]
    · exact fun hi => (hi (mem_univ _)).elim
  induction h generalizing f p with
  | zero =>
    rw [step, K_succ f]
    simp only [K_X_zero, Nat.cast_zero, zero_add, div_one, add_comm]
  | succ h ih =>
    rw [step, K_succ f (pderiv a g)]
    simp_rw [ih, sum_add_distrib, pderiv_comm a _ p]
    have eq : (∑ i, K h (pderiv i f) g (pderiv i (pderiv a p)) q) =
        K (h+1) f g (pderiv a p) q * ((h:ℂ)+1) := by
      rw [K_succ, div_mul_cancel₀ _ (by exact_mod_cast (Nat.succ_ne_zero h))]
    rw [eq, Nat.cast_succ]
    have hn : (h:ℂ)+1+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (h+1)
    field_simp
    ring

def line (v : D → ℂ) : Form D := ∑ i, C (star (v i)) * X i
def diff (v : D → ℂ) (p : Form D) : Form D := ∑ i, C (v i) * pderiv i p

theorem d_line (v : D → ℂ) (a : D) : pderiv a (line v) = C (star (v a)) := by
  simp [line, pderiv_X, Pi.single_apply]

theorem line_adj (v : D → ℂ) : ip (line v * p) q = ip p (diff v q) := by
  simp only [line, diff, sum_mul, mul_assoc, ip_sum', ip_sum, ip_scale', star_star, lower, ip_scale]

theorem K_line (v : D → ℂ) (h : ℕ) :
    K h (line v * f) g p q = K h f (diff v g) p q +
      if h = 0 then 0 else K (h-1) f g (diff v p) q := by
  unfold line diff
  rw [sum_mul, K_sum, K_sum_g]
  cases h with
  | zero => simp only [mul_assoc, K_scale, K_X_zero, ↓reduceIte, add_zero]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, K_sum_p, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by rw [mul_assoc, K_scale, K_X, mul_add]

theorem K_unit (h : ℕ) : K h 1 g p q = if h = 0 then ip (p*g) q else 0 := by
  cases h with
  | zero => rw [K_zero, one_mul, apply_ann, ite_eq_left rfl]
  | succ h => simp [K_succ, K_empty]

end PateAllOrders.Bargmann

end
