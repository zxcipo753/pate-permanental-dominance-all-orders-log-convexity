module

public import PateAllOrders.RankOne

@[expose] public section

noncomputable section

namespace PateAllOrders

open Finset Filter
open scoped Classical ComplexOrder Topology

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

/-- Compare successive quotients, including the first quotient Q₁/Q₀. -/
theorem supermultiplicative_of_log_convex {q : ℕ → ℝ} (hq : ∀ t, 0 < q t)
    (h0 : q 0 = 1) (h : ∀ t, q (t+1)^2 ≤ q t * q (t+2)) (i j : ℕ) :
    q i * q j ≤ q (i+j) := by
  have mono : Monotone (fun n => q (n+1) / q n) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [div_le_div_iff₀ (hq _) (hq _), ← pow_two, mul_comm (q (n+2))]
    exact h n
  induction j with
  | zero => rw [h0, mul_one, add_zero]
  | succ j ih =>
    have hm : q (j+1) / q j ≤ q (i+j+1) / q (i+j) := mono (Nat.le_add_left j i)
    have h1 := mul_le_mul_of_nonneg_left hm (mul_pos (hq i) (hq j)).le
    have h2 := mul_le_mul_of_nonneg_right ih (div_pos (hq (i+j+1)) (hq (i+j))).le
    have e := h1.trans h2
    rw [mul_assoc, mul_div_cancel₀ _ (hq j).ne', mul_div_cancel₀ _ (hq (i+j)).ne'] at e
    exact e

theorem log_convex_consequences (ha : A.PosSemidef) (hd : PositiveDiag A)
    (lc : ∀ t, Q A (t+1)^2 ≤ Q A t * Q A (t+2)) :
    (∀ i j, Q A i * Q A j ≤ Q A (i+j)) ∧ (∀ k, P A ^ k ≤ Q A k) := by
  have h := supermultiplicative_of_log_convex (Q_pos ha hd) (Q_zero A) lc
  refine ⟨h, power_of_ratio ha (fun k _ => ?_)⟩
  simpa only [Q_one, Nat.add_comm 1] using h 1 k

/-- K-step bootstrap. The correction factors may decrease, but the later
factors must be bounded below by the indicated fraction of the starting one. -/
theorem stopping_test {q b : ℕ → ℝ} {p L : ℝ} (hq : ∀ t, 0 < q t)
    (hb : ∀ t, 0 < b t) (hp : 0 ≤ p) (hl : 0 < L) (K : ℕ)
    (initial : ∀ j, j ≤ K+1 → p^j ≤ q j)
    (test : p * max 1 (b K / L) ≤ q (K+1) / q K)
    (floorBound : ∀ t, K ≤ t → min (b K) L ≤ b t)
    (s2 : ∀ t, q (t+1)/q t * (b (t+1)/b t) ≤ q (t+2)/q (t+1))
    (k : ℕ) : p^k ≤ q k := by
  let r (t : ℕ) := q (t+1)/q t
  have hm : Monotone (fun t => r t / b t) := by
    apply monotone_nat_of_le_succ
    intro t
    have h : r t * (b (t+1)/b t) ≤ r (t+1) := s2 t
    rw [← mul_div_assoc, div_le_iff₀ (hb t)] at h
    exact (div_le_div_iff₀ (hb t) (hb (t+1))).mpr h
  have lower (t : ℕ) (ht : K ≤ t) : p ≤ r t := by
    have h := (div_le_div_iff₀ (hb K) (hb t)).mp (hm ht)
    apply le_of_mul_le_mul_right _ (hb K)
    apply le_trans _ h
    have e : b K ≤ max 1 (b K/L) * b t := by
      rcases le_total (b K) L with hL | hL
      · have h' := floorBound t ht
        rw [min_eq_left hL] at h'
        exact h'.trans (le_mul_of_one_le_left (hb t).le (le_max_left _ _))
      · have h' := floorBound t ht
        rw [min_eq_right hL] at h'
        exact (div_le_iff₀ hl).mp (le_max_right 1 (b K/L)) |>.trans
          (mul_le_mul_of_nonneg_left h' (le_trans zero_le_one (le_max_left _ _)))
    exact (mul_le_mul_of_nonneg_left e hp).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right test (hb t).le)
  induction k with
  | zero => exact initial _ (by omega)
  | succ k ih =>
    by_cases hk : k < K
    · exact initial _ (by omega)
    have h := lower k (by omega)
    unfold r at h
    rw [le_div_iff₀ (hq k)] at h
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih hp).trans h

def bFactor (m d t : ℕ) : ℝ :=
  ∏ i ∈ range (m-1), ((m : ℝ)*t + d + i) / ((t : ℝ)+1)

theorem bFactor_pos (m : ℕ) {d : ℕ} (hd : 0 < d) (k : ℕ) : 0 < bFactor m d k :=
  prod_pos fun _ _ => by positivity

theorem bFactor_floor {m d : ℕ} (hm : 0 < m) (hd : 0 < d) {i j : ℕ} (hij : i ≤ j) :
    min (bFactor m d i) ((m : ℝ)^(m-1)) ≤ bFactor m d j := by
  let a := ((i : ℝ)+1)/((j : ℝ)+1)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ 1-a := sub_nonneg.mpr
    ((div_le_one₀ (by positivity : 0 < (j : ℝ)+1)).mpr
      (by exact_mod_cast Nat.add_le_add_right hij 1))
  let x (k u : ℕ) := ((m : ℝ)*k + d + u) / ((k : ℝ)+1)
  have hx (k u : ℕ) : 0 < x k u := by unfold x; positivity
  have h (u : ℕ) : a * Real.log (x i u) + (1-a) * Real.log m ≤ Real.log (x j u) := by
    have e : a * x i u + (1-a)*(m : ℝ) = x j u := by
      unfold a x
      field_simp
      ring
    have t := strictConcaveOn_log_Ioi.concaveOn.2
      (show x i u ∈ Set.Ioi (0 : ℝ) from hx i u)
      (show (m : ℝ) ∈ Set.Ioi (0 : ℝ) from Nat.cast_pos.mpr hm) ha hb (by ring)
    simp only [smul_eq_mul, e] at t
    exact t
  have s := sum_le_sum (s := range (m-1)) (fun u _ => h u)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← Real.log_prod (fun u _ => (hx i u).ne'),
    ← Real.log_prod (fun u _ => (hx j u).ne'), sum_const, card_range, nsmul_eq_mul,
    ← Real.log_pow] at s
  have hh : 0 < (m : ℝ)^(m-1) := by positivity
  apply (Real.log_le_log_iff (lt_min (bFactor_pos m hd i) hh) (bFactor_pos m hd j)).mp
  apply le_trans _ s
  let y := min (bFactor m d i) ((m : ℝ)^(m-1))
  have hy : 0 < y := lt_min (bFactor_pos m hd i) hh
  change Real.log y ≤ a * Real.log (bFactor m d i) + (1-a)*Real.log ((m : ℝ)^(m-1))
  calc
    _ = a * Real.log y + (1-a) * Real.log y := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log hy (min_le_left _ _)) ha)
      (mul_le_mul_of_nonneg_left (Real.log_le_log hy (min_le_right _ _)) hb)

end PateAllOrders

end
