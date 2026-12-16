module

public import Mathlib

@[expose] public section

noncomputable section

namespace PateAllOrders.GammaBlocks

open Finset Filter Real
open Set (Ici)
open scoped Topology

-- Each group of m terms of the radial product offsets one normalizing term.
def shift (m d j i : ℕ) (x : ℝ) :=
  (d : ℝ) + m*x + ((j*m+i : ℕ) : ℝ)

def term (m d j i : ℕ) (x : ℝ) :=
  log (1+x+j) - log (shift m d j i x)

def first (m d j i : ℕ) (x : ℝ) :=
  1/(1+x+j) - (m:ℝ)/shift m d j i x

def second (m d j i : ℕ) (x : ℝ) :=
  ((m:ℝ)/shift m d j i x)^2 - (1/(1+x+j))^2

def block (m d j : ℕ) (x : ℝ) := ∑ i ∈ range m, term m d j i x

variable {m d : ℕ} {x : ℝ}

theorem shift_pos (hd : 0 < d) (hx : 0 ≤ x) (j i : ℕ) :
    0 < shift m d j i x := by unfold shift; positivity

theorem shift_deriv (m d j i : ℕ) (x : ℝ) :
    HasDerivAt (shift m d j i) (m:ℝ) x := by
  unfold shift
  simpa only [mul_one] using
    ((((hasDerivAt_id' x).const_mul (m : ℝ)).const_add (d:ℝ)).add_const ((j*m+i:ℕ):ℝ))

theorem term_deriv (hd : 0 < d) (hx : 0 ≤ x) (j i : ℕ) :
    HasDerivAt (term m d j i) (first m d j i x) x := by
  have h := ((hasDerivAt_id' x).const_add 1).add_const (j:ℝ)
  exact (h.log (by dsimp; positivity)).sub
    ((shift_deriv m d j i x).log (shift_pos hd hx j i).ne')

theorem first_deriv (hd : 0 < d) (hx : 0 ≤ x) (j i : ℕ) :
    HasDerivAt (first m d j i) (second m d j i x) x := by
  have h := ((hasDerivAt_id' x).const_add 1).add_const (j:ℝ)
  have h1 := (hasDerivAt_const x (1:ℝ)).fun_div h (by dsimp; positivity)
  have h2 := (hasDerivAt_const x (m:ℝ)).fun_div (shift_deriv m d j i x)
    (shift_pos hd hx j i).ne'
  convert h1.sub h2 using 1
  · funext y; rfl
  · unfold second; field_simp; ring

theorem reciprocal_pair {a b u r : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (h : a+b ≤ 2*r*u) : 2*(1/u)^2 ≤ (r/a)^2 + (r/b)^2 := by
  have h1 : 2*(1/u) ≤ r/a + r/b := by
    have hh := mul_le_mul_of_nonneg_left h (add_pos ha hb).le
    field_simp
    nlinarith [sq_nonneg (a-b)]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  nlinarith [sq_nonneg (r/a-r/b)]

theorem second_sum (hd : 0 < d) (hr : 2*d ≤ m+1) (hx : 0 ≤ x) (j : ℕ) :
    0 ≤ ∑ i ∈ range m, second m d j i x := by
  let f i := second m d j i x
  have h : 0 ≤ ∑ i ∈ range m, (f i + f (m-1-i)) := by
    apply sum_nonneg
    intro i hi
    have ht : d + (j*m+i) + (d + (j*m+(m-1-i))) ≤ 2*m + 2*(j*m) := by
      have := mem_range.mp hi
      omega
    have hr' : (d:ℝ)+((j*m+i:ℕ):ℝ)+(d+((j*m+(m-1-i):ℕ):ℝ)) ≤
        2*m+2*((j*m:ℕ):ℝ) := by exact_mod_cast ht
    have hs : shift m d j i x + shift m d j (m-1-i) x ≤ 2*m*(1+x+j) := by
      unfold shift
      rw [Nat.cast_mul j m] at hr'
      linarith
    have hp := reciprocal_pair (u := 1+x+j) (r := (m:ℝ))
      (shift_pos hd hx _ _) (shift_pos hd hx _ _) (by positivity) hs
    unfold f second
    linarith
  rw [sum_add_distrib, sum_range_reflect] at h
  change 0 ≤ ∑ i ∈ range m, f i
  linarith

theorem convex_block (hd : 0 < d) (hr : 2*d ≤ m+1) (j : ℕ) :
    ConvexOn ℝ (Ici 0) (block m d j) := by
  let f' (x : ℝ) := ∑ i ∈ range m, first m d j i x
  let f'' (x : ℝ) := ∑ i ∈ range m, second m d j i x
  have h1 (x : ℝ) (hx : 0 ≤ x) : HasDerivAt (block m d j) (f' x) x :=
    HasDerivAt.fun_sum (u := range m) (A := term m d j) (A' := fun i => first m d j i x)
      (fun i _ => term_deriv hd hx j i)
  have h2 (x : ℝ) (hx : 0 ≤ x) : HasDerivAt f' (f'' x) x :=
    HasDerivAt.fun_sum (u := range m) (A := first m d j) (A' := fun i => second m d j i x)
      (fun i _ => first_deriv hd hx j i)
  exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
    (fun x hx => (h1 x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h1 x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (h2 x (interior_subset hx)).hasDerivWithinAt)
    (fun _ hx => second_sum hd hr (interior_subset hx) j)

def offset (m d n : ℕ) (x : ℝ) :=
  (m:ℝ) * ∑ j ∈ range n, log (1+x+j) -
    ∑ i ∈ range (n*m), log ((d:ℝ)+m*x+i)

theorem convex_offset (hd : 0 < d) (hr : 2*d ≤ m+1) (n : ℕ) :
    ConvexOn ℝ (Ici 0) (offset m d n) := by
  induction n with
  | zero =>
    have he : offset m d 0 = fun _ => 0 := by funext x; simp [offset]
    rw [he]
    exact convexOn_const _ (convex_Ici _)
  | succ n ih =>
    apply (ih.add (convex_block hd hr n)).congr
    intro x _
    rw [Pi.add_apply, offset, offset, Nat.succ_mul, sum_range_add _ (n*m) m,
      sum_range_succ, block]
    simp only [term, shift, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    ring

/-- The hypotheses describe positivity and convexity of Gaussian moments
weighted by every integral power of the squared radius. -/
theorem normalize (hd : 0 < d) (hr : 2*d ≤ m+1) {g : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ x → 0 < g x)
    (h : ∀ k : ℕ, ConvexOn ℝ (Ici 0) (fun x =>
      log (g x) + ∑ i ∈ range k, log ((d:ℝ)+m*x+i))) :
    ConvexOn ℝ (Ici 0) (fun x => log (g x / Gamma (1+x)^m)) := by
  let approx (n : ℕ) (x : ℝ) := log (g x) - m * BohrMollerup.logGammaSeq (1+x) n
  have hc (n : ℕ) : ConvexOn ℝ (Ici 0) (approx n) := by
    have h0 := (h ((n+1)*m)).add (convex_offset hd hr (n+1))
    refine ⟨convex_Ici _,?_⟩
    intro x hx y hy a b ha hb hab
    have h1 := h0.2 hx hy ha hb hab
    simp only [smul_eq_mul, Pi.add_apply, offset] at h1
    simp only [smul_eq_mul, approx, BohrMollerup.logGammaSeq]
    linear_combination h1 + ((m:ℝ) * (log n + log n.factorial)) * hab
  have ht (x : ℝ) (hx : 0 ≤ x) : Tendsto (fun n => approx n x) atTop
      (𝓝 (log (g x / Gamma (1+x)^m))) := by
    have hx' : 0 < 1+x := by positivity
    rw [log_div (hg x hx).ne' (pow_pos (Gamma_pos_of_pos hx') _).ne', log_pow]
    exact tendsto_const_nhds.sub ((BohrMollerup.tendsto_log_gamma hx').const_mul (m:ℝ))
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  have hz := (convex_Ici (0:ℝ) (𝕜 := ℝ)) hx hy ha hb hab
  exact le_of_tendsto_of_tendsto (ht _ hz)
    (((ht x hx).const_mul a).add ((ht y hy).const_mul b))
    (Eventually.of_forall fun n => (hc n).2 hx hy ha hb hab)

end PateAllOrders.GammaBlocks

end
