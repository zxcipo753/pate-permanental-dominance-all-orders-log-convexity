module

public import PateAllOrders.MixedMoments

@[expose] public section

noncomputable section

namespace PateAllOrders.Wirtinger

open MeasureTheory Finset MvPolynomial Fock
open scoped Classical ComplexOrder

abbrev Poly (D : Type) := MvPolynomial (D ⊕ D) ℂ

variable {D : Type}

abbrev dz (i : D) := pderiv (R := ℂ) (Sum.inl i : D ⊕ D)
abbrev db (i : D) := pderiv (R := ℂ) (Sum.inr i : D ⊕ D)
abbrev Z (i : D) : Poly D := X (Sum.inl i)
abbrev B (i : D) : Poly D := X (Sum.inr i)

def adj : Poly D →+* Poly D :=
  (rename (Equiv.sumComm D D)).toRingHom.comp (MvPolynomial.map (starRingEnd ℂ))

def ev (z : D → ℂ) : Poly D →+* ℂ := eval (Sum.elim z (star z))

theorem adj_dz (i : D) (p : Poly D) : dz i (adj p) = adj (db i p) := by
  have e := pderiv_rename (Equiv.sumComm D D).injective (Sum.inr i)
    (MvPolynomial.map (starRingEnd ℂ) p)
  rw [pderiv_map] at e
  exact e

theorem adj_db (i : D) (p : Poly D) : db i (adj p) = adj (dz i p) := by
  have e := pderiv_rename (Equiv.sumComm D D).injective (Sum.inl i)
    (MvPolynomial.map (starRingEnd ℂ) p)
  rw [pderiv_map] at e
  exact e

theorem adj_Z (i : D) : adj (Z i) = B i := by simp [adj, Z, B]

theorem ev_adj (p : Poly D) (z : D → ℂ) : ev z (adj p) = star (ev z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [ev, adj]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, star_add]
  | mul_X p a ih =>
    rw [map_mul, map_mul, ih, map_mul, star_mul, mul_comm]
    cases a <;> simp [ev, adj]

variable [Fintype D]

def avg (p : Poly D) := ∫ z, (gauss z : ℂ) * ev z p

theorem mon_density (s : (D ⊕ D) →₀ ℕ) (c : ℂ) (z : D → ℂ) :
    (gauss z : ℂ) * ev z (monomial s c) =
      c * kernel (s ∘ Sum.inl) (s ∘ Sum.inr) z := by
  rw [ev, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, kernel_eval]
  simp only [mon, Sum.elim_inl, Sum.elim_inr, Pi.star_apply, Function.comp_apply,
    star_prod, star_pow]
  ring

theorem integrable (p : Poly D) : Integrable (fun z => (gauss z : ℂ) * ev z p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add]; exact hp.add hq
  | monomial s c => simp_rw [mon_density]; exact (kernel_integrable _ _).const_mul _

theorem avg_add (p q : Poly D) : avg (p+q) = avg p + avg q := by
  simp only [avg, map_add, mul_add]
  exact integral_add (integrable p) (integrable q)

theorem avg_sub (p q : Poly D) : avg (p-q) = avg p - avg q := by
  simp only [avg, map_sub, mul_sub]
  exact integral_sub (integrable p) (integrable q)

theorem avg_monomial (s : (D ⊕ D) →₀ ℕ) (c : ℂ) :
    avg (monomial s c) =
      c * (if (s ∘ Sum.inl : D → ℕ) = s ∘ Sum.inr then (weight (s ∘ Sum.inl) : ℂ) else 0) := by
  simp_rw [avg, mon_density, integral_const_mul, kernel_integral]

/-- Gaussian integration by parts follows from the adjacent factorials at one coordinate. -/
theorem ibp (i : D) (p : Poly D) : avg (dz i p) = avg (B i * p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, avg_add, avg_add, hp, hq]
  | monomial s c =>
    let a (j : D) := s (.inl j)
    let b (j : D) := s (.inr j)
    let r (j : D) := a j - if j = i then 1 else 0
    have h1 : ((s - Finsupp.single (Sum.inl i : D ⊕ D) (1 : ℕ)) : D ⊕ D →₀ ℕ) ∘ Sum.inl = r := by
      funext j
      by_cases h : j = i
      · subst j; simp [r, a]
      · simp [r, a, h]
    have h2 : ((s - Finsupp.single (Sum.inl i : D ⊕ D) (1 : ℕ)) : D ⊕ D →₀ ℕ) ∘ Sum.inr = b := by
      funext j; simp [b]
    have h3 : ((s + Finsupp.single (Sum.inr i : D ⊕ D) (1 : ℕ)) : D ⊕ D →₀ ℕ) ∘ Sum.inl = a := by
      funext j; simp [a]
    have h4 : ((s + Finsupp.single (Sum.inr i : D ⊕ D) (1 : ℕ)) : D ⊕ D →₀ ℕ) ∘ Sum.inr = bump b i := by
      funext j
      by_cases h : j = i
      · subst j; simp [bump, b]
      · simp [bump, b, h]
    rw [dz, pderiv_monomial, mul_comm (B i), B, ← pow_one (X (Sum.inr i) : Poly D),
      ← monomial_add_single, avg_monomial, avg_monomial, h1, h2, h3, h4]
    change c * (a i : ℂ) * _ = _
    by_cases e : a = bump b i
    · have e' : r = b := by
        funext j; simp only [r, e, bump, Nat.add_sub_cancel]
      rw [ite_eq_left e', ite_eq_left e, e', e, bump_weight]
      simp only [bump, ↓reduceIte, Nat.cast_mul, mul_assoc]
    rw [ite_eq_right e, mul_zero]
    by_cases hi : a i = 0
    · rw [hi, Nat.cast_zero, mul_zero, zero_mul]
    have ne : r ≠ b := by
      intro hr
      apply e
      rw [← hr]
      funext j
      by_cases h : j = i
      · subst j; simp [r, bump, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
      · simp [r, bump, h]
    rw [ite_eq_right ne, mul_zero]

def pair (p q : Poly D) := (avg (adj p * q)).re

theorem pair_integral (p q : Poly D) : pair p q =
    ∫ z, gauss z * (star (ev z p) * ev z q).re := by
  rw [pair, avg]
  change RCLike.re (∫ z, (gauss z : ℂ) * ev z (adj p * q)) = _
  rw [← integral_re (integrable _)]
  simp_rw [RCLike.re_eq_complex_re, map_mul, ev_adj, real_mul_re]

theorem pair_symm (p q : Poly D) : pair p q = pair q p := by
  rw [pair_integral, pair_integral]
  congr 1
  funext z
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem pair_self (p : Poly D) : pair p p = ∫ z, gauss z * ‖ev z p‖^2 := by
  simp_rw [pair_integral, norm_square, Complex.ofReal_re]

theorem pair_pos (p : Poly D) : 0 ≤ pair p p := by
  rw [pair_self]
  exact integral_nonneg fun z => mul_nonneg (gauss_nonneg _) (sq_nonneg _)

theorem pair_add (p q r : Poly D) : pair p (q+r) = pair p q + pair p r := by
  rw [pair, mul_add, avg_add, Complex.add_re]
  rfl

theorem pair_sub (p q r : Poly D) : pair p (q-r) = pair p q - pair p r := by
  rw [pair, mul_sub, avg_sub, Complex.sub_re]
  rfl

theorem pair_sum {I : Type} [Fintype I] (p : Poly D) (q : I → Poly D) :
    pair p (∑ i, q i) = ∑ i, pair p (q i) := by
  simp only [pair_integral, map_sum, mul_sum, Complex.re_sum]
  apply integral_finsetSum
  intro i _
  have hi := (integrable (adj p * q i)).re
  simp only [RCLike.re_eq_complex_re, map_mul, ev_adj, real_mul_re] at hi
  exact hi

theorem pair_const (p q : Poly D) (x : ℝ) :
    pair p (C (x : ℂ) * q) = x * pair p q := by
  rw [pair_integral, pair_integral, ← integral_const_mul]
  congr 1
  funext z
  rw [map_mul, show ev z (C (x : ℂ)) = x from eval_C (x : ℂ), mul_left_comm, real_mul_re]
  ring

theorem pair_nat (p q : Poly D) (k : ℕ) :
    pair p ((k : Poly D)*q) = k * pair p q := by
  simpa only [Complex.ofReal_natCast, map_natCast] using pair_const p q k

theorem pair_zero (p : Poly D) : pair p 0 = 0 := by simp [pair_integral]

theorem adjoint (i : D) (p q : Poly D) :
    pair p (B i * q - dz i q) = pair (db i p) q := by
  have h := ibp i (adj p * q)
  rw [dz, pderiv_mul, avg_add, ← mul_assoc, mul_comm (B i), mul_assoc] at h
  change avg (dz i (adj p) * q) + avg (adj p * dz i q) = _ at h
  rw [adj_dz] at h
  rw [pair, mul_sub, avg_sub, ← h, add_sub_cancel_right]
  rfl

end PateAllOrders.Wirtinger

end
