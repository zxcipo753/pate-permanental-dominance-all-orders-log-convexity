module

public import PateAllOrders.Tangential

@[expose] public section

noncomputable section

namespace PateAllOrders.Bargmann

open Finset MvPolynomial MeasureTheory Wirtinger
open scoped Classical ComplexOrder

abbrev Form (D : Type) := MvPolynomial D ℂ

variable {D : Type}

def liftZ : Form D →ₐ[ℂ] Wirtinger.Poly D := MvPolynomial.rename Sum.inl

theorem lift_eval (p : Form D) (z : D → ℂ) : ev z (liftZ p) = eval z p :=
  eval_rename _ _ _

theorem lift_d (i : D) (p : Form D) :
    dz i (liftZ p) = liftZ (pderiv i p) :=
  pderiv_rename Sum.inl_injective _ _

theorem lift_free (i : D) (p : Form D) : db i (liftZ p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => dsimp only [liftZ]; rw [rename_C, db, pderiv_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p j hp =>
    rw [map_mul, db, pderiv_mul, hp, zero_mul]
    dsimp only [liftZ]
    rw [rename_X, pderiv_X_of_ne (by simp), mul_zero, zero_add]

variable [Fintype D]

/-- The first variable is conjugate linear. -/
def ip (p q : Form D) : ℂ := avg (adj (liftZ p) * liftZ q)

theorem ip_integral (p q : Form D) : ip p q =
    ∫ z, (Fock.gauss z : ℂ) * star (eval z p) * eval z q := by
  simp only [ip, avg, map_mul, ev_adj, lift_eval, mul_assoc]

theorem flip (p q : Form D) : star (ip p q) = ip q p := by
  rw [ip_integral, ip_integral, Complex.star_def, ← integral_conj]
  congr 1
  funext z
  simp only [map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
  ring

theorem ip_add (p q r : Form D) : ip p (q+r) = ip p q + ip p r := by
  rw [ip, map_add, mul_add, avg_add]
  rfl

theorem ip_sub (p q r : Form D) : ip p (q-r) = ip p q - ip p r := by
  rw [ip, map_sub, mul_sub, avg_sub]
  rfl

theorem ip_scale (p q : Form D) (a : ℂ) : ip p (C a * q) = a * ip p q := by
  rw [ip_integral, ip_integral, ← integral_const_mul]
  congr 1
  funext z
  rw [map_mul, eval_C]
  ring

theorem ip_scale' (p q : Form D) (a : ℂ) : ip (C a * p) q = star a * ip p q := by
  rw [← flip, ip_scale, star_mul, flip, mul_comm]

@[simp] theorem ip_zero (p : Form D) : ip p 0 = 0 := by simp [ip_integral]

theorem ip_sum {I : Type} (s : Finset I) (p : Form D) (q : I → Form D) :
    ip p (∑ i ∈ s, q i) = ∑ i ∈ s, ip p (q i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, ip_add, ih]

theorem ip_sum' {I : Type} (s : Finset I) (p : Form D) (q : I → Form D) :
    ip (∑ i ∈ s, q i) p = ∑ i ∈ s, ip (q i) p := by
  rw [← flip, ip_sum, star_sum]
  exact sum_congr rfl fun _ _ => flip _ _

theorem ip_nat (p q : Form D) (n : ℕ) : ip p (n*q) = n * ip p q := by
  simpa only [map_natCast] using ip_scale p q n

theorem ip_nat' (p q : Form D) (n : ℕ) : ip ((n : Form D) * p) q = (n : ℂ) * ip p q := by
  simp only [← show C (n:ℂ) = (n:Form D) from map_natCast C n, ip_scale', star_natCast]

theorem ip_one : ip (1 : Form D) 1 = 1 := by
  have h := avg_monomial (D := D) 0 1
  simpa [ip, Fock.weight, Function.comp_def] using h

def sq (p : Form D) : ℝ := (ip p p).re

theorem sq_cast (p : Form D) : (sq p : ℂ) = ip p p := by
  have h := congrArg Complex.im (flip p p)
  rw [Complex.star_def, Complex.conj_im] at h
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

theorem sq_nn (p : Form D) : 0 ≤ sq p := pair_pos (liftZ p)

theorem lower (i : D) (p q : Form D) : ip (X i * p) q = ip p (pderiv i q) := by
  have h := ibp i (adj (liftZ p) * liftZ q)
  rw [dz, pderiv_mul, adj_dz, lift_free, map_zero, zero_mul, zero_add, lift_d] at h
  rw [ip, map_mul, map_mul, mul_assoc,
    show liftZ (X i) = Wirtinger.Z i from rename_X _ _, adj_Z, ← h]
  rfl

theorem raise (i : D) (p q : Form D) : ip p (X i * q) = ip (pderiv i p) q := by
  rw [← flip, lower, flip]

theorem exists_ann (p q : Form D) :
    ∃ y : Form D, ∀ r, ip r y = ip (p * r) q := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C a =>
    exact ⟨C (star a)*q, fun r => by rw [ip_scale, ip_scale']⟩
  | add p f hp hf =>
    obtain ⟨x,hx⟩ := hp q
    obtain ⟨y,hy⟩ := hf q
    refine ⟨x+y, fun r => ?_⟩
    rw [ip_add, hx, hy, add_mul, ← flip q (_ + _), ip_add, star_add, flip, flip]
  | mul_X p i hp =>
    obtain ⟨x,hx⟩ := hp (pderiv i q)
    exact ⟨x, fun r => by rw [hx, mul_comm p (X i), mul_assoc, lower]⟩

def ann (p q : Form D) := (exists_ann p q).choose

theorem apply_ann (p q r : Form D) : ip r (ann p q) = ip (p*r) q :=
  (exists_ann p q).choose_spec r

theorem apply_ann' (p q r : Form D) : ip (ann p q) r = ip q (p*r) := by
  rw [← flip, apply_ann, flip]

theorem sq_sub (p q : Form D) : sq (p-q) = sq p - 2*(ip p q).re + sq q := by
  rw [sq, ip_sub, ← flip p (p-q), ← flip q (p-q), ip_sub, ip_sub, ← flip p q]
  simp only [sq, Complex.star_def, Complex.sub_re, Complex.conj_re]
  ring

theorem variational (p q : Form D) (x : ℝ) :
    2*x*(ip p q).re - x^2 * sq q ≤ sq p := by
  have h := sq_nn (p - C (x:ℂ)*q)
  rw [sq_sub, ip_scale, real_mul_re,
    show sq (C (x:ℂ) * q) = (ip (C (x:ℂ) * q) (C (x:ℂ) * q)).re from rfl,
    ip_scale', ip_scale, show star (x:ℂ) = x by simp, real_mul_re, real_mul_re] at h
  unfold sq at h ⊢
  linarith

theorem cs (p q : Form D) : ‖ip p q‖^2 ≤ sq p * sq q := by
  let z := ip q p
  have hz : ip p q = star z := (flip _ _).symm
  have he : (ip p (C z * q)).re = ‖z‖^2 := by
    rw [ip_scale, hz, mul_comm, norm_square, Complex.ofReal_re]
  have hf : sq (C z * q) = ‖z‖^2 * sq q := by
    rw [sq, ip_scale', ip_scale, ← mul_assoc, norm_square, real_mul_re]; rfl
  rw [hz, norm_star]
  have h (x : ℝ) := variational p (C z * q) x
  rw [he,hf] at h
  rcases (sq_nn q).eq_or_lt with hq | hq
  · rw [← hq, mul_zero]
    by_contra! hn
    have ht := h ((sq p + 1)/‖z‖^2)
    rw [← hq, mul_zero, mul_zero, sub_zero, mul_assoc,
      div_mul_cancel₀ _ hn.ne'] at ht
    linarith [sq_nn p]
  · have ht := h (1/sq q)
    field_simp at ht
    linarith

end PateAllOrders.Bargmann

end
