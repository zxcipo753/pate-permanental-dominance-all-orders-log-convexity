module

public import PateAllOrders.GaussianAdjoint

@[expose] public section

noncomputable section

namespace PateAllOrders.Wirtinger

open Finset MvPolynomial
open scoped Classical

variable {D : Type} [Fintype D]

def euler (u : D → D ⊕ D) (p : Poly D) := ∑ i, X (u i) * pderiv (u i) p

abbrev Grade (u : D → D ⊕ D) (m : ℕ) (p : Poly D) : Prop := euler u p = (m : Poly D)*p

abbrev anti (m : ℕ) (p : Poly D) := Grade Sum.inr m p
abbrev holo (m : ℕ) (p : Poly D) := Grade Sum.inl m p

variable {u : D → D ⊕ D} {p q : Poly D} {m n : ℕ}

theorem grade_free (h : ∀ i, pderiv (u i) p = 0) : Grade u 0 p := by
  simp [Grade, euler, h]

theorem grade_one (u : D → D ⊕ D) : Grade u 0 1 :=
  grade_free (fun _ => pderiv_one)

theorem grade_mul (hp : Grade u m p) (hq : Grade u n q) : Grade u (m+n) (p*q) := by
  have h : euler u (p*q) = euler u p * q + p * euler u q := by
    simp only [euler, pderiv_mul, mul_add, sum_add_distrib, mul_sum, sum_mul, mul_assoc]
    congr 1
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [Grade, h, hp, hq, Nat.cast_add]
  ring

theorem grade_pow (hp : Grade u m p) (k : ℕ) : Grade u (k*m) (p^k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact grade_one _
  | succ k ih => rw [pow_succ, Nat.add_one_mul]; exact grade_mul ih hp

theorem grade_sum {I : Type} (s : Finset I) (p : I → Poly D) (h : ∀ i ∈ s, Grade u m (p i)) :
    Grade u m (∑ i ∈ s, p i) := by
  unfold Grade euler
  simp only [map_sum, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl h

theorem grade_prod {I : Type} (s : Finset I) (p : I → Poly D) (h : ∀ i ∈ s, Grade u 1 (p i)) :
    Grade u s.card (∏ i ∈ s, p i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, card_empty]; exact grade_one _
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, mul_comm]
    exact grade_mul (ih fun j hj => h j (mem_insert_of_mem hj)) (h i (mem_insert_self _ _))

theorem grade_X (hu : Function.Injective u) (i : D) : Grade u 1 (X (u i)) := by
  simp [Grade, euler, pderiv_X, Pi.single_apply, hu.eq_iff]

theorem anti_adjoint (hp : holo m p) : anti m (adj p) := by
  have he : adj (euler Sum.inl p) = euler Sum.inr (adj p) := by
    simp only [euler, map_sum, map_mul]
    exact sum_congr rfl fun i _ => by
      change adj (Z i) * adj (dz i p) = B i * db i (adj p)
      rw [adj_Z, adj_db]
  rw [anti, Grade, ← he, hp, map_mul, map_natCast]

theorem coeff_euler (u : D → D ⊕ D) (p : Poly D) (s : (D ⊕ D) →₀ ℕ) :
    (euler u p).coeff s = (∑ i, (s (u i) : ℂ)) * p.coeff s := by
  rw [euler, coeff_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, mul_add]
    change (X (u i) * pderiv (u i) p).coeff s + (X (u i) * pderiv (u i) q).coeff s =
      (s (u i) : ℂ) * (p.coeff s + q.coeff s)
    rw [hp,hq,mul_add]
  | monomial t c =>
    rw [X_mul_pderiv_monomial, coeff_smul, nsmul_eq_mul, coeff_monomial]
    split
    · subst t; rfl
    · rw [mul_zero, mul_zero]

theorem grade_zero (h : Grade u 0 p) (i : D) : pderiv (u i) p = 0 := by
  apply MvPolynomial.ext
  intro s
  let t := s + Finsupp.single (u i) 1
  have he := coeff_euler u p t
  rw [h, Nat.cast_zero, zero_mul] at he
  change 0 = _ at he
  have hp : 0 < ∑ j, t (u j) := by
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨i,mem_univ _,by simp [t]⟩
  rw [← Nat.cast_sum] at he
  have hz : p.coeff t = 0 := (mul_eq_zero.mp he.symm).resolve_left
    (Nat.cast_ne_zero.mpr hp.ne')
  change (pderiv (u i) p).coeff s = 0
  rw [coeff_pderiv, hz, zero_mul]

theorem anti_derivative (h : anti (m+1) p) (i : D) : anti m (db i p) := by
  have he : db i (euler Sum.inr p) = db i p + euler Sum.inr (db i p) := by
    unfold euler db
    rw [map_sum]
    simp only [pderiv_mul, sum_add_distrib]
    congr 1
    · simp [pderiv_X, Pi.single_apply]
    · exact sum_congr rfl fun _ _ => by rw [pderiv_comm _ _ p]
  rw [h, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_succ, add_mul, one_mul,
    add_comm] at he
  exact (add_left_cancel he).symm

def number (p : Poly D) := ∑ i, (B i * db i p - dz i (db i p))

theorem energy (p q : Poly D) : pair p (number q) = ∑ i, pair (db i p) (db i q) := by
  rw [number, pair_sum]
  exact sum_congr rfl fun _ _ => adjoint _ _ _

theorem number_symm (p q : Poly D) : pair p (number q) = pair q (number p) := by
  rw [energy, energy]
  exact sum_congr rfl fun _ _ => pair_symm _ _

theorem differentiate_number (p : Poly D) (i : D) :
    db i (number p) = db i p + number (db i p) := by
  have he (j : D) :
      db i (B j * db j p - dz j (db j p)) =
      db i (B j) * db j p + (B j * db j (db i p) - dz j (db j (db i p))) := by
    unfold db dz
    rw [map_sub, pderiv_mul, pderiv_comm (Sum.inr i) (Sum.inl j),
      pderiv_comm (Sum.inr i) (Sum.inr j) p, add_sub_assoc]
  unfold number
  rw [map_sum]
  simp_rw [he]
  rw [sum_add_distrib]
  congr 1
  simp [B, db, pderiv_X, Pi.single_apply]

/-- The derivative lowers the antiholomorphic degree by one. Commuting it
past the number operator gives the exact extra copy of the energy. -/
theorem energy_bound (h : anti m p) : pair p (number p) ≤ m * pair p p := by
  induction m generalizing p with
  | zero =>
    have he (i : D) : db i p = 0 := grade_zero h i
    rw [energy]
    simp [he, pair_zero]
  | succ m ih =>
    have hn : pair (number p) (number p) ≤ ((m:ℝ)+1) * pair p (number p) := by
      rw [energy (number p), energy p, mul_sum]
      apply sum_le_sum
      intro i _
      rw [differentiate_number, pair_symm, pair_add]
      linarith [ih (anti_derivative h i)]
    let t := m+1
    have hs := pair_pos ((t : Poly D)*p - number p)
    rw [pair_sub, pair_nat, pair_symm _ p, pair_sub, pair_nat,
      pair_symm ((t : Poly D)*p - number p) (number p), pair_sub, pair_nat, pair_symm (number p) p] at hs
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((m:ℝ)+1))
    unfold t at hs
    rw [Nat.cast_succ] at hs ⊢
    linarith

theorem pure_energy (h : anti m p) (hf : holo 0 p) : pair p (number p) = m * pair p p := by
  have hn : number p = m * p := by
    have e (i : D) : dz i (db i p) = 0 := by
      rw [dz, db, pderiv_comm, grade_zero hf i, map_zero]
    simp only [number, e, sub_zero]
    exact h
  rw [hn, pair_nat]

end PateAllOrders.Wirtinger

end
