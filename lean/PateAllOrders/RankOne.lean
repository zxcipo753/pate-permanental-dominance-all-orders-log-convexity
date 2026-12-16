module

public import PateAllOrders.DirectSum

@[expose] public section

noncomputable section

namespace PateAllOrders

open Equiv Finset
open scoped Classical ComplexOrder Kronecker

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {A : Matrix I I ℂ} {B : Matrix J J ℂ}

omit [DecidableEq I] in
theorem rank_one_factors (h : A.rank ≤ 1) :
    ∃ s t : I → ℂ, ∀ i j, A i j = s i * t j := by
  by_cases hz : ∀ i j, A i j = 0
  · exact ⟨0,0,fun i j => by rw [hz]; simp⟩
  push Not at hz
  obtain ⟨x,y,hxy⟩ := hz
  refine ⟨fun i => A i y, fun j => A x j / A x y, fun i j => ?_⟩
  let M := A.submatrix ![i,x] ![j,y]
  have he : M.det = 0 := by
    by_contra hd
    have h1 : M.rank ≤ 1 := (A.rank_submatrix_le _ _).trans h
    rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at h1
    omega
  rw [Matrix.det_fin_two] at he
  rw [← mul_div_assoc, eq_div_iff hxy]
  exact sub_eq_zero.mp he

omit [DecidableEq I] [DecidableEq J] in
theorem rank_one_prod (h : A.rank ≤ 1) (u : J → I) (σ : Perm J) :
    (∏ j, A (u j) (u (σ j))) = ∏ j, A (u j) (u j) := by
  obtain ⟨s,t,he⟩ := rank_one_factors h
  simp only [he, prod_mul_distrib]
  exact congrArg ((∏ j, s (u j)) * ·) (Equiv.prod_comp σ (t ∘ u))

theorem rank_one_P (ha : A.PosSemidef) (hr : A.rank ≤ 1) :
    P A = ((Fintype.card I).factorial : ℝ) * D A := by
  apply Complex.ofReal_injective
  rw [P_cast ha, Complex.ofReal_mul, Complex.ofReal_natCast, D_cast ha, perm_eq_sum]
  have he (σ : Perm I) : mono A σ = ∏ i, A i i := rank_one_prod hr id σ
  simp only [he, sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem rank_one_F (ha : A.PosSemidef) (hr : A.rank ≤ 1) (k : ℕ) :
    F A k = ((k * Fintype.card I).factorial : ℝ) * D A ^ k := by
  apply Complex.ofReal_injective
  rw [F, P_cast (copies_psd ha k), Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, D_cast ha, perm_eq_sum]
  have he (σ : Perm (Fin k × I)) : mono (copies A k) σ = (∏ i, A i i)^k := by
    refine (rank_one_prod hr Prod.snd σ).trans ?_
    rw [Fintype.prod_prod_type]
    simp only [prod_const, card_univ, Fintype.card_fin]
  simp only [he, sum_const, card_univ, Fintype.card_perm, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]

theorem rank_one_factorial (m k : ℕ) :
    (k+1)^m * m.factorial ≤ (k*m+1).ascFactorial m := by
  rw [Nat.ascFactorial_eq_prod_range, ← Nat.one_ascFactorial m, Nat.ascFactorial_eq_prod_range]
  have he : (k+1)^m = ∏ _i ∈ range m, (k+1) := by rw [prod_const,card_range]
  rw [he, ← prod_mul_distrib]
  apply prod_le_prod
  intro i hi
  have hm := Nat.mul_le_mul_left k (show i+1 ≤ m from mem_range.mp hi)
  nlinarith

theorem rank_one_ratio (ha : A.PosSemidef) (hr : A.rank ≤ 1) (k : ℕ) :
    P A * Q A k ≤ Q A (k+1) := by
  let m := Fintype.card I
  have hd : 0 ≤ D A := prod_nonneg fun i _ => (diagonal_real ha i).1
  have he : ((k : ℝ)+1)^m * (m.factorial : ℝ) ≤ ((k*m+1).ascFactorial m : ℝ) := by
    exact_mod_cast rank_one_factorial m k
  rw [Q, Q, rank_one_P ha hr, rank_one_F ha hr, rank_one_F ha hr, Nat.add_one_mul,
    ← Nat.factorial_mul_ascFactorial, Nat.factorial_succ, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, pow_succ (D A)]
  convert mul_le_mul_of_nonneg_right he
    (show 0 ≤ ((k*m).factorial : ℝ) * D A ^ k * D A * (k.factorial : ℝ)^m by positivity)
    using 1 <;> unfold m <;> ring

theorem power_of_ratio (ha : A.PosSemidef)
    (hs : ∀ k, 1 ≤ k → P A * Q A k ≤ Q A (k+1)) (k : ℕ) :
    P A ^ k ≤ Q A k := by
  induction k with
  | zero => rw [pow_zero, Q_zero]
  | succ k ih =>
    rw [pow_succ']
    apply (mul_le_mul_of_nonneg_left ih (permanent_re_nonneg ha)).trans
    by_cases h : k = 0
    · subst k; rw [Q_zero, Q_one, mul_one]; exact le_rfl
    exact hs k (by omega)

theorem rank_one_tensor {k : ℕ} {C : Matrix (Fin k) (Fin k) ℂ}
    (hc : C.PosSemidef) (ha : A.PosSemidef) (hr : C.rank ≤ 1) :
    P (C ⊗ₖ A) = D C ^ Fintype.card I * F A k := by
  apply Complex.ofReal_injective
  rw [P_cast (hc.kronecker ha), Complex.ofReal_mul, Complex.ofReal_pow, D_cast hc, F,
    P_cast (copies_psd ha k), perm_eq_sum, perm_eq_sum, mul_sum]
  apply sum_congr rfl
  intro σ _
  change (∏ x, C x.1 (σ x).1 * A x.2 (σ x).2) = _
  rw [prod_mul_distrib]
  have h : (∏ x : Fin k × I, C x.1 (σ x).1) = (∏ i, C i i)^Fintype.card I := by
    refine (rank_one_prod hr Prod.fst σ).trans ?_
    rw [Fintype.prod_prod_type_right]
    simp only [prod_const, card_univ]
  rw [h]
  rfl

theorem tensor_of_power {k : ℕ} {C : Matrix (Fin k) (Fin k) ℂ}
    (hc : C.PosSemidef) (ha : A.PosSemidef) (hr : C.rank ≤ 1)
    (hp : P A ^ k ≤ Q A k) :
    P C ^ Fintype.card I * P A ^ k ≤ P (C ⊗ₖ A) := by
  have hd : 0 ≤ D C := prod_nonneg fun i _ => (diagonal_real hc i).1
  rw [rank_one_tensor hc ha hr, rank_one_P hc hr, Fintype.card_fin, mul_pow, mul_comm
    ((k.factorial : ℝ)^Fintype.card I), mul_assoc]
  unfold Q at hp
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity)).mp hp)
    (pow_nonneg hd _)

theorem tensor_swap (A : Matrix I I ℂ) (B : Matrix J J ℂ) : P (A ⊗ₖ B) = P (B ⊗ₖ A) := by
  unfold P
  apply congrArg Complex.re
  apply per_transport (Equiv.prodComm J I)
  rintro ⟨i,j⟩ ⟨k,l⟩
  exact mul_comm _ _

end PateAllOrders

end
