module

public import PateAllOrders.Rectangular

@[expose] public section

noncomputable section

namespace PateAllOrders

open Equiv Finset
open scoped Classical Matrix Kronecker ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℂ}

theorem P_pos (ha : A.PosSemidef) (hd : PositiveDiag A) : 0 < P A :=
  (prod_pos (fun i _ => hd i) : 0 < D A).trans_le (marcus ha)

theorem Z_pos (ha : A.PosSemidef) (hd : PositiveDiag A) : 0 < Z A := by
  apply P_pos (ha.hadamard (psd_star ha))
  intro i
  change 0 < (A i i * star (A i i)).re
  rw [mul_comm, norm_square, Complex.ofReal_re]
  exact pow_pos (norm_pos_iff.mpr (nonzero_diag hd i)) 2

theorem H2_scale (ha : A.PosSemidef)
    (hc : ∀ C : Matrix I I ℂ, C.PosSemidef → (∀ i, C i i = 1) → Z C ^ 100 ≤ P C ^ 199) :
    Z A ^ 100 ≤ P A ^ 199 * D A := by
  by_cases hz : ∃ i, A i i = 0
  · obtain ⟨i, hi⟩ := hz
    obtain ⟨_, hm, hp⟩ := zero_diagonal ha hi
    simp [Z_eq, hm, P, hp]
  obtain ⟨C, hs, hd, hpos, he⟩ := scale_correlation ha (not_exists.mp hz)
  have hp : 0 ≤ D A := (prod_pos (s := univ) (fun i _ => hpos i)).le
  have hP : P A = D A * P C := by
    apply Complex.ofReal_injective
    rw [P_cast ha, Complex.ofReal_mul, D_cast ha, P_cast hs, perm_eq_sum, perm_eq_sum, mul_sum]
    exact sum_congr rfl fun g _ => he g
  have hZ : Z A = D A ^ 2 * Z C := by
    rw [Z_eq, Z_eq, mul_sum]
    apply sum_congr rfl
    intro g _
    rw [he, ← D_cast ha, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, mul_pow]
  rw [hP, hZ, mul_pow, mul_pow, ← pow_mul]
  calc
    _ ≤ D A ^ (2 * 100) * P C ^ 199 :=
      mul_le_mul_of_nonneg_left (hc C hs hd) (by positivity)
    _ = _ := by ring

theorem H2_log (ha : A.PosSemidef) (hd : PositiveDiag A)
    (h : Z A ^ 100 ≤ P A ^ 199 * D A) :
    1 / 100 * Real.log (P A / D A) ≤ 2 * Real.log (P A) - Real.log (Z A) := by
  have hp := P_pos ha hd
  have hz := Z_pos ha hd
  have hD : 0 < D A := prod_pos fun i _ => hd i
  have he := Real.log_le_log (pow_pos hz 100) h
  rw [Real.log_mul (by positivity) hD.ne', Real.log_pow, Real.log_pow] at he
  rw [Real.log_div hp.ne' hD.ne']
  norm_num at he
  linarith

omit [DecidableEq I] in
theorem tensor_positive (ha : A.PosSemidef) (da : PositiveDiag A) (db : PositiveDiag B) :
    PositiveDiag (A ⊗ₖ B) := by
  intro x
  change 0 < (A x.1 x.1 * B x.2 x.2).re
  rw [← (diagonal_real ha x.1).2, real_mul_re]
  exact mul_pos (da _) (db _)

omit [Fintype I] [DecidableEq I] in
theorem diagonal_tensor (da : Diag A) (db : Diag B) : Diag (A ⊗ₖ B) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  change A i k * B j l = 0
  by_cases e : i = k
  · have f : j ≠ l := fun he => h (Prod.ext e he)
    rw [db j l f, mul_zero]
  rw [da i k e, zero_mul]

omit [Fintype I] [DecidableEq I] in
theorem diagonal_tensors_iff [Nonempty I] (da : PositiveDiag A) (db : PositiveDiag B) :
    Diag (A ⊗ₖ B) ↔ Diag A ∧ Diag B := by
  obtain ⟨x⟩ := ‹Nonempty I›
  refine ⟨fun h => ⟨fun i j e => ?_, fun i j e => ?_⟩, fun h => diagonal_tensor h.1 h.2⟩
  · have z : A i j * B x x = 0 := h (i,x) (j,x) (fun he => e (congrArg Prod.fst he))
    exact (mul_eq_zero.mp z).resolve_right (nonzero_diag db x)
  · have z : A x x * B i j = 0 := h (x,i) (x,j) (fun he => e (congrArg Prod.snd he))
    exact (mul_eq_zero.mp z).resolve_left (nonzero_diag da x)

theorem diagonal_equality (ha : A.PosSemidef) (hb : B.PosSemidef)
    (da : Diag A) (db : Diag B) :
    P (A.hadamard B) ^ Fintype.card I = P (A ⊗ₖ B) := by
  have hh : Diag (A.hadamard B) := fun i j h => by rw [Matrix.hadamard_apply, da i j h, zero_mul]
  rw [P_diag (ha.hadamard hb) hh, P_diag (ha.kronecker hb) (diagonal_tensor da db)]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, D_cast (ha.hadamard hb), D_cast (ha.kronecker hb)]
  simp only [Matrix.kronecker_apply, Matrix.hadamard_apply, prod_mul_distrib,
    Fintype.prod_prod_type, prod_const, card_univ, prod_pow, mul_pow]

theorem hk_of_square [Nonempty I] (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : Z (A ⊗ₖ B) ^ 100 ≤ P (A ⊗ₖ B) ^ 199 * D (A ⊗ₖ B)) :
    P (A.hadamard B) ^ (200 * Fintype.card I) ≤ P (A ⊗ₖ B) ^ 199 * D (A ⊗ₖ B) ∧
    P (A ⊗ₖ B) ^ 199 * D (A ⊗ₖ B) ≤ P (A ⊗ₖ B) ^ 200 ∧
    P (A.hadamard B) ^ Fintype.card I ≤ P (A ⊗ₖ B) ∧
    (P (A.hadamard B) ^ Fintype.card I = P (A ⊗ₖ B) ↔
      (∃ i, A i i = 0) ∨ (∃ i, B i i = 0) ∨ Diag A ∧ Diag B) := by
  have hk := ha.kronecker hb
  have hh : 0 ≤ P (A.hadamard B) := permanent_re_nonneg (ha.hadamard hb)
  have ht : 0 ≤ P (A ⊗ₖ B) := permanent_re_nonneg hk
  have h1 := (pow_le_pow_left₀ (pow_nonneg hh _) (H1 ha hb) 100).trans h
  rw [← pow_mul, show 2 * Fintype.card I * 100 = 200 * Fintype.card I by ring] at h1
  have h2 : P (A ⊗ₖ B) ^ 199 * D (A ⊗ₖ B) ≤ P (A ⊗ₖ B) ^ 200 := by
    rw [pow_succ _ 199]
    exact mul_le_mul_of_nonneg_left (marcus hk) (pow_nonneg ht 199)
  refine ⟨h1, h2, ?_⟩
  rw [Nat.mul_comm 200, pow_mul] at h1
  have h3 := le_of_pow_le_pow_left₀ (by decide : 200 ≠ 0) ht (h1.trans h2)
  refine ⟨h3, ⟨fun he => ?_, fun he => ?_⟩⟩
  · rcases positive_or_zero ha with da | za
    · rcases positive_or_zero hb with db | zb
      · refine Or.inr (Or.inr ((diagonal_tensors_iff da db).mp ?_))
        by_contra hn
        have hlt := mul_lt_mul_of_pos_left (marcus_strict hk (tensor_positive ha da db) hn)
          (pow_pos (P_pos hk (tensor_positive ha da db)) 199)
        rw [he, pow_succ _ 199] at h1
        exact (not_lt_of_ge h1) hlt
      exact Or.inr (Or.inl zb)
    exact Or.inl za
  · apply h3.antisymm
    rcases he with ⟨i,hi⟩ | ⟨j,hj⟩ | ⟨da,db⟩
    · have hz : (A ⊗ₖ B) (i,i) (i,i) = 0 := by rw [Matrix.kronecker_apply]; simp [hi]
      rw [P, (zero_diagonal hk hz).2.2, Complex.zero_re]
      exact pow_nonneg hh _
    · have hz : (A ⊗ₖ B) (j,j) (j,j) = 0 := by rw [Matrix.kronecker_apply]; simp [hj]
      rw [P, (zero_diagonal hk hz).2.2, Complex.zero_re]
      exact pow_nonneg hh _
    exact (diagonal_equality ha hb da db).ge

end PateAllOrders

end
