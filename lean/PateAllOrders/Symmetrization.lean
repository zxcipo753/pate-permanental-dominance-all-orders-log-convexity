module

public import PateAllOrders.HadamardKronecker

@[expose] public section

noncomputable section

namespace PateAllOrders

open Finset Equiv
open scoped Classical Matrix ComplexOrder Kronecker

variable {G I J : Type}

section Center

variable [Fintype G] [Group G] (a : G → ℂ)

def orbitKernel : Matrix G G ℂ := fun i j => a (j⁻¹ * i)

theorem orbit_column (j : G) : ∑ i, a (j⁻¹ * i) = ∑ i, a i :=
  Equiv.sum_comp (Equiv.mulLeft j⁻¹) a

theorem orbit_row (i : G) : ∑ j, a (j⁻¹ * i) = ∑ j, a j :=
  Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulRight i)) a

/-- Remove the component in the constant direction by applying the centering
projection on both sides of the Gram matrix. -/
theorem centered_psd (ha : (orbitKernel a).PosSemidef) :
    Matrix.PosSemidef (fun i j => a (j⁻¹ * i) - (∑ g, a g) / Fintype.card G : Matrix G G ℂ) := by
  let N := (Fintype.card G : ℂ)
  have hn : N ≠ 0 := by unfold N; positivity
  let J : Matrix G G ℂ := fun _ _ => N⁻¹
  let R : Matrix G G ℂ := fun i j => a (j⁻¹ * i) - (∑ g, a g) / N
  have hJ : Jᴴ = J := by
    apply Matrix.ext
    intro i j
    change star N⁻¹ = N⁻¹
    simp [N]
  have hR : orbitKernel a * (1 - J) = R := by
    rw [mul_sub, mul_one]
    apply Matrix.ext
    intro i j
    change a (j⁻¹ * i) - (∑ k, a (k⁻¹ * i) * N⁻¹) = _
    rw [← sum_mul, orbit_row, ← div_eq_mul_inv]
  have hZ : J * R = 0 := by
    apply Matrix.ext
    intro i j
    change (∑ k, N⁻¹ * (a (j⁻¹ * k) - (∑ g, a g) / N)) = 0
    rw [← mul_sum, sum_sub_distrib, orbit_column, sum_const, card_univ, nsmul_eq_mul]
    change N⁻¹ * ((∑ g, a g) - N * ((∑ g, a g) / N)) = 0
    rw [mul_div_cancel₀ _ hn, sub_self, mul_zero]
  have hs := ha.conjTranspose_mul_mul_same (1 - J)
  rw [mul_assoc, hR, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hJ, sub_mul,
    one_mul, hZ, sub_zero] at hs
  exact hs

theorem orbit_sum_nonneg (ha : (orbitKernel a).PosSemidef) :
    0 ≤ (∑ g, a g).re := by
  have h := ha.dotProduct_mulVec_nonneg (fun _ => 1)
  have e : (orbitKernel a *ᵥ (fun _ => 1)) = fun _ => ∑ g, a g := by
    funext i
    simp only [Matrix.mulVec, dotProduct, orbitKernel, mul_one, orbit_row]
  rw [e] at h
  simp only [dotProduct, Pi.star_apply, star_one, one_mul, sum_const, card_univ,
    nsmul_eq_mul] at h
  have hr := (Complex.nonneg_iff.mp h).1
  rw [← Complex.ofReal_natCast, real_mul_re] at hr
  exact nonneg_of_mul_nonneg_right hr (by positivity)

end Center

variable [Fintype I] [DecidableEq I]

theorem orbit_mono_psd {A : Matrix I I ℂ} (ha : A.PosSemidef) :
    (orbitKernel (mono A)).PosSemidef := by
  obtain ⟨v, hv⟩ := gram_vectors ha
  apply of_gram (fun (g : Perm I) (w : I → I) => ∏ i, v (g.symm i) (w i))
  intro g h
  change (∏ i, A i (h.symm (g i))) = _
  rw [← Equiv.prod_comp g.symm (fun i => A i (h.symm (g i)))]
  simp only [Equiv.apply_symm_apply, hv]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun _ _ => by rw [prod_mul_distrib, star_prod]

/-- Separate symmetrization is dominated by simultaneous symmetrization. -/
theorem separate_bound {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    P A * P B ≤ (Nat.factorial (Fintype.card I) : ℝ) * P (A.hadamard B) := by
  let N := Fintype.card (Perm I)
  let f (g : Perm I) := (mono A g - (∑ h, mono A h) / N) * mono B g
  have hp : (orbitKernel f).PosSemidef :=
    (centered_psd _ (orbit_mono_psd ha)).hadamard (orbit_mono_psd hb)
  have h := orbit_sum_nonneg f hp
  have eq : ∑ g, f g = ((P (A.hadamard B) - P A / N * P B : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
      P_cast ha, P_cast hb, P_cast (ha.hadamard hb), perm_eq_sum, perm_eq_sum, perm_eq_sum]
    simp only [f, sub_mul, sum_sub_distrib, ← mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by simp only [mono, Matrix.hadamard_apply, prod_mul_distrib]
  rw [eq, Complex.ofReal_re, sub_nonneg, div_mul_eq_mul_div] at h
  have hn : 0 < (N : ℝ) := by unfold N; positivity
  have h' := (div_le_iff₀ hn).mp h
  rw [mul_comm (P (A.hadamard B)), show N = (Fintype.card I).factorial from Fintype.card_perm] at h'
  exact h'

def copies (A : Matrix I I ℂ) (k : ℕ) : Matrix (Fin k × I) (Fin k × I) ℂ :=
  A.submatrix Prod.snd Prod.snd

def F (A : Matrix I I ℂ) (k : ℕ) : ℝ := P (copies A k)

def Q (A : Matrix I I ℂ) (k : ℕ) : ℝ :=
  F A k / (Nat.factorial k : ℝ) ^ Fintype.card I

omit [Fintype I] [DecidableEq I] in
theorem copies_psd {A : Matrix I I ℂ} (ha : A.PosSemidef) (k : ℕ) :
    (copies A k).PosSemidef := ha.submatrix _

theorem F_zero (A : Matrix I I ℂ) : F A 0 = 1 := by
  rw [F, P, Matrix.permanent_isEmpty, Complex.one_re]

theorem F_one (A : Matrix I I ℂ) : F A 1 = P A :=
  congrArg Complex.re (per_transport (A := A) (B := copies A 1) (Equiv.uniqueProd I (Fin 1)).symm (fun _ _ => rfl))

theorem Q_zero (A : Matrix I I ℂ) : Q A 0 = 1 := by simp [Q, F_zero]

theorem Q_one (A : Matrix I I ℂ) : Q A 1 = P A := by simp [Q, F_one]

theorem Q_nonneg {A : Matrix I I ℂ} (ha : A.PosSemidef) (k : ℕ) : 0 ≤ Q A k :=
  div_nonneg (permanent_re_nonneg (copies_psd ha k)) (by positivity)

theorem Q_pos {A : Matrix I I ℂ} (ha : A.PosSemidef) (hd : PositiveDiag A) (k : ℕ) :
    0 < Q A k :=
  div_pos (P_pos (copies_psd ha k) (fun x => hd x.2)) (by positivity)

theorem T9 {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {B : Matrix (Fin m) (Fin m) ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) :
    F A m * F B n ≤ (Nat.factorial (n * m) : ℝ) * P (A ⊗ₖ B) := by
  let L : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ := A.submatrix Prod.fst Prod.fst
  have h : P L = F A m :=
    congrArg Complex.re (per_transport (A := copies A m) (B := L) (Equiv.prodComm (Fin m) (Fin n)) (fun _ _ => rfl))
  have e : L.hadamard (copies B n) = A ⊗ₖ B := rfl
  have r := separate_bound (show L.PosSemidef from ha.submatrix _) (copies_psd hb n)
  rw [h, e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at r
  exact r

theorem tensor_moment_test {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {B : Matrix (Fin m) (Fin m) ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : (Nat.factorial (n * m) : ℝ) * (P A ^ m * P B ^ n) ≤ F A m * F B n) :
    P A ^ m * P B ^ n ≤ P (A ⊗ₖ B) :=
  le_of_mul_le_mul_left (h.trans (T9 ha hb)) (by positivity)

end PateAllOrders

end
