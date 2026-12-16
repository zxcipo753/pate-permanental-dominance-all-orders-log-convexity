module

public import PateAllOrders.Radial

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Equiv
open scoped Classical ComplexOrder

variable {I D : Type} [Fintype I] [Fintype D] [DecidableEq I]
variable {A : Matrix I I ℂ}

theorem sym_norm (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) :
    ∑ s, ‖sym v s‖^2 = (Fintype.card (Perm I) : ℝ) * P A := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, P_cast (of_gram v hv),
    perm_eq_sum]
  simp only [mono, hv, ← norm_square]
  exact (sym_pair v v).symm

theorem evaluation (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    (z : D → ℂ) (hz : radiusSq z = 1) :
    ((Fintype.card I).factorial : ℝ) * ‖value v z‖^2 ≤ P A := by
  let n := Fintype.card (Perm I)
  have hn : 0 < (n : ℝ) := by unfold n; positivity
  let w (s : I → D) := ∏ i, z (s i)
  have ew : ∑ s, ‖w s‖^2 = 1 := by
    have h := Fintype.prod_sum (fun (_ : I) j => ‖z j‖^2)
    change ∑ j, ‖z j‖^2 = 1 at hz
    simpa only [w, norm_prod, prod_pow, hz, prod_const_one] using h.symm
  have cross : (n : ℂ) * value v z = ∑ s, star (sym v s) * w s := by
    have hs (s : I → D) : sym (fun _ : I => z) s = (n : ℂ) * w s := by
      have he (g : Perm I) : word (fun _ => z) (s ∘ g) = w s := Equiv.prod_comp g (z ∘ s)
      simp only [sym, he, sum_const, card_univ, nsmul_eq_mul, n]
    have hp := sym_pair v (fun _ => z)
    have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    change (n : ℂ) * (∑ _σ : Perm I, value v z) = _ at hp
    rw [sum_const, card_univ, nsmul_eq_mul] at hp
    have em (s : I → D) : star (sym v s) * sym (fun _ : I => z) s =
        (n : ℂ) * (star (sym v s) * w s) := by rw [hs, mul_left_comm]
    simp_rw [em] at hp
    rw [← mul_sum] at hp
    exact mul_left_cancel₀ hc hp
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le univ (fun s : I → D => star (sym v s) * w s)) 2
  rw [← cross, norm_mul, Complex.norm_natCast, mul_pow] at h
  simp only [norm_mul, norm_star] at h
  have e := h.trans (sum_mul_sq_le_sq_mul_sq univ (fun s => ‖sym v s‖) (fun s => ‖w s‖))
  rw [sym_norm v hv, ew, mul_one, pow_two, mul_assoc] at e
  have hh : (n : ℝ) * ‖value v z‖^2 ≤ P A := le_of_mul_le_mul_left e hn
  simpa only [n, Fintype.card_perm] using hh

def values (v : I → D → ℂ) : Set ℝ :=
  {r | ∃ z, radiusSq z = 1 ∧ ‖value v z‖^2 = r}

def U (v : I → D → ℂ) : ℝ := sSup (values v)

def R (v : I → D → ℂ) : ℝ := (Fintype.card I : ℝ) ^ Fintype.card I * U v

omit [DecidableEq I] in
theorem exists_unit [Nonempty D] (v : I → D → ℂ) : (values v).Nonempty := by
  obtain ⟨j⟩ := ‹Nonempty D›
  let z (i : D) : ℂ := if i = j then 1 else 0
  refine ⟨_, z, ?_, rfl⟩
  have h (i : D) : ‖z i‖^2 = if i = j then (1 : ℝ) else 0 := by
    by_cases e : i = j <;> simp [z, e]
  simp [radiusSq, h]

omit [DecidableEq I] in
theorem U_nonneg (v : I → D → ℂ) : 0 ≤ U v := by
  apply Real.sSup_nonneg
  rintro _ ⟨z, _, rfl⟩
  exact sq_nonneg _

theorem values_bdd (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) : BddAbove (values v) := by
  refine ⟨P A / (Fintype.card I).factorial, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [le_div_iff₀' (by positivity)]
  exact evaluation v hv z hz

theorem factorial_lower [Nonempty D] (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) :
    ((Fintype.card I).factorial : ℝ) * U v ≤ P A := by
  rw [← le_div_iff₀' (by positivity)]
  apply csSup_le (exists_unit v)
  rintro _ ⟨z,hz,rfl⟩
  rw [le_div_iff₀' (by positivity)]
  exact evaluation v hv z hz

omit [DecidableEq I] in
theorem homogeneous (v : I → D → ℂ) (z : D → ℂ) (c : ℝ) :
    ‖value v (fun j => (c : ℂ) * z j)‖^2 = (c^2)^Fintype.card I * ‖value v z‖^2 := by
  have e (i : I) : (∑ j, star (v i j) * ((c : ℂ) * z j)) =
      (c : ℂ) * ∑ j, star (v i j) * z j := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [value, e, prod_mul_distrib, prod_const, card_univ, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, mul_pow]
  rw [← pow_mul, Nat.mul_comm, pow_mul, sq_abs]

theorem homogeneous_bound [Nonempty I] [Nonempty D] (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (z : D → ℂ) :
    ‖value v z‖^2 ≤ radiusSq z ^ Fintype.card I * U v := by
  have hr : 0 ≤ radiusSq z := by unfold radiusSq; positivity
  rcases hr.eq_or_lt with h | h
  · have zz (j : D) : z j = 0 := by
      have hi := single_le_sum (f := fun i => ‖z i‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)
      change ‖z j‖^2 ≤ radiusSq z at hi
      exact norm_eq_zero.mp (by nlinarith)
    simp [value, zz, ← h, Fintype.card_ne_zero]
  let c := (Real.sqrt (radiusSq z))⁻¹
  let w (j : D) := (c : ℂ) * z j
  have hc : c^2 = (radiusSq z)⁻¹ := by unfold c; rw [inv_pow, Real.sq_sqrt hr]
  have hw : radiusSq w = 1 := by
    simp only [radiusSq, w, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, ← mul_sum]
    rw [hc]
    exact inv_mul_cancel₀ h.ne'
  have hh : ‖value v w‖^2 ≤ U v := le_csSup (values_bdd v hv) ⟨w,hw,rfl⟩
  unfold w at hh
  rw [homogeneous, hc, inv_pow, inv_mul_le_iff₀ (pow_pos h _)] at hh
  exact hh

theorem radial_upper [Nonempty I] [Nonempty D] (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (k : ℕ) :
    F A k ≤ ((Fintype.card D).ascFactorial (k * Fintype.card I) : ℝ) * U v ^ k := by
  let w : Fin k × I → D → ℂ := fun p => v p.2
  have hv' (x y : Fin k × I) : copies A k x y = ∑ j, star (w x j) * w y j := hv _ _
  have hw (z : D → ℂ) : value w z = value v z ^ k := by
    simp only [value, w, Fintype.prod_prod_type, prod_const, card_univ, Fintype.card_fin]
  have hm := radius_moment (D := D) (k * Fintype.card I)
  rw [F, ← gaussian_identity w hv', ← hm.2, ← integral_mul_const]
  refine integral_mono_of_nonneg ?_ (hm.1.mul_const _) ?_
  · exact Filter.Eventually.of_forall fun z => mul_nonneg (gauss_nonneg z) (sq_nonneg _)
  · apply Filter.Eventually.of_forall
    intro z
    dsimp only
    rw [hw, norm_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (gauss_nonneg z)
    have hh : (‖value v z‖^2)^k ≤ (radiusSq z ^ Fintype.card I * U v)^k :=
      pow_le_pow_left₀ (sq_nonneg _) (homogeneous_bound v hv z) k
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm (Fintype.card I) k] using hh

end PateAllOrders.Fock

end
