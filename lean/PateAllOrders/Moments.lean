module

public import PateAllOrders.ContinuousLogConvexity

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

variable {I E : Type} [Fintype I] [Fintype E]

def normalized (v : I → E → ℂ) (s : ℝ) : ℝ :=
  (∫ z, gauss z * ‖value v z‖ ^ (2*s)) / Real.Gamma (1+s)^Fintype.card I

theorem normalized_mass (v : I → E → ℂ) (s : ℝ) :
    normalized v s = mass v 0 s / Real.Gamma (1+s)^Fintype.card I := by
  rw [normalized, mass_zero_weight]

theorem normalized_zero (v : I → E → ℂ) : normalized v 0 = 1 := by
  simp [normalized, gauss_total]

theorem normalized_nonneg (v : I → E → ℂ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ normalized v s :=
  div_nonneg (integral_nonneg fun z => mul_nonneg (gauss_nonneg _)
    (Real.rpow_nonneg (norm_nonneg _) _))
    (pow_nonneg (Real.Gamma_pos_of_pos (by positivity)).le _)

variable [DecidableEq I] {A : Matrix I I ℂ}

theorem matching (v : I → E → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    (k : ℕ) : (∫ z, gauss z * ‖value v z‖ ^ (2*(k:ℝ))) = F A k := by
  rw [← mass_zero_weight, mass,radial_nat,radial_product_integral v hv,
    Nat.ascFactorial_zero,Nat.cast_one,one_mul]

theorem normalized_nat (v : I → E → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    (k : ℕ) : normalized v k = Q A k := by
  rw [normalized,matching v hv,add_comm 1,Real.Gamma_nat_eq_factorial,Q]

theorem normalized_one (v : I → E → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) :
    normalized v 1 = P A := by
  simpa only [Nat.cast_one,Q_one] using normalized_nat v hv 1

theorem normalized_pos [Nonempty E] (v : I → E → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag A)
    {s : ℝ} (hs : 0 ≤ s) : 0 < normalized v s := by
  rw [normalized_mass]
  exact div_pos (mass_pos v hv hd 0 hs) (pow_pos (Real.Gamma_pos_of_pos (by positivity)) _)

omit [DecidableEq I] [Fintype I] in
theorem zero_form (v : I → E → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    {i : I} (hi : A i i = 0) : v i = 0 := by
  have hh : herm (v i) (v i) = 0 := (hv i i).symm.trans hi
  rw [herm_self,Complex.ofReal_eq_zero,radiusSq] at hh
  funext j
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hh j (mem_univ _)))

omit [DecidableEq I] in
theorem vanishing (v : I → E → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    {i : I} (hi : A i i = 0) (s : ℝ) :
    normalized v s = if s = 0 then 1 else 0 := by
  by_cases hs : s = 0
  · simp [hs,normalized_zero]
  have h (z : E → ℂ) : value v z = 0 := prod_eq_zero (mem_univ i) (by
    simp [zero_form v hv hi])
  simp [normalized,h,hs,Real.zero_rpow (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hs)]

theorem normalized_limit [Nonempty E] [Nonempty I] (v : I → E → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) :
    Tendsto (fun k : ℕ => normalized v k ^ (k⁻¹ : ℝ)) atTop (𝓝 (R v)) := by
  simp_rw [normalized_nat v hv]
  exact moment_limit v hv

theorem sphere_of_eq_powers [Nonempty E] [Nonempty I] (v : I → E → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    (h : ∀ k : ℕ, 1 ≤ k → Q A k = P A^k) : R v = P A := by
  refine tendsto_nhds_unique (moment_limit v hv) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [h k hk,Real.pow_rpow_inv_natCast (show 0 ≤ P A from permanent_re_nonneg (of_gram v hv)) (by omega)]

omit [DecidableEq I] [Fintype I] in
theorem kronecker_copies (A : Matrix I I ℂ) (k : ℕ) :
    ((fun _ _ => 1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ A) = copies A k := by
  apply Matrix.ext
  intro i j
  exact one_mul (A i.2 j.2)

end PateAllOrders.Fock

end
