module

public import PateAllOrders.MatrixSpectrum

@[expose] public section

noncomputable section

namespace PateAllOrders.Resolvent.Frame

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Matrix PateAllOrders.Tilt
open scoped Matrix ComplexOrder ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {A : Matrix I E ℂ} (F : Frame A)

theorem lift_sq (c : I → ℂ) :
    radiusSq (Aᴴ *ᵥ F.U *ᵥ c) = ∑ j, ‖c j‖^2 * F.L j := by
  apply Complex.ofReal_injective
  rw [← herm_self,adjoint,mulVec_mulVec (F.U *ᵥ c),F.first_moment]
  simp only [weight,F.extract]

theorem basis_sq (j : I) : radiusSq (Aᴴ *ᵥ F.U *ᵥ axis j) = F.L j := by
  rw [F.lift_sq,sum_eq_single j]
  · simp [axis]
  · intro l _ h
    simp [axis,h]
  · simp

omit [DecidableEq I] in
theorem cs (x y : E → ℂ) : ‖herm x y‖^2 ≤ radiusSq x * radiusSq y := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le univ (fun l => star (x l) * y l)) 2
  simp only [norm_mul,norm_star] at h
  exact h.trans (sum_mul_sq_le_sq_mul_sq univ (fun l => ‖x l‖) (fun l => ‖y l‖))

variable {z : E → ℂ}

theorem coeff_bound (hz : A *ᵥ z = 1) (j : I) :
    F.weight 1 j ≤ F.L j * radiusSq z := by
  have he := cs (Aᴴ *ᵥ F.U *ᵥ axis j) z
  rw [F.basis_sq,adjoint,hz,forward,axis_herm] at he
  exact he

theorem zero_coeff (hz : A *ᵥ z = 1) {j : I} (hj : F.L j = 0) :
    F.coords 1 j = 0 := by
  have h := F.coeff_bound hz j
  rw [weight,hj,zero_mul] at h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (F.coords 1 j)])

theorem trace_eq :
    (∑ j, F.L j) = ∑ i, ((A * Aᴴ) i i).re := by
  have he : (A * Aᴴ).trace = ∑ j, (F.L j:ℂ) := by
    rw [F.spectral,trace_mul_cycle,F.left,Matrix.one_mul,trace_diagonal]
  simpa only [Matrix.trace,diag_apply,Complex.re_sum,Complex.ofReal_re] using
    (congrArg Complex.re he).symm

theorem log_weight (hz : A *ᵥ z = 1) (j : I) :
    F.weight 1 j * |Real.log (F.L j)| ≤
      F.weight 1 j * F.L j + radiusSq z := by
  have hw : 0 ≤ F.weight 1 j := sq_nonneg _
  rcases (F.nn j).eq_or_lt with h | h
  · rw [← h,Real.log_zero,abs_zero,mul_zero]
    simp only [zero_add,radiusSq]
    positivity
  have h1 := Real.log_le_sub_one_of_pos h
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at h2
  have hh : F.weight 1 j * (F.L j)⁻¹ ≤ radiusSq z := by
    rw [← div_eq_mul_inv,div_le_iff₀ h,mul_comm]
    exact F.coeff_bound hz j
  refine (mul_le_mul_of_nonneg_left
    (show |Real.log (F.L j)| ≤ F.L j + (F.L j)⁻¹ from abs_le.mpr
      ⟨by linarith,by linarith [inv_pos.mpr h]⟩) hw).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl hh

theorem log_domination (hz : A *ᵥ z = 1) :
    (∑ j, F.weight 1 j * |Real.log (F.L j)|) ≤
      Fintype.card I * ((∑ i, ((A * Aᴴ) i i).re) + radiusSq z) := by
  have h (j) : F.L j ≤ ∑ i, F.L i := single_le_sum (fun i _ => F.nn i) (mem_univ j)
  refine (sum_le_sum (s := univ) fun j _ => (F.log_weight hz j).trans
    (add_le_add (mul_le_mul_of_nonneg_left (h j)
      (show 0 ≤ F.weight 1 j from sq_nonneg _)) le_rfl)).trans_eq ?_
  rw [sum_add_distrib,← sum_mul,F.parseval,radius_one,sum_const,card_univ,
    nsmul_eq_mul,F.trace_eq,mul_add]

end PateAllOrders.Resolvent.Frame

end
