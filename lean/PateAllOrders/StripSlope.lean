module

public import PateAllOrders.MatrixFrame

@[expose] public section

noncomputable section

namespace PateAllOrders.Resolvent

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Real Set Complex.HadamardThreeLines

theorem product_radius {I : Type} [Fintype I] (x : I → ℂ)
    (hx : radiusSq x = Fintype.card I) : ‖∏ j, x j‖ ≤ 1 := by
  have he : ‖∏ j, x j‖^2 ≤ 1 := by
    rw [norm_prod,← Finset.prod_pow]
    calc
      _ ≤ ∏ j, exp (‖x j‖^2-1) := by
        apply prod_le_prod₀ (fun _ _ => sq_nonneg _)
        intro j _
        linarith [Real.add_one_le_exp (‖x j‖^2-1)]
      _ = 1 := by
        rw [← Real.exp_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
          show ∑ j, ‖x j‖^2 = (Fintype.card I:ℝ) from hx,sub_self,exp_zero]
  nlinarith

theorem strip_slope {f : ℂ → ℂ} {C L : ℝ} (hf : Differentiable ℂ f)
    (hb : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1))
    (hl : ∀ w : ℂ, w.re = 0 → ‖f w‖ ≤ 1)
    (hr : ∀ w : ℂ, w.re = 1 → ‖f w‖^2 ≤ exp C)
    (hz : f 0 = 1) (hd : HasDerivAt f ((L/2:ℝ) : ℂ) 0) : L ≤ C := by
  have hr' (w : ℂ) (hw : w.re = 1) : ‖f w‖ ≤ exp (C/2) := by
    have he : exp C = exp (C/2)^2 := by rw [sq,← exp_add,add_halves]
    nlinarith [hr w hw,exp_pos (C/2)]
  have ht (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (f t).re ≤ exp (C/2*t) := by
    have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' f (z := (t:ℂ))
      (a := 1) (b := exp (C/2)) ht hf.diffContOnCl hb hl hr'
    rw [one_rpow,one_mul,Complex.ofReal_re,← exp_mul] at h
    exact (Complex.re_le_norm _).trans h
  have h1 : HasDerivAt (fun t : ℝ => (f t).re) (L/2) 0 := by
    have h : HasDerivAt f ((L/2:ℝ) : ℂ) ((0:ℝ):ℂ) := by simpa using hd
    exact h.real_of_complex
  have h2 : HasDerivAt (fun t : ℝ => exp (C/2*t)) (C/2) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (C/2)).exp
  have he : L/2 ≤ C/2 := by
    apply le_of_tendsto_of_tendsto h1.tendsto_slope_zero_right h2.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t h0 h3
    have ht' : 0 < t := h0
    simp only [zero_add,Complex.ofReal_zero,hz,Complex.one_re,mul_zero,exp_zero,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (ht t ⟨ht'.le,le_of_lt h3⟩) le_rfl)
      (by positivity)
  linarith

end PateAllOrders.Resolvent

end
