module

public import PateAllOrders.VarianceTest

@[expose] public section

noncomputable section

namespace PateAllOrders.Forms

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open scoped InnerProductSpace

variable {V H X : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

-- The test map Q is defined only on the dense family. Cauchy–Schwarz
-- bounds its pairing with the approximation error by a continuous
-- expression in the approximant. The expression vanishes at the limit,
-- so evaluating the closed inequality there requires no extension of Q.
theorem weak_cost {F : V → ℝ} (hF : Continuous F) {v : X → V} (hv : DenseRange v)
    (w : V) (Q : X → V) {K a : ℝ} (hQ : ∀ x, ‖Q x‖ ≤ K * ‖v x‖)
    (ht : ∀ x, F (v x)+(⟪Q x,w-v x⟫_ℂ).re ≤ a) : F w ≤ a := by
  have h (y : V) : F y - K*‖y‖*‖w-y‖ ≤ a := by
    apply hv.induction_on (p := fun u => F u - K*‖u‖*‖w-u‖ ≤ a) y
    · exact isClosed_le (by fun_prop) continuous_const
    intro x
    have hb := (Complex.abs_re_le_norm (⟪Q x,w-v x⟫_ℂ)).trans
      ((norm_inner_le_norm (Q x) (w-v x)).trans
        (mul_le_mul_of_nonneg_right (hQ x) (norm_nonneg _)))
    linarith only [(abs_le.mp hb).1,ht x]
  simpa using h w

theorem residual_test (j : V →L[ℂ] H) (B G : H) (s : ℝ)
    {v : X → V} (hv : DenseRange v) (w : V) (Q : X → V) {K a : ℝ}
    (hw : ∀ y, ⟪y,w⟫_ℂ = ⟪j y,G⟫_ℂ)
    (hQ : ∀ x, ‖Q x‖ ≤ K * ‖v x‖)
    (ht : ∀ x, (⟪B,j (v x)⟫_ℂ).re - s * ‖v x‖^2 +
      ((⟪j (Q x),G⟫_ℂ).re - (⟪Q x,v x⟫_ℂ).re) ≤ a) :
    (⟪B,j w⟫_ℂ).re - s * ‖w‖^2 ≤ a := by
  have hc : Continuous (fun y => (⟪B,j y⟫_ℂ).re - s * ‖y‖^2) :=
    (Complex.continuous_re.comp ((continuous_const (y := B)).inner (𝕜 := ℂ)
      j.continuous)).sub (by fun_prop)
  refine weak_cost hc hv w Q hQ ?_
  intro x
  rw [inner_sub_right,hw,Complex.sub_re]
  exact ht x

end PateAllOrders.Forms

end
