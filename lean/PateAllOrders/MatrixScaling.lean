module

public import PateAllOrders.StripBoundary
public import PateAllOrders.StripSlope
public import PateAllOrders.StripDerivative
public import PateAllOrders.MomentSlope
public import PateAllOrders.LogJacobian

@[expose] public section

noncomputable section

namespace PateAllOrders

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Real Resolvent Matrix
open scoped Matrix

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

namespace Resolvent

-- The range condition removes every zero mode before the boundary lifting.
theorem scaling {A : Matrix I E ℂ} {z : E → ℂ} {C : ℝ} (hz : A *ᵥ z = 1)
    (hb : ∀ y : E → ℂ, radiusSq y = Fintype.card I →
      ‖∏ i, (A *ᵥ y) i‖^2 ≤ exp C) : logForm A ≤ C := by
  let F := decompose A
  exact strip_slope F.phi_diff F.phi_bounded
    (fun w hw => product_radius _ (F.left_radius w hw)) (F.right_product hz hb)
    F.phi_zero (F.phi_deriv hz)

end Resolvent

namespace Tilt.Model

variable (P : Model I E) {z : E → ℂ}

omit [DecidableEq I] in
theorem product_jac (z y : E → ℂ) :
    (∏ i, (P.jac z *ᵥ y) i) = value P.v y / value P.v z := by
  simp only [P.jac_original,prod_div_distrib]
  rfl

variable [Nonempty I] [Nonempty E]

theorem R_pos (hz : z ∈ P.Ω) : 0 < R P.v := by
  have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (P.value_ne hz))
  have hu : 0 < U P.v := pos_of_mul_pos_right
    (hp.trans_le (homogeneous_bound P.v P.gram z)) (pow_nonneg (radius_nn _) _)
  unfold R
  positivity

-- Apply the strip inequality to the scaled rows. Dividing each row by
-- its value at z divides the product by the original value at z.
theorem scaled_log (hz : z ∈ P.Ω) :
    logForm (P.jac z) ≤ log (R P.v) - Y P.v z := by
  apply scaling (P.jac_self hz)
  intro y hy
  have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (P.value_ne hz))
  rw [P.product_jac,norm_div,div_pow,Y,exp_sub,exp_log (P.R_pos hz),exp_log hp]
  apply div_le_div_of_nonneg_right _ hp.le
  simpa only [hy,R] using homogeneous_bound P.v P.gram y

end Tilt.Model

end PateAllOrders

end
