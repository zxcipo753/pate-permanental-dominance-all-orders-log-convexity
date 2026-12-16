module

public import PateAllOrders.StripVector

@[expose] public section

noncomputable section

namespace PateAllOrders.Resolvent.Frame

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Matrix PateAllOrders.Tilt
open scoped Matrix ComplexOrder ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {A : Matrix I E ℂ} (F : Frame A)
open Real

-- To represent the right edge on the input sphere, divide each spectral
-- coordinate by its eigenvalue and then apply the adjoint of A. For a
-- zero eigenvalue the range condition forces the coordinate to vanish
-- throughout the strip. On a positive mode the squared modulus picks
-- up one factor of the eigenvalue on this edge. This cancels the
-- remaining denominator in the squared norm of the lift.
def lifted (w : ℂ) (j : I) := F.modes w j / (F.L j:ℂ)
def point (w : ℂ) := Aᴴ *ᵥ F.U *ᵥ F.lifted w

variable {z : E → ℂ} (hz : A *ᵥ z = 1)
include hz

theorem point_image (w : ℂ) : A *ᵥ F.point w = F.vector w := by
  rw [point,mulVec_mulVec,F.diagonalize,vector]
  congr 1
  funext j
  by_cases hj : F.L j = 0
  · simp [modes,F.zero_coeff hz hj,hj]
  rw [lifted,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hj)]

theorem right_weight (w : ℂ) (hw : w.re = 1) (j : I) :
    ‖F.lifted w j‖^2 * F.L j = F.weight 1 j := by
  rcases (F.nn j).eq_or_lt with hj | hj
  · simp [weight,F.zero_coeff hz hj.symm,← hj]
  rw [lifted,norm_div,div_pow,F.modes_norm,hw,mul_one,exp_log hj,
    Complex.norm_real,Real.norm_of_nonneg hj.le]
  field_simp

theorem right_radius (w : ℂ) (hw : w.re = 1) : radiusSq (F.point w) = Fintype.card I := by
  rw [point,F.lift_sq]
  simp only [F.right_weight hz w hw,F.parseval,radius_one]

theorem right_product {C : ℝ}
    (hb : ∀ y : E → ℂ, radiusSq y = Fintype.card I →
      ‖∏ i, (A *ᵥ y) i‖^2 ≤ exp C) (w : ℂ) (hw : w.re = 1) :
    ‖F.phi w‖^2 ≤ exp C := by
  rw [phi,← F.point_image hz]
  exact hb _ (F.right_radius hz w hw)

end PateAllOrders.Resolvent.Frame

end
