module

public import PateAllOrders.StripVector
public import PateAllOrders.SpectralLog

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

def tangentVec (j : I) := ((log (F.L j)/2:ℝ) : ℂ)*F.coords 1 j

theorem modes_deriv (j : I) :
    HasDerivAt (fun w => F.modes w j) (F.tangentVec j) 0 := by
  let c : ℂ := (log (F.L j)/2:ℝ)
  have hd := ((hasDerivAt_id' (0:ℂ)).const_mul c).cexp.mul_const (F.coords 1 j)
  simpa only [mul_zero,Complex.exp_zero,one_mul,mul_one] using! hd

theorem vector_deriv (i : I) :
    HasDerivAt (fun w => F.vector w i) ((F.U *ᵥ F.tangentVec) i) 0 := by
  unfold vector Matrix.mulVec dotProduct
  exact HasDerivAt.fun_sum (u := univ) (A := fun j w => F.U i j * F.modes w j)
    (A' := fun j => F.U i j * F.tangentVec j)
    (fun j _ => (F.modes_deriv j).const_mul _)

theorem tangent_sum {z : E → ℂ} (hz : A *ᵥ z = 1) :
    ∑ i, (F.U *ᵥ F.tangentVec) i = ((logForm A / 2 : ℝ) : ℂ) := by
  have he := F.quadratic 1 (fun j => log (F.L j)/2)
  rw [F.log_eq hz,sum_div]
  simp only [← mul_div_assoc] at he
  refine Eq.trans ?_ he
  change (∑ i, (F.U *ᵥ F.tangentVec) i) = herm 1 (F.U *ᵥ F.tangentVec)
  simp [herm,dotProduct]

-- Every coordinate equals one at the origin. The derivative of the
-- product there is therefore the sum of the coordinate derivatives,
-- which the spectral logarithm identity evaluates.
theorem phi_deriv {z : E → ℂ} (hz : A *ᵥ z = 1) :
    HasDerivAt F.phi ((logForm A / 2 : ℝ) : ℂ) 0 := by
  have hd := HasDerivAt.fun_finsetProd (u := univ)
    (f := fun i w => F.vector w i) (f' := fun i => (F.U *ᵥ F.tangentVec) i)
    (fun i _ => F.vector_deriv i)
  simp only [F.vector_zero,Pi.one_apply,prod_const_one,one_smul,F.tangent_sum hz] at hd
  exact hd

end PateAllOrders.Resolvent.Frame

end
