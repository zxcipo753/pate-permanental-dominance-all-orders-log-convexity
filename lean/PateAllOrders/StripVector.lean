module

public import PateAllOrders.SpectralSupport

@[expose] public section

noncomputable section

namespace PateAllOrders.Resolvent.Frame

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Matrix PateAllOrders.Tilt
open scoped Matrix ComplexOrder ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {A : Matrix I E ℂ} (F : Frame A)
open Real Complex.HadamardThreeLines

def modes (w : ℂ) (j : I) :=
  Complex.exp (((log (F.L j)/2:ℝ) : ℂ)*w) * F.coords 1 j

def vector (w : ℂ) := F.U *ᵥ F.modes w
def phi (w : ℂ) := ∏ i, F.vector w i

theorem modes_zero : F.modes 0 = F.coords 1 := by
  funext j
  simp [modes]

theorem vector_zero : F.vector 0 = 1 := by rw [vector,modes_zero,F.undo]

theorem phi_zero : F.phi 0 = 1 := by simp [phi,F.vector_zero]

theorem phi_diff : Differentiable ℂ F.phi := by
  unfold phi vector Matrix.mulVec dotProduct modes
  fun_prop

theorem modes_norm (w : ℂ) (j : I) :
    ‖F.modes w j‖^2 = exp (log (F.L j)*w.re) * F.weight 1 j := by
  rw [modes,norm_mul,mul_pow,Complex.norm_exp,real_mul_re,sq (exp _),← exp_add,weight]
  ring_nf

theorem vector_bound (w : ℂ) (hw : w ∈ verticalClosedStrip 0 1) :
    radiusSq (F.vector w) ≤ ∑ j, exp |log (F.L j)| * F.weight 1 j := by
  have hl : 0 ≤ w.re := hw.1
  have hr : w.re ≤ 1 := hw.2
  rw [vector,F.isometry,radiusSq]
  refine sum_le_sum fun j _ => ?_
  rw [F.modes_norm]
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ F.weight 1 j from sq_nonneg _)
  apply exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_right (le_abs_self _) hl).trans ?_
  exact mul_le_of_le_one_right (abs_nonneg _) hr

theorem phi_bounded : BddAbove ((norm ∘ F.phi) '' verticalClosedStrip 0 1) := by
  let C := ∑ j, exp |log (F.L j)| * F.weight 1 j
  refine ⟨∏ _i : I, Real.sqrt C,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  rw [Function.comp_apply,phi,norm_prod]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro i _
  exact Real.le_sqrt_of_sq_le ((single_le_sum (f := fun j => ‖F.vector w j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans (F.vector_bound w hw))

theorem left_radius (w : ℂ) (hw : w.re = 0) : radiusSq (F.vector w) = Fintype.card I := by
  rw [vector,F.isometry,radiusSq]
  simp only [F.modes_norm,hw,mul_zero,exp_zero,one_mul,F.parseval,radius_one]

end PateAllOrders.Resolvent.Frame

end
