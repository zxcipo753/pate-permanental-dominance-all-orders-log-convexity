module

public import PateAllOrders.MatrixFrame

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Matrix Resolvent
open scoped Matrix ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) {z : E → ℂ}

def jac (x : E → ℂ) : Matrix I E ℂ := fun i j => conj (P.n i j) / P.X i x

theorem jac_apply (x : E → ℂ) (i : I) (j : E) :
    P.jac x i j = conj (P.n i j) / P.X i x := rfl

theorem jac_vec (x y : E → ℂ) (i : I) : (P.jac x *ᵥ y) i = P.X i y / P.X i x := by
  simp only [mulVec,dotProduct,jac_apply,X,herm,Pi.star_apply,Complex.star_def,
    div_mul_eq_mul_div,← sum_div]

theorem jac_original (x y : E → ℂ) (i : I) :
    (P.jac x *ᵥ y) i = herm (P.v i) y / herm (P.v i) x := by
  rw [jac_vec,X_eq,X_eq,div_div_div_cancel_right₀ (P.len_ne i)]

theorem jac_self (hz : z ∈ P.Ω) : P.jac z *ᵥ z = 1 := by
  funext i
  rw [P.jac_vec,div_self (P.X_ne hz i),Pi.one_apply]

theorem jac_diag (x : E → ℂ) (i : I) :
    ((P.jac x * (P.jac x)ᴴ) i i).re = (P.u i x)⁻¹ := by
  have hh : (P.jac x * (P.jac x)ᴴ) i i = (∑ j, ‖P.jac x i j‖^2 : ℝ) := by
    rw [Matrix.mul_apply,Complex.ofReal_sum]
    apply sum_congr rfl
    intro j _
    rw [conjTranspose_apply,mul_comm,norm_square]
  rw [hh,Complex.ofReal_re]
  simp only [jac_apply,norm_div,Complex.norm_conj,div_pow,← sum_div,unit_norm,u,one_div]

theorem jac_hol (hz : z ∈ P.Ω) (i : I) (j : E) :
    DifferentiableAt ℂ (fun y => P.jac y i j) z := by
  simp only [jac_apply,div_eq_mul_inv]
  exact (differentiableAt_const _).mul ((hol _).inv (P.X_ne hz i))

theorem jac_smooth (hz : z ∈ P.Ω) (i : I) (j : E) :
    ContDiffAt ℝ 1 (fun y => P.jac y i j) z := by
  simp only [jac_apply,div_eq_mul_inv]
  exact contDiffAt_const.mul ((smooth_line _).inv (P.X_ne hz i))

theorem jac_meas (i : I) (j : E) : Measurable (fun y => P.jac y i j) := by
  simp only [jac_apply,X,herm,dotProduct]
  fun_prop

theorem jac_grad {s : ℝ} (he : ∀ i, P.p i = s) (x : E → ℂ) (l : E) :
    P.grad P.p (axis l) x = (s:ℂ) * ∑ i, conj (P.jac x i l) := by
  simp only [grad,he,X_axis,jac_apply,Finset.mul_sum]

theorem jac_L2 [Nonempty I] (i : I) (j : E) :
    MemLp (fun y => P.jac y i j) 2 P.μ := by
  simp only [jac_apply,div_eq_mul_inv]
  exact (P.L2_inv i).const_mul _

end PateAllOrders.Tilt.Model

end
