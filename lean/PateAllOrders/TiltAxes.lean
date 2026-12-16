module

public import PateAllOrders.TiltFields

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {E : Type} [Fintype E]

def axis (k : E) : E → ℂ := fun j => if j = k then 1 else 0

theorem herm_axis (v : E → ℂ) (k : E) : herm v (axis k) = conj (v k) := by
  simp [herm,dotProduct,axis]

theorem axis_herm (v : E → ℂ) (k : E) : herm (axis k) v = v k := by
  rw [← herm_star,herm_axis,Complex.star_def,starRingEnd_self_apply]

theorem axis_sum (v : E → ℂ) : ∑ k, v k • axis k = v := by
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,axis,mul_ite,mul_one,mul_zero,sum_ite_eq,
    mem_univ,ite_true]

omit [Fintype E] in
theorem real_linear (L : (E → ℂ) →L[ℝ] ℂ) (c : ℂ) (v : E → ℂ) :
    L (c • v) = c.re * L v + c.im * L (Complex.I • v) := by
  have h : c • v = c.re • v + c.im • (Complex.I • v) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_smul,← add_smul]
    exact congrArg (· • v) (Complex.re_add_im c).symm
  rw [h,map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]

theorem db_direction (c : ℂ) (v : E → ℂ) (f : (E → ℂ) → ℂ) (z : E → ℂ) :
    db (c • v) f z = conj c * db v f z := by
  have he : conj c = (c.re : ℂ) - c.im * Complex.I := by apply Complex.ext <;> simp
  rw [db,db,smul_comm Complex.I c,real_linear,real_linear _ c (Complex.I • v),
    smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,he]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem db_axes (v : E → ℂ) (f : (E → ℂ) → ℂ) (z : E → ℂ) :
    db v f z = ∑ k, conj (v k)*db (axis k) f z := by
  simp_rw [← db_direction]
  conv_lhs => rw [← axis_sum v]
  simp only [db,Finset.smul_sum,map_sum,mul_sum,← sum_div,← sum_add_distrib]

namespace Model

variable {I : Type} [Fintype I] (P : Model I E)

theorem X_axis (i : I) (k : E) : P.X i (axis k) = conj (P.n i k) := herm_axis _ _

theorem unit_norm (i : I) : ∑ k, ‖P.n i k‖^2 = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one,← P.unit i]
  simp only [← norm_square]
  rfl

theorem grad_axis (α : I → ℝ) (k : E) (z : E → ℂ) :
    P.grad α (axis k) z = ∑ i, ((α i : ℂ) * P.n i k) * P.A i z := by
  simp only [grad,X_axis,map_mul,map_inv₀,starRingEnd_self_apply,A,div_eq_mul_inv,mul_assoc]

theorem grad_axes (α : I → ℝ) (v z : E → ℂ) :
    ∑ k, conj (v k)*P.grad α (axis k) z = P.grad α v z := by
  simp only [grad_axis,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [map_div₀,X,← herm_star,Complex.star_def,starRingEnd_self_apply]
  simp only [herm,dotProduct,A,X,Pi.star_apply,Complex.star_def,
    div_eq_mul_inv,mul_sum,sum_mul]
  apply sum_congr rfl
  intros
  ring

end Model

end PateAllOrders.Tilt

end
