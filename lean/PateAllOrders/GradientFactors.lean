module

public import PateAllOrders.FormClosure

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)
open scoped InnerProductSpace
variable [Nonempty I]

def field (α : I → ℝ) (h : E → ℂ) : P.Space := asL2 (P.L2_grad α h)
def invField (i : I) : P.Space := asL2 (P.L2_A i)
def S := Forms.resolvent P.j
def contribution (i : I) := (⟪P.field P.p (P.n i), P.S (P.invField i)⟫_ℂ).re

theorem field_coord (α : I → ℝ) (k : E) :
    P.field α (axis k) = ∑ i, ((α i : ℂ)*P.n i k) • P.invField i := by
  let F (i : I) (z : E → ℂ) := ((α i : ℂ)*P.n i k)*P.A i z
  have hF (i : I) : MemLp (F i) 2 P.μ := (P.L2_A i).const_mul _
  have he (i : I) : asL2 (hF i) = ((α i : ℂ)*P.n i k) • P.invField i :=
    asL2_mul (P.L2_A i) _
  simp_rw [← he,← asL2_sum]
  exact asL2_eq _ _ (Eventually.of_forall fun z => P.grad_axis α k z)

theorem field_dir (α : I → ℝ) (h : E → ℂ) :
    P.field α h = ∑ k, conj (h k) • P.field α (axis k) := by
  let F (k : E) (z : E → ℂ) := conj (h k) * P.grad α (axis k) z
  have hF (k : E) : MemLp (F k) 2 P.μ := (P.L2_grad α (axis k)).const_mul _
  have he (k : E) : asL2 (hF k) = conj (h k) • P.field α (axis k) :=
    asL2_mul (P.L2_grad α (axis k)) _
  simp_rw [← he,← asL2_sum]
  exact asL2_eq _ _ (Eventually.of_forall fun z => (P.grad_axes α h z).symm)

theorem split_field :
    (∑ k, (⟪P.field P.p (axis k),P.S (P.field P.p (axis k))⟫_ℂ).re) =
      ∑ i, P.p i * P.contribution i := by
  have h (k : E) : P.S (P.field P.p (axis k)) =
      ∑ i, ((P.p i : ℂ)*P.n i k) • P.S (P.invField i) := by
    rw [P.field_coord,map_sum]
    simp only [map_smul]
  simp only [h,inner_sum,inner_smul_right,Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [contribution,field_dir,sum_inner,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [inner_smul_left,starRingEnd_self_apply,mul_assoc,Complex.re_ofReal_mul]

end PateAllOrders.Tilt.Model

end
