module

public import PateAllOrders.WeakCost
public import PateAllOrders.PriceComparison
public import PateAllOrders.FormVariance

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
open Radial

theorem residual_cost (i : I) : P.penalty i ≤ P.charge i / P.p i := by
  refine P.limiting_cost i ?_
  intro d hd
  exact Forms.residual_test P.j (P.secondary i) (P.rhs i) (P.p i) P.core_dense
    (P.residual i) (fun v => P.inc (P.timesQ i hd v)) (P.residual_equation i)
    (P.timesQ_bound i hd) (P.compare_test i hd)

def floorTerm (i : I) := P.p i ^ 2 *
  (iteratedDeriv 2 logGamma (P.p i) + kappa (P.p i) * deficit P.M P.v P.p i)

variable [Nonempty E]

theorem factor_contribution (i : I) :
    mixedMass P.v P.p * P.floorTerm i ≤ P.p i * P.contribution i ∧
    (P.partner i → mixedMass P.v P.p * P.floorTerm i < P.p i * P.contribution i) := by
  have h := P.contribution_bound i (P.residual_cost i)
  rw [show mixedMass P.v P.p * P.floorTerm i = P.p i * P.target i by
    unfold floorTerm target; ring]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (P.pos i).le,
    fun hp => mul_lt_mul_of_pos_left (h.2 hp) (P.pos i)⟩

-- An arbitrary real center is allowed. The strict contribution of
-- one interacting pair suffices for strictness of the sum.
theorem tilted_bound (c : ℝ) :
    let lower := mixedMass P.v P.p * ∑ i, P.floorTerm i
    let V := ∫ z, (rayY P.v P.p z-c)^2 ∂P.μ
    lower ≤ V ∧ (¬Diag P.M → lower < V) := by
  dsimp only
  rw [mul_sum]
  have he (i) (_ : i ∈ univ) := (P.factor_contribution i).1
  refine ⟨(sum_le_sum he).trans (P.variance c), fun h => ?_⟩
  unfold Diag at h
  push Not at h
  obtain ⟨i,j,hne,hij⟩ := h
  exact (sum_lt_sum he ⟨i,mem_univ _,(P.factor_contribution i).2 ⟨j,hne,hij⟩⟩).trans_le
    (P.variance c)

end PateAllOrders.Tilt.Model

end
