module

public import PateAllOrders.WeakGradient
public import PateAllOrders.ResidualPairings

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
variable (i : I)
open ContinuousLinearMap

def residual : P.V := adjoint P.j (P.rhs i)
def penalty := (⟪P.secondary i,P.j (P.residual i)⟫_ℂ).re - P.p i * ‖P.residual i‖^2

theorem residual_equation (v : P.V) : ⟪v,P.residual i⟫_ℂ = ⟪P.j v,P.rhs i⟫_ℂ :=
  adjoint_inner_right P.j v (P.rhs i)

variable [Nonempty E]

theorem solution_eq :
    P.S (P.invField i) = P.initial i - P.j (P.residual i) := by
  obtain ⟨w,hw,hg⟩ := P.regular_graph (fun _ hz => P.sol_smooth i hz) (P.sol_L2 i)
    (fun k => P.db_sol_L2 i (axis k)) (fun _ hz => P.sol_bound i hz)
  have hd (k : E) : P.ev (some k) w = P.n i k • asL2 (P.wave_lp i) := by
    rw [hg,← asL2_mul]
    apply asL2_eq
    filter_upwards [P.ae] with z hz
    rw [P.db_sol i _ hz,P.X_axis,starRingEnd_self_apply]
  have ha : P.adj (P.n i) (P.wave i) =ᵐ[P.μ] (P.A i + P.defect i) - P.sol i :=
    P.ae.mono fun _ hz => P.adj_wave i hz
  have hm := ((P.L2_A i).add (P.defect_L2 i)).sub (P.sol_L2 i)
  have he := P.directional_equation (P.n i) w (fun _ hz => P.wave_smooth i hz)
    (P.wave_lp i) (hm.ae_eq ha.symm) hd
  rw [asL2_eq _ hm ha,asL2_sub ((P.L2_A i).add (P.defect_L2 i)) (P.sol_L2 i),
    asL2_add (P.L2_A i) (P.defect_L2 i),hw,add_sub_cancel,map_add] at he
  exact eq_sub_of_add_eq he

theorem residual_pair :
    (⟪P.invField i,P.j (P.residual i)⟫_ℂ).re =
      (⟪P.initial i,P.rhs i⟫_ℂ).re - ‖P.residual i‖^2 := by
  change (⟪P.invField i,Forms.resolvent P.j (P.rhs i)⟫_ℂ).re = _
  rw [Forms.symmetry]
  change (⟪P.S (P.invField i),P.rhs i⟫_ℂ).re = _
  rw [P.solution_eq,inner_sub_left,Complex.sub_re,← P.residual_equation]
  congr 1
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (P.residual i)

theorem contribution_eq :
    P.contribution i = P.p i * P.meanBeta i + P.revenue i - P.penalty i := by
  rw [contribution,field_along,solution_eq,inner_add_left,inner_smul_left,
    inner_sub_right,inner_sub_right,Complex.conj_ofReal,Complex.add_re,
    Complex.re_ofReal_mul,Complex.sub_re,Complex.sub_re,P.inv_sol,P.residual_pair,penalty]
  linarith [P.revenue_pair i]

theorem contribution_bound (hp : P.penalty i ≤ P.charge i / P.p i) :
    P.target i ≤ P.contribution i ∧ (P.partner i → P.target i < P.contribution i) := by
  have he : P.gain i ≤ P.contribution i := by
    rw [gain,contribution_eq]
    exact sub_le_sub_left hp _
  exact ⟨(P.factor_gain i).1.trans he,fun h => ((P.factor_gain i).2 h).trans_le he⟩

end PateAllOrders.Tilt.Model

end
