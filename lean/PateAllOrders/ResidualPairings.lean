module

public import PateAllOrders.WaveAdjoint
public import PateAllOrders.GradientFactors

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
open Radial

def rhs : P.Space := asL2 (P.defect_L2 i)
def secondary : P.Space := asL2 (P.other_L2 i)
def initial : P.Space := asL2 (P.sol_L2 i)

theorem field_along :
    P.field P.p (P.n i) = (P.p i : ℂ) • P.invField i + P.secondary i := by
  unfold field invField secondary
  rw [← asL2_mul,← asL2_add]
  apply asL2_eq
  refine Eventually.of_forall fun z => ?_
  have h := P.drift_along i z
  change P.X i z - P.grad P.p (P.n i) z = P.X i z - _ at h
  exact sub_right_inj.mp h

theorem inv_sol :
    (⟪P.invField i,P.initial i⟫_ℂ).re = P.meanBeta i := by
  rw [invField,initial,re_as,meanBeta]
  refine integral_congr_ae ?_
  filter_upwards [P.ae] with z hz
  rw [A,sol,map_inv₀,starRingEnd_self_apply,← mul_assoc,inv_mul_cancel₀ (P.X_ne hz i),
    one_mul,Complex.ofReal_re]

omit [Nonempty I] in
theorem sol_split {z : E → ℂ} (hz : z ∈ P.Ω) :
    conj (P.other i z)*P.sol i z - (P.p i : ℂ)*(conj (P.sol i z)*P.defect i z) =
      P.A i z * P.score i z * (profit (P.p i) (P.u i z) : ℂ) := by
  have hx := P.X_ne hz i
  have hy : conj (P.X i z) ≠ 0 := by simpa using hx
  simp only [other,sol,defect,wave,A,profit,ell_eq,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_one,map_mul,starRingEnd_self_apply,Complex.conj_ofReal,P.u_cast]
  field_simp

theorem revenue_pair :
    (⟪P.secondary i,P.initial i⟫_ℂ).re - P.p i*(⟪P.initial i,P.rhs i⟫_ℂ).re =
      P.revenue i := by
  have h1 : Integrable (fun z => conj (P.other i z)*P.sol i z) P.μ :=
    (P.other_L2 i).star.integrable_mul (P.sol_L2 i)
  have h2 : Integrable (fun z => conj (P.sol i z)*P.defect i z) P.μ :=
    (P.sol_L2 i).star.integrable_mul (P.defect_L2 i)
  rw [secondary,initial,rhs,re_as,re_as,← integral_const_mul,
    ← integral_sub (by exact h1.re) (by exact h2.re.const_mul (P.p i)),revenue]
  refine integral_congr_ae ?_
  filter_upwards [P.ae] with z hz
  rw [← Complex.re_ofReal_mul,← Complex.sub_re,P.sol_split i hz,cross,
    Complex.mul_re (P.A i z * P.score i z),Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

end PateAllOrders.Tilt.Model

end
