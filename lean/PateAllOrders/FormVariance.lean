module

public import PateAllOrders.TiltObservable
public import PateAllOrders.FamilyVariance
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

def adjSum (v : E → P.Core) := ∑ k, P.testAdj k (v k)
def D (k : E) (v : P.Core) := P.ev (some k) (P.inc v)

variable [Nonempty E]

-- Sum the two-coordinate commutator over the test family. The diagonal
-- Kronecker term gives the sum of squared function norms. The remaining
-- mixed products have exactly the index order used by the curl estimate
-- in the Hilbert space variance test.
theorem adjSum_energy (v : E → P.Core) :
    ‖P.adjSum v‖^2 = (∑ k, ‖P.j (P.inc (v k))‖^2) +
      ∑ k, ∑ l, (⟪P.D l (v k),P.D k (v l)⟫_ℂ).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),RCLike.re_eq_complex_re,adjSum,sum_inner,
    Complex.re_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [inner_sum]
  simp only [P.adjoint_identity,sum_add_distrib,axis_herm,axis,ite_mul,one_mul,zero_mul,
    sum_ite_eq,mem_univ,ite_true,Complex.add_re,Complex.re_sum]
  rw [← RCLike.re_eq_complex_re,inner_self_eq_norm_sq]
  rfl

theorem adjSum_pair (v : E → P.Core) (c : ℝ) :
    (⟪asL2 (P.L2_centered P.p c),P.adjSum v⟫_ℂ).re =
      ∑ k, (⟪P.field P.p (axis k),P.j (P.inc (v k))⟫_ℂ).re := by
  rw [adjSum,inner_sum,Complex.re_sum]
  exact sum_congr rfl fun k _ => congrArg Complex.re (P.centered_pair P.p c k (v k))

theorem variance (c : ℝ) : (∑ i, P.p i*P.contribution i) ≤
    ∫ z, (rayY P.v P.p z-c)^2 ∂P.μ := by
  rw [← P.centered_norm,← P.split_field]
  exact Forms.family_variance P.j (fun k => P.field P.p (axis k)) _ P.inc P.adjSum P.D
    P.core_dense (fun v => P.adjSum_pair v c) P.adjSum_energy
    (fun v => P.V_norm (P.inc v))

end PateAllOrders.Tilt.Model

end
