module

public import PateAllOrders.CoreMultiplier
public import PateAllOrders.ResidualEnergy
public import PateAllOrders.PriceIntegral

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
variable (i : I) {d : ℝ}
open Radial

def localCost (v w : P.Core) (z : E → ℂ) :=
  rdot (P.other i z) (v.val z) - P.p i * P.dens v z +
    (rdot (w.val z) (P.defect i z) - P.bilinear w v z)

omit [Nonempty I] in
theorem local_price (hd : 0 < d) (v : P.Core) {z : E → ℂ} (hz : z ∈ P.Ω) :
    P.localCost i v (P.timesQ i hd v) z ≤ P.outlay i (mult d (P.p i)) z := by
  have ho : ‖P.other i z‖ = ‖P.score i z‖ := Complex.norm_conj _
  have hg : ‖P.defect i z‖ = ell (P.p i) (P.u i z) * ‖P.score i z‖ := by
    rw [defect,norm_neg,norm_mul,P.wave_norm i hz]
  unfold localCost bilinear dens
  rw [P.timesQ_eq,P.der_timesQ i hd v hz]
  exact point_price (P.pos i) (P.u_pos hz i) hd ho hg _ _ _ _
    (P.unit_norm i) (P.gradQ_norm i hd hz)

theorem cost_int (v w : P.Core) : Integrable (P.localCost i v w) P.μ :=
  ((P.rdot_int (P.other_L2 i) v.property.mem).sub ((P.dens_int v).const_mul _)).add
    ((P.rdot_int w.property.mem (P.defect_L2 i)).sub (P.pair_int w v))

theorem cost_eq (v w : P.Core) :
    (⟪P.secondary i,P.j (P.inc v)⟫_ℂ).re - P.p i * ‖P.inc v‖^2 +
      ((⟪P.j (P.inc w),P.rhs i⟫_ℂ).re - (⟪P.inc w,P.inc v⟫_ℂ).re) =
      ∫ z, P.localCost i v w z ∂P.μ := by
  have h1 := P.rdot_int (P.other_L2 i) v.property.mem
  have h2 := (P.dens_int v).const_mul (P.p i)
  have h3 := P.rdot_int w.property.mem (P.defect_L2 i)
  have h4 := P.pair_int w v
  unfold localCost
  rw [integral_add (by exact h1.sub h2) (by exact h3.sub h4), integral_sub h1 h2,
    integral_sub h3 h4,integral_const_mul,integral_dens,pair_eq,j_inc,j_inc,
    secondary,rhs,re_as,re_as]
  rfl

theorem compare_test (hd : 0 < d) (v : P.Core) :
    let w := P.timesQ i hd v
    (⟪P.secondary i,P.j (P.inc v)⟫_ℂ).re - P.p i * ‖P.inc v‖^2 +
      ((⟪P.j (P.inc w),P.rhs i⟫_ℂ).re - (⟪P.inc w,P.inc v⟫_ℂ).re) ≤
      ∫ z, P.outlay i (mult d (P.p i)) z ∂P.μ := by
  intro w
  rw [P.cost_eq]
  exact integral_mono_ae (P.cost_int i v w) (P.outlay_int i hd)
    (P.ae.mono fun _ hz => P.local_price i hd v hz)

end PateAllOrders.Tilt.Model

end
