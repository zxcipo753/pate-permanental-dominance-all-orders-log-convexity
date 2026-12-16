module

public import PateAllOrders.CoreEnergy
public import PateAllOrders.PointPrice
public import PateAllOrders.RadialSolution

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)
open scoped InnerProductSpace
variable (i : I) {d : ℝ} {z : E → ℂ}
open Radial

def weightQ (d : ℝ) (z : E → ℂ) : ℂ := mult d (P.p i) (P.u i z)
def gradQ (d : ℝ) (z : E → ℂ) (k : E) := db (axis k) (P.weightQ i d) z

theorem weightQ_smooth (hd : 0 < d) (hz : z ∈ P.Ω) :
    ContDiffAt ℝ 2 (P.weightQ i d) z :=
  smooth_cast ((mult_smooth (P.pos i) hd (P.u_pos hz i)).comp z (P.smooth_u i))

def timesQ (hd : 0 < d) (v : P.Core) : P.Core :=
  ⟨_,v.property.mul (fun _ hz => P.weightQ_smooth i hd hz)⟩

theorem timesQ_eq (hd : 0 < d) (v : P.Core) (z : E → ℂ) :
    (P.timesQ i hd v).val z = (mult d (P.p i) (P.u i z) : ℂ) * v.val z := rfl

theorem gradQ_norm (hd : 0 < d) (hz : z ∈ P.Ω) (k : E) :
    ‖P.gradQ i d z k‖ = √(P.u i z)*|multD d (P.p i) (P.u i z)| * ‖P.n i k‖ := by
  unfold gradQ weightQ
  rw [P.db_radial _ _ (mult_deriv (P.pos i) hd (P.u_pos hz i)),
    norm_mul,norm_mul,Complex.norm_conj,P.X_axis,Complex.norm_conj,Complex.norm_real,
    Real.norm_eq_abs,u,Real.sqrt_sq (norm_nonneg _)]
  ring

theorem der_timesQ (hd : 0 < d) (v : P.Core) (hz : z ∈ P.Ω) :
    P.derVec (P.timesQ i hd v) z =
      fun k => (mult d (P.p i) (P.u i z) : ℂ) * P.derVec v z k + P.gradQ i d z k * v.val z := by
  funext k
  exact db_mul (axis k) ((P.weightQ_smooth i hd hz).differentiableAt (by norm_num))
    ((v.property.smooth z hz).differentiableAt (by norm_num))

theorem dens_bound (hd : 0 < d) (v : P.Core) (hz : z ∈ P.Ω) :
    P.dens (P.timesQ i hd v) z ≤ 3 * multTop d (P.p i)^2 * P.dens v z := by
  obtain ⟨h0,_,h1⟩ := mult_bounds (P.pos i) hd (P.u_pos hz i)
  unfold dens
  rw [P.der_timesQ i hd v hz,P.timesQ_eq]
  refine energy_mul_bound h0 ((le_add_of_nonneg_left (P.pos i).le).trans h1)
    _ _ _ _ (P.unit_norm i) ?_
  intro k
  rw [P.gradQ_norm i hd hz]
  exact mul_le_mul_of_nonneg_right (mult_gradient (P.pos i) hd (P.u_pos hz i)) (norm_nonneg _)

theorem timesQ_bound [Nonempty I] (hd : 0 < d) (v : P.Core) :
    ‖P.inc (P.timesQ i hd v)‖ ≤ 2 * multTop d (P.p i) * ‖P.inc v‖ := by
  have ht : 0 < multTop d (P.p i) := mul_pos (P.pos i) (Real.exp_pos _)
  have he := integral_mono_ae (P.dens_int (P.timesQ i hd v))
    ((P.dens_int v).const_mul (3*multTop d (P.p i)^2))
    (P.ae.mono fun _ hz => P.dens_bound i hd v hz)
  rw [integral_const_mul,← P.integral_dens,← P.integral_dens] at he
  apply le_of_sq_le_sq _ (by positivity)
  linarith [sq_nonneg (multTop d (P.p i)*‖P.inc v‖)]

end PateAllOrders.Tilt.Model

end
