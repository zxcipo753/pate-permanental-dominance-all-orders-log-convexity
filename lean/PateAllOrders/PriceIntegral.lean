module

public import PateAllOrders.MultiplierPrice
public import PateAllOrders.CostTransfer

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) (i : I) [Nonempty I]

open Radial

def outlay (q : ℝ → ℝ) (z : E → ℂ) :=
  ‖P.score i z‖^2 * price (P.p i) (P.u i z) (q (P.u i z))

theorem outlay_meas (d : ℝ) :
    AEStronglyMeasurable (P.outlay i (mult d (P.p i))) P.μ :=
  (P.score_sq i).aestronglyMeasurable.mul
    (((price_meas_d _ d).comp (P.u_meas i)).aestronglyMeasurable)

theorem outlay_int {d : ℝ} (hd : 0 < d) : Integrable (P.outlay i (mult d (P.p i))) P.μ :=
  (P.score_sq i).mul_bdd (((price_meas_d _ d).comp (P.u_meas i)).aestronglyMeasurable)
    (P.ae.mono fun _ hz => price_bound (P.pos i) hd (P.u_pos hz i))

theorem outlay_lim :
    Tendsto (fun d => ∫ z, P.outlay i (mult d (P.p i)) z ∂P.μ) (𝓝[>] 0)
      (𝓝 (∫ z, P.outlay i (optim (P.p i)) z ∂P.μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖P.score i z‖^2*(2/P.p i))
    (Eventually.of_forall (P.outlay_meas i)) ?_ ((P.score_sq i).mul_const _) ?_
  · filter_upwards [small_radii] with d hd
    filter_upwards [P.ae] with z hz
    rw [outlay,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (price_bound (P.pos i) hd.1 (P.u_pos hz i)) (sq_nonneg _)
  filter_upwards [P.ae] with z hz
  exact (price_limit (P.pos i) (P.u_pos hz i)).const_mul _

theorem limiting_cost {a : ℝ}
    (ha : ∀ d : ℝ, 0 < d → a ≤ ∫ z, P.outlay i (mult d (P.p i)) z ∂P.μ) :
    a ≤ (∫ z, ‖P.score i z‖^2 * cost (P.p i) (P.u i z) ∂P.μ) / P.p i := by
  have hs := P.pos i
  have ho : Integrable (P.outlay i (optim (P.p i))) P.μ := by
    refine (P.score_sq i).mul_bdd (((price_meas _).comp (P.u_meas i)).aestronglyMeasurable)
      (c := 2/P.p i) ?_
    filter_upwards [P.ae] with z hz
    have hu := P.u_pos hz i
    exact le_of_tendsto (price_limit hs hu).norm
      (small_radii.mono fun _ hd => price_bound hs hd.1 hu)
  refine (ge_of_tendsto (P.outlay_lim i) (small_radii.mono fun _ hd => ha _ hd.1)).trans ?_
  rw [← integral_div]
  refine integral_mono_ae ho ((P.cost_integrable i).div_const _) ?_
  filter_upwards [P.ae] with z hz
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (price_le hs (P.u_pos hz i)) (sq_nonneg _)

end PateAllOrders.Tilt.Model

end
