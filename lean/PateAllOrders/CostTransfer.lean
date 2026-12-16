module

public import PateAllOrders.CostIntegral

@[expose] public section

noncomputable section

namespace PateAllOrders

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Radial

namespace Radial

theorem small_radii : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (zero_lt_one : (0:ℝ) < 1))] with d hd hd' using ⟨hd,hd'.le⟩

theorem cost_bounds {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    ‖cost s u‖ ≤ 3 ∧ ‖fee s u‖ ≤ 3*u+(3*s+6) := by
  obtain ⟨he,hf⟩ := cost_limits hs u
  exact ⟨le_of_tendsto he.norm (small_radii.mono fun _ hd =>
    (smooth_bounds hs hd.1 hd.2 hu).1),
    le_of_tendsto hf.norm (small_radii.mono fun _ hd => (smooth_bounds hs hd.1 hd.2 hu).2)⟩

end Radial

namespace Tilt.Model

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) (i : I) [Nonempty I]

theorem score_sq : Integrable (fun z => ‖P.score i z‖^2) P.μ :=
  (memLp_two_iff_integrable_sq_norm (P.L2_score i).aestronglyMeasurable).mp (P.L2_score i)

theorem cost_integrable :
    Integrable (fun z => ‖P.score i z‖^2 * cost (P.p i) (P.u i z)) P.μ :=
  (P.score_sq i).mul_bdd ((cost_meas _).comp (P.u_meas i)).aestronglyMeasurable
    (P.ae.mono fun _ hz => (cost_bounds (P.pos i) (P.u_pos hz i)).1)

variable [Nonempty E]

theorem fee_integrable :
    Integrable (fun z => P.cross i z * fee (P.p i) (P.u i z)) P.μ :=
  P.test_cross_int i (P.test_linear i (fee_meas _) (fun _ hx => (cost_bounds (P.pos i) hx).2))

theorem cost_transfer :
    (∫ z, ‖P.score i z‖^2 * cost (P.p i) (P.u i z) ∂P.μ) =
      ∫ z, P.cross i z * fee (P.p i) (P.u i z) ∂P.μ := by
  have hs := P.pos i
  let F (d : ℝ) (z : E → ℂ) := ‖P.score i z‖^2 * smoothCost d (P.p i) (P.u i z)
  let G (d : ℝ) (z : E → ℂ) := P.cross i z * smoothFee d (P.p i) (P.u i z)
  have he : (fun d => ∫ z, F d z ∂P.μ) =ᶠ[𝓝[>] 0] (fun d => ∫ z, G d z ∂P.μ) :=
    small_radii.mono fun _ hd => P.fee_identity i hd.1 hd.2
  apply tendsto_nhds_unique_of_eventuallyEq _ _ he
  · refine tendsto_integral_filter_of_dominated_convergence
      (fun z => ‖P.score i z‖^2 * 3) (Eventually.of_forall fun d =>
        (P.score_sq i).aestronglyMeasurable.mul
          (((cost_measurable d _).1.comp (P.u_meas i)).aestronglyMeasurable))
      ?_ ((P.score_sq i).mul_const _) (Eventually.of_forall fun z =>
        ((cost_limits hs (P.u i z)).1.const_mul _))
    filter_upwards [small_radii] with d hd
    filter_upwards [P.ae] with z hz
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (smooth_bounds hs hd.1 hd.2 (P.u_pos hz i)).1 (sq_nonneg _)
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun d => (P.cross_int i).aestronglyMeasurable.mul
      (((cost_measurable d _).2.comp (P.u_meas i)).aestronglyMeasurable))
    ?_ (P.linear_integrable i 3 (3*P.p i+6)) (Eventually.of_forall fun z =>
      ((cost_limits hs (P.u i z)).2.const_mul _))
  filter_upwards [small_radii] with d hd
  filter_upwards [P.ae] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (smooth_bounds hs hd.1 hd.2 (P.u_pos hz i)).2 (norm_nonneg _)

end Tilt.Model

end PateAllOrders

end
