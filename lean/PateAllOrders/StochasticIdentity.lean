module

public import PateAllOrders.TiltProbability
public import PateAllOrders.GammaMajorant
public import PateAllOrders.GammaConvergence
public import PateAllOrders.BoundedApprox

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)
open Stoch Set

variable [Nonempty I] [Nonempty E] (i : I) {f : ℝ → ℝ} {C : ℝ}

theorem stein_continuous (hf : BoundedTest f C) (hc : Continuous f) :
    (∫ z, P.cross i z * sol (P.p i) f (P.u i z) ∂P.μ) =
      ∫ z, centered (P.p i) f (P.u i z) ∂P.μ := by
  have hs := P.pos i
  have ht := P.test_L2 i (sol_meas hs hf) (sol_bound hs hf)
  have hi := P.bdd_int i hf.meas hf.bound
  have hg : Integrable (fun z => centered (P.p i) f (P.u i z)) P.μ :=
    (integrable_const _).sub hi
  exact P.radial_first i (fun _ => sol_smooth hs hf (fun _ _ => hc.continuousAt)) ht hg
    (fun _ => sol_deriv hs hf (fun _ _ => hc.continuousAt))

-- Lebesgue convergence controls the primitive at every positive
-- argument. The pushforward part controls the original test under μ.
theorem stein_identity (hf : BoundedTest f C) :
    (∫ z, P.cross i z * sol (P.p i) f (P.u i z) ∂P.μ) =
      ∫ z, centered (P.p i) f (P.u i z) ∂P.μ := by
  have hs := P.pos i
  let v := (Ioi (0:ℝ)).indicator f
  have hm : Measurable v := hf.meas.indicator measurableSet_Ioi
  have hb (x) : ‖v x‖ ≤ C := by
    by_cases hx : x ∈ Ioi (0:ℝ)
    · simpa only [v,indicator_of_mem hx] using hf.bound x hx
    simpa only [v,indicator_of_notMem hx,norm_zero] using hf.nonneg
  obtain ⟨g,hc,hb',ha⟩ := bounded_approx
    (volume.restrict (Ioi (0:ℝ)) + P.μ.map (P.u i)) hm hb
  rw [ae_add_measure_iff] at ha
  have hg (n) : BoundedTest (g n) C := ⟨(hc n).measurable,fun x _ => hb' n x⟩
  have hl : ∀ᵐ x ∂volume.restrict (Ioi 0), Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ha.1] with x hx h
    simpa only [v,indicator_of_mem hx] using h
  have hl' := ae_of_ae_map (P.u_meas i).aemeasurable ha.2
  have h₁ : Tendsto (fun n => ∫ z, P.cross i z * sol (P.p i) (g n) (P.u i z) ∂P.μ)
      atTop (𝓝 (∫ z, P.cross i z * sol (P.p i) f (P.u i z) ∂P.μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (P.test_cross_int i (P.test_L2 i (sol_meas hs (hg n)) (sol_bound hs (hg n)))).aestronglyMeasurable)
      ((P.cross_int i).norm.mul_const (uniform (P.p i) C)) ?_ ?_
    · intro n
      filter_upwards [P.ae] with z hz
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (sol_bound hs (hg n) _ (P.u_pos hz i)) (norm_nonneg _)
    exact P.ae.mono fun z hz => (sol_tendsto hs hf hg hl (P.u_pos hz i)).const_mul (P.cross i z)
  have h₂ : Tendsto (fun n => ∫ z, centered (P.p i) (g n) (P.u i z) ∂P.μ)
      atTop (𝓝 (∫ z, centered (P.p i) f (P.u i z) ∂P.μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (measurable_const.sub ((hg n).meas.comp (P.u_meas i))).aestronglyMeasurable)
      (integrable_const (C+C)) ?_ ?_
    · intro n
      exact Eventually.of_forall fun z => (norm_sub_le _ _).trans
        (add_le_add (average_bound hs (hg n)) (hb' n _))
    filter_upwards [P.ae,hl'] with z hz h
    have hu : P.u i z ∈ Ioi 0 := P.u_pos hz i
    unfold v at h
    rw [indicator_of_mem hu] at h
    exact (average_tendsto hs hg hl).sub h
  exact tendsto_nhds_unique (h₁.congr' (Eventually.of_forall fun n =>
    P.stein_continuous i (hg n) (hc n))) h₂

end PateAllOrders.Tilt.Model

end
