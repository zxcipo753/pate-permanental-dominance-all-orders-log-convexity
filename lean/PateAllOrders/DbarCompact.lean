module

public import PateAllOrders.Dbar

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open scoped ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (v : E) {f : E → ℂ}

theorem integral_partial (hc : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    (∫ z, fderiv ℝ f z v ∂μ) = 0 := by
  have hi := (hc.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := v))
  have hd := hi.integrable_of_hasCompactSupport (hk.fderiv_apply ℝ v) (μ := μ)
  have hf := hc.continuous.integrable_of_hasCompactSupport hk (μ := μ)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
    (f := fun _ : E => (1:ℂ)) (g := f) (v := v)
    (by simp) (by simpa using hd) (by simpa using hf)
    (fun _ _ => differentiableAt_const _) (fun x _ => hc.differentiable one_ne_zero x)
  simpa using h

theorem integral_db (hc : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    (∫ z, db v f z ∂μ) = 0 := by
  have hi (u : E) := ((hc.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := u))).integrable_of_hasCompactSupport
    (hk.fderiv_apply ℝ u) (μ := μ)
  unfold db
  rw [integral_div,integral_add (hi v) ((hi _).const_mul _),integral_const_mul,
    integral_partial _ hc hk,integral_partial _ hc hk]
  ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem smooth_db {z : E} {k : WithTop ℕ∞} (hf : ContDiffAt ℝ (k+1) f z) :
    ContDiffAt ℝ k (db v f) z := by
  have h := hf.fderiv_right (m := k) le_rfl
  apply ContDiffAt.div_const
  exact (h.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (h.clm_apply contDiffAt_const))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem support_db : tsupport (db v f) ⊆ tsupport f := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport f)
  by_contra hn
  have he : f =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hn
  exact hz ((db_congr v he).trans (db_const v _))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem smooth_dz {z : E} {k : WithTop ℕ∞} (hf : ContDiffAt ℝ (k+1) f z) :
    ContDiffAt ℝ k (dz v f) z := by
  have h := hf.fderiv_right (m := k) le_rfl
  apply ContDiffAt.div_const
  exact (h.clm_apply contDiffAt_const).sub
    (contDiffAt_const.mul (h.clm_apply contDiffAt_const))

end PateAllOrders.Tilt

end
