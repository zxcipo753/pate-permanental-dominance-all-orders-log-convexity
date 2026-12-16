module

public import PateAllOrders.GammaFlux

@[expose] public section

noncomputable section

namespace PateAllOrders.Stoch

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set Real
variable {s u C : ℝ} {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ}

-- Pointwise convergence of the solution for *every* positive u only
-- needs almost everywhere convergence of the input in Lebesgue measure.
theorem average_tendsto (hs : 0 < s) (hg : ∀ n, BoundedTest (g n) C)
    (hl : ∀ᵐ x ∂volume.restrict (Ioi 0), Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => average s (g n)) atTop (𝓝 (average s f)) := by
  unfold average
  refine Tendsto.div_const (tendsto_integral_of_dominated_convergence _
    (fun n => (test_int hs (hg n)).aestronglyMeasurable)
    ((w_int hs).const_mul C) ?_ ?_) _
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul,Real.norm_of_nonneg (w_pos hx s).le,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hg n).bound x hx) (w_pos hx s).le
  exact hl.mono fun x h => h.const_mul (w s x)

theorem sol_tendsto (hs : 0 < s) (hf : BoundedTest f C) (hg : ∀ n, BoundedTest (g n) C)
    (hl : ∀ᵐ x ∂volume.restrict (Ioi 0), Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (hu : 0 < u) : Tendsto (fun n => sol s (g n) u) atTop (𝓝 (sol s f u)) := by
  have ha := average_tendsto hs hg hl
  have ht : Tendsto (fun n => ∫ x in Ioi u, source s (g n) x) atTop
      (𝓝 (∫ x in Ioi u, source s f x)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (source_meas s (hg n)).aestronglyMeasurable)
      (((w_int hs).mono_set (Ioi_subset_Ioi hu.le)).const_mul (C+C)) ?_ ?_
    · intro n
      exact (ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
        source_bound hs (hg n) (hu.trans hx)
    exact (ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hu.le) hl).mono
      fun x h => (ha.sub h).const_mul (w s x)
  simp only [sol_eq hu,upper_flux hs hf hu,show ∀ n, flux s (g n) u = _ from
    fun n => upper_flux hs (hg n) hu]
  exact ht.div_const (w s u)

end PateAllOrders.Stoch

end
