module

public import PateAllOrders.StrictTests
public import PateAllOrders.ScoreSquare

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) (h : E → ℂ)

theorem volume_ac : volume ≪ P.μ := by
  refine withDensity_absolutelyContinuous' P.w_cont.measurable.ennreal_ofReal.aemeasurable ?_
  filter_upwards [P.full] with z hz
  exact (ENNReal.ofReal_pos.mpr (by rw [P.w_exp hz]; positivity)).ne'

instance openPositive : Measure.IsOpenPosMeasure P.μ := P.volume_ac.isOpenPosMeasure

theorem Hscore_cont : ContinuousAt (P.Hscore h) h := by
  rw [show P.Hscore h = _ from funext (P.Hscore_eq h)]
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun j _ => ?_
  by_cases hj : P.X j h = 0
  · simp only [hj,zero_div,mul_zero]
    exact continuousAt_const
  exact tendsto_const_nhds.mul (tendsto_const_nhds.div ((smooth_line _ (k := 1)).continuousAt.tendsto) hj)

theorem Hscore_ne (hh : ∃ j, P.X j h ≠ 0) : P.Hscore h h ≠ 0 := by
  have ht (j : I) : ((P.p j : ℂ)*(P.X j h / P.X j h)).re =
      if P.X j h = 0 then 0 else P.p j := by
    by_cases hj : P.X j h = 0 <;> simp [hj]
  suffices 0 < (P.Hscore h h).re from fun he => by simp [he] at this
  rw [P.Hscore_eq,Complex.re_sum]
  simp_rw [ht]
  obtain ⟨j,hj⟩ := hh
  exact sum_pos' (fun i _ => by split; exact le_rfl; exact (P.pos i).le)
    ⟨j,mem_univ _,by simpa [hj] using P.pos j⟩

variable [Nonempty I] [Nonempty E] (hu : herm h h = 1)
include hu

theorem flow_positive : TestsPositive P.μ (P.flow h) (rad h) := by
  intro g hc hk hn
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuous hc
  obtain ⟨K,C,hK,hd,hb⟩ := tail_primitive hc hk hn
  rw [P.score_square h hu hK hc hd (fun x hx => (hb x hx).2) (fun x _ => hD x)]
  exact integral_nonneg fun z => mul_nonneg (sq_nonneg _) (hb _ (sq_nonneg _)).1

theorem flow_strict (hh : ∃ j, P.X j h ≠ 0) : 0 < ∫ z, P.flow h z ∂P.μ := by
  have he := P.score_square h hu (K := fun _ => 1) (g := fun _ => 1)
    (C := 1) (D := 1) contDiff_const continuous_const
    (fun x => by simpa only [sub_self] using hasDerivAt_const x (1:ℝ))
    (fun _ _ => by simp) (fun _ _ => by simp)
  simp only [mul_one] at he
  rw [he]
  have hi := P.L2_Hscore h
  refine (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi)).mpr ?_
  exact Measure.measure_pos_of_mem_nhds P.μ
    (((P.Hscore_cont h).norm.pow 2).eventually_ne
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (P.Hscore_ne h hh))))

theorem flow_test (hh : ∃ j, P.X j h ≠ 0) {g : ℝ → ℝ} (hg : Measurable g)
    (hp : ∀ᵐ z ∂P.μ, 0 < g (rad h z))
    (hi : Integrable (fun z => P.flow h z*g (rad h z)) P.μ) :
    0 < ∫ z, P.flow h z*g (rad h z) ∂P.μ :=
  (P.flow_positive h hu).strict (P.meas_flow _) (P.flow_int _)
    (by unfold rad herm dotProduct; fun_prop) (P.flow_strict h hu hh) hg hp hi

end PateAllOrders.Tilt.Model

end
