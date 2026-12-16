module

public import PateAllOrders.FieldSmooth
public import PateAllOrders.TiltProbability

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Matrix Resolvent
open scoped Matrix ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) {z : E → ℂ} [DecidableEq I] {a : ℝ}

def K (a : ℝ) := ∫ z, k (P.jac z) a ∂P.ν
def squareH (a : ℝ) := ∫ z, radiusSq (h (P.jac z) a) ∂P.ν
def avgTrace (a : ℝ) := ∫ z, traceTerm (P.jac z) a ∂P.ν

variable [Nonempty I]

theorem k_int (ha : 0 < a) : Integrable (fun z => k (P.jac z) a) P.ν := by
  refine P.intν ((integrable_const (Fintype.card I / a)).mono'
    (P.meas_on fun z hz => ?_) (Eventually.of_forall fun z => ?_))
  · simp only [k_sum]
    unfold ContinuousAt
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (Complex.continuous_re.continuousAt.comp (P.h_smooth hz ha i).continuousAt)
  rw [Real.norm_of_nonneg (k_bound _ ha).1]
  exact (k_bound _ ha).2

theorem squareH_int (ha : 0 < a) :
    Integrable (fun z => radiusSq (h (P.jac z) a)) P.ν := by
  refine P.intν ((integrable_const (Fintype.card I / a^2)).mono'
    (P.meas_on fun z hz => ?_) (Eventually.of_forall fun z => ?_))
  · unfold ContinuousAt radiusSq
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (P.h_smooth hz ha i).continuousAt.norm.pow 2
  rw [Real.norm_of_nonneg (radius_nn _)]
  exact h_bound _ ha

theorem trace_int (ha : 0 < a) :
    Integrable (fun z => traceTerm (P.jac z) a) P.ν := by
  refine P.intν ((integrable_const (Fintype.card I / a^2)).mono'
    (P.meas_on fun z hz => ?_) (Eventually.of_forall fun z => trace_uniform _ ha))
  unfold ContinuousAt traceTerm
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (Complex.continuous_re.continuousAt.comp (P.d_smooth hz ha i).continuousAt).mul (Complex.continuous_re.continuousAt.comp (P.h_smooth hz ha i).continuousAt)

theorem K_bound (ha : 0 < a) : 0 ≤ P.K a ∧ P.K a ≤ Fintype.card I / a := by
  refine ⟨integral_nonneg fun _ => (k_bound _ ha).1,?_⟩
  exact (integral_mono (P.k_int ha) (integrable_const _) fun z =>
    (k_bound (P.jac z) ha).2).trans_eq (by simp)

theorem K_deriv (ha : 0 < a) : HasDerivAt P.K (-P.squareH a) a := by
  let F (t : ℝ) (y : E → ℂ) := k (P.jac y) t
  let G (t : ℝ) (y : E → ℂ) := -radiusSq (h (P.jac y) t)
  have h0 : 0 < a/2 := by positivity
  have hS : Set.Ioi (a/2) ∈ 𝓝 a := lt_mem_nhds (by linarith)
  have hi : ∀ᶠ x in 𝓝 a, AEStronglyMeasurable (F x) P.ν := by
    filter_upwards [lt_mem_nhds ha] with x hx
    exact (P.k_int hx).aestronglyMeasurable
  have hg : Integrable (G a) P.ν := (P.squareH_int ha).neg
  have hm : ∀ᵐ z ∂P.ν, ∀ x ∈ Set.Ioi (a/2), ‖G x z‖ ≤ Fintype.card I / (a/2)^2 := by
    refine Eventually.of_forall fun z x hx => ?_
    unfold G
    rw [norm_neg,Real.norm_of_nonneg (radius_nn _)]
    exact (h_bound _ (h0.trans hx)).trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_left₀ h0.le (le_of_lt hx) _))
  have hd : ∀ᵐ z ∂P.ν, ∀ x ∈ Set.Ioi (a/2), HasDerivAt (F · z) (G x z) x :=
    Eventually.of_forall fun _ _ hx => k_deriv _ (h0.trans hx)
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    hS hi (P.k_int ha) hg.aestronglyMeasurable hm (integrable_const _) hd).2
  unfold G at ht
  rw [integral_neg] at ht
  exact ht

end PateAllOrders.Tilt.Model

end
