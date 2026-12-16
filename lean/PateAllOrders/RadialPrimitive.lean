module

public import Mathlib

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Real Set

theorem tail_primitive {g : ℝ → ℝ} (hc : Continuous g) (hk : HasCompactSupport g)
    (hn : ∀ t, 0 ≤ g t) :
    ∃ (K : ℝ → ℝ) (C : ℝ), ContDiff ℝ 1 K ∧
      (∀ u, HasDerivAt K (K u - g u) u) ∧ ∀ u : ℝ, 0 ≤ u → 0 ≤ K u ∧ ‖K u‖ ≤ C := by
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport g) from hk).bddAbove
  let b := max R 0 + 1
  let k (t : ℝ) := exp (-t) * g t
  have hc' : Continuous k := by unfold k; fun_prop
  let K (u : ℝ) := exp u * ∫ t in u..b, k t
  have hd (u : ℝ) : HasDerivAt K (K u - g u) u := by
    have h := intervalIntegral.integral_hasDerivAt_left (hc'.intervalIntegrable u b)
      hc'.aestronglyMeasurable.stronglyMeasurableAtFilter hc'.continuousAt
    convert (Real.hasDerivAt_exp u).mul h using 1
    unfold K k
    rw [Real.exp_neg]
    field_simp
    ring
  have hs : ContDiff ℝ 1 K := by
    have hdif : Differentiable ℝ K := fun x => (hd x).differentiableAt
    rw [contDiff_one_iff_deriv,show deriv K = fun x => K x - g x from funext fun x => (hd x).deriv]
    exact ⟨hdif,hdif.continuous.sub hc⟩
  have h0 : 0 ≤ b := by unfold b; positivity
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := b)).exists_bound_of_continuousOn
    hs.continuous.continuousOn
  refine ⟨K,C,hs,hd,fun u hu => ?_⟩
  rcases le_total u b with h | h
  · exact ⟨mul_nonneg (exp_pos _).le (intervalIntegral.integral_nonneg_of_forall h
      (fun t => mul_nonneg (exp_pos _).le (hn t))),hC u ⟨hu,h⟩⟩
  have he : Set.EqOn k (fun _ => (0:ℝ)) (uIcc u b) := by
    rw [uIcc_of_ge h]
    intro t ht
    have ht' : t ∉ tsupport g := fun he => by
      have h1 : t ≤ R := hR he
      have h2 : b ≤ t := ht.1
      unfold b at h2
      linarith [le_max_left R 0]
    simp only [k,image_eq_zero_of_notMem_tsupport ht',mul_zero]
  have hz : K u = 0 := by
    unfold K
    rw [intervalIntegral.integral_congr he,intervalIntegral.integral_zero,mul_zero]
  rw [hz,norm_zero]
  exact ⟨le_rfl,(norm_nonneg _).trans (hC 0 ⟨le_rfl,h0⟩)⟩

end PateAllOrders.Tilt

end
