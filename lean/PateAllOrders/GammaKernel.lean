module

public import Mathlib

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open Set Real

def kernel (v : ℝ) := ∫ t in Ioi (0:ℝ), exp (-t)/(t+v)
def H (v : ℝ) := 1-v*kernel v

variable {v : ℝ}

theorem kernel_integrable (hv : 0 < v) :
    IntegrableOn (fun t => exp (-t)/(t+v)) (Ioi (0:ℝ)) := by
  refine ((integrableOn_exp_neg_Ioi 0).div_const v).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (exp_pos _).le hv (le_add_of_nonneg_left ht'.le)

theorem kernel_second (hv : 0 < v) :
    let G (t : ℝ) := -exp (-t)/(t+v)^2
    IntegrableOn G (Ioi (0:ℝ)) ∧ (∫ t in Ioi (0:ℝ), G t) = kernel v - 1/v ∧
    HasDerivAt kernel (kernel v - 1/v) v := by
  let F (x t : ℝ) := exp (-t)/(t+x)
  let G (x t : ℝ) := -exp (-t)/(t+x)^2
  have h0 : 0 < v/2 := by positivity
  have hm : Ioi (v/2) ∈ 𝓝 v := lt_mem_nhds (by linarith)
  have hb : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ x ∈ Ioi (v/2),
      ‖G x t‖ ≤ exp (-t)/(v/2)^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro x hx
    have hx' : v/2 < x := hx
    have ht' : 0 < t := ht
    unfold G
    rw [neg_div,norm_neg,Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity) (by gcongr; linarith)
  have hd : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ x ∈ Ioi (v/2),
      HasDerivAt (F · t) (G x t) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro x hx
    have he : t+x ≠ 0 := (add_pos (show 0 < t from ht) (h0.trans hx)).ne'
    simpa only [F,G,zero_mul,zero_sub,mul_one,Pi.div_apply] using!
      (hasDerivAt_const x (exp (-t))).div ((hasDerivAt_id' x).const_add t) he
  obtain ⟨hi,hk⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    hm (Eventually.of_forall fun _ => by unfold F; apply Measurable.aestronglyMeasurable; fun_prop) (kernel_integrable hv)
    (by unfold G; apply Measurable.aestronglyMeasurable; fun_prop) hb ((integrableOn_exp_neg_Ioi 0).div_const _) hd
  have he (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      HasDerivAt (F v) (G v t - F v t) t := by
    have htv : 0 < t+v := add_pos_of_nonneg_of_pos ht hv
    convert ((hasDerivAt_id' t).neg.exp.div ((hasDerivAt_id' t).add_const v) htv.ne') using 1
    unfold G F
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hl : Tendsto (F v) atTop (𝓝 0) := by
    have h := tendsto_exp_neg_atTop_nhds_zero.mul
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop v tendsto_id))
    simpa only [F,div_eq_mul_inv,Function.comp_def,mul_zero,id_eq] using! h
  have hf : Integrable (F v) (volume.restrict (Ioi (0:ℝ))) := kernel_integrable hv
  have hi' := integral_Ioi_of_hasDerivAt_of_tendsto' he (hi.sub hf) hl
  rw [integral_sub hi hf,show F v 0 = 1/v by simp [F]] at hi'
  change (∫ t in Ioi (0:ℝ), G v t) - kernel v = 0-1/v at hi'
  have hj : (∫ t in Ioi (0:ℝ), G v t) = kernel v - 1/v := by linarith
  rw [hj] at hk
  exact ⟨hi,hj,hk⟩

theorem kernel_deriv (hv : 0 < v) : HasDerivAt kernel (kernel v - 1/v) v :=
  (kernel_second hv).2.2

theorem H_tangent (hv : 0 < v) (r : ℝ) :
    1-(1+v)*H v ≤ (1-2*r)*H v+r^2 := by
  let k (t : ℝ) := exp (-t)/(t+v)
  let G (t : ℝ) := -exp (-t)/(t+v)^2
  have hi : Integrable (fun t => exp (-t)) (volume.restrict (Ioi 0)) := integrableOn_exp_neg_Ioi _
  have hk : Integrable k (volume.restrict (Ioi 0)) := kernel_integrable hv
  have hg : Integrable G (volume.restrict (Ioi 0)) := (kernel_second hv).1
  have h : 0 ≤ ∫ t in Ioi (0:ℝ), (1-r)^2 * exp (-t) - (2*v*(1-r))*k t - v^2*G t := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    unfold k G
    field_simp
    nlinarith [mul_nonneg (exp_pos (-t)).le (sq_nonneg ((1-r)*(t+v)-v))]
  have hsub : Integrable (fun t => (1-r)^2 * exp (-t) - (2*v*(1-r))*k t)
      (volume.restrict (Ioi 0)) := (hi.const_mul _).sub (hk.const_mul _)
  rw [integral_sub hsub (hg.const_mul _),
    integral_sub (hi.const_mul _) (hk.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_exp_neg_Ioi_zero,
    show (∫ t in Ioi (0:ℝ), G t) = kernel v-1/v from (kernel_second hv).2.1,
    show (∫ t in Ioi (0:ℝ), k t) = kernel v from rfl] at h
  rw [H]
  have he : v^2*(kernel v-1/v) = v^2*kernel v-v := by field_simp
  rw [he] at h
  linarith

theorem H_deriv (hv : 0 < v) :
    HasDerivAt H (((1+v)*H v-1)/v) v := by
  convert ((hasDerivAt_id' v).mul (kernel_deriv hv)).const_sub 1 using 1
  · rfl
  unfold H
  field_simp
  ring

theorem H_integral (hv : 0 < v) :
    H v = ∫ t in Ioi (0:ℝ), t * exp (-t)/(t+v) := by
  have hi : Integrable (fun t => exp (-t)/(t+v)) (volume.restrict (Ioi 0)) := kernel_integrable hv
  rw [H,kernel,← integral_exp_neg_Ioi_zero,← integral_const_mul,
    ← integral_sub (integrableOn_exp_neg_Ioi 0) (hi.const_mul _)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  field_simp
  ring

theorem H_bounds (hv : 0 < v) : 0 ≤ H v ∧ H v ≤ 1 := by
  constructor
  · rw [H_integral hv]
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    have : 0 < t := ht
    positivity
  · rw [H,sub_le_self_iff]
    apply mul_nonneg hv.le
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    have : 0 < t := ht
    positivity

end PateAllOrders.Radial

end
