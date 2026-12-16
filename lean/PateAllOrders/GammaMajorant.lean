module

public import PateAllOrders.GammaFlux

@[expose] public section

noncomputable section

namespace PateAllOrders.Stoch

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set Real
variable {s x u D : ℝ} {f : ℝ → ℝ}

theorem near_origin (hs : 0 < s) (hf : BoundedTest f D) (hu : 0 < u) (hl : u ≤ 1) :
    ‖flux s f u‖ ≤ (D+D)*exp 1*w s u := by
  rw [flux,norm_neg,intervalIntegral.integral_of_le hu.le]
  let C := D+D
  have hp : 0 ≤ C := add_nonneg hf.nonneg hf.nonneg
  have h : ∀ᵐ x ∂volume.restrict (Ioc 0 u), ‖source s f x‖ ≤ C*exp 1*w s u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    refine (source_bound hs hf hx.1).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp
    unfold w
    rw [mul_left_comm (exp 1),← exp_add]
    exact mul_le_mul (Real.rpow_le_rpow hx.1.le hx.2 hs.le)
      (exp_le_exp.mpr (by linarith [hx.1])) (exp_pos _).le (by positivity)
  refine (norm_integral_le_of_norm_le (integrable_const _) h).trans ?_
  rw [integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hu.le,
    smul_eq_mul]
  exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg hp (exp_pos _).le) (w_pos hu s).le) hl

theorem shift_bound (hs : 0 < s) (hu : 1 ≤ u) (hx : u < x) :
    w s x ≤ exp 1*w s u*w s (x+(1-u)) := by
  have h : 0 < u := by linarith
  have ht : 0 < x+(1-u) := by linarith
  have he : exp (-x) = exp 1 * exp (-u) * exp (-(x+(1-u))) := by
    rw [← exp_add,← exp_add]
    ring_nf
  have hp := Real.rpow_le_rpow (by linarith : 0 ≤ x)
    (by nlinarith : x ≤ u*(x+(1-u))) hs.le
  rw [Real.mul_rpow h.le ht.le] at hp
  unfold w
  refine (mul_le_mul_of_nonneg_right hp (exp_pos (-x)).le).trans_eq ?_
  rw [he]
  ring

theorem far_origin (hs : 0 < s) (hf : BoundedTest f D) (hl : 1 ≤ u) :
    ‖flux s f u‖ ≤ (D+D)*exp 1*Gamma (1+s)*w s u := by
  have hu : 0 < u := by linarith
  let C := D+D
  have hp : 0 ≤ C := add_nonneg hf.nonneg hf.nonneg
  let F (x : ℝ) := x+(1-u)
  have he : F ⁻¹' Ioi 1 = Ioi u := by
    ext x
    simp only [Set.mem_preimage,Set.mem_Ioi,F]
    constructor <;> intro h <;> linarith
  have hm : MeasurePreserving F volume volume := measurePreserving_add_right volume (1-u)
  have hemb : MeasurableEmbedding F :=
    (Homeomorph.addRight (1-u)).isClosedEmbedding.measurableEmbedding
  have hi := (hm.integrableOn_comp_preimage hemb).mpr
    ((w_int hs).mono_set (Ioi_subset_Ioi zero_le_one))
  have ht := hm.setIntegral_preimage_emb hemb (w s) (Ioi 1)
  rw [he] at hi ht
  rw [upper_flux hs hf hu]
  refine (norm_integral_le_of_norm_le (hi.const_mul (C*exp 1*w s u)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    refine (source_bound hs hf (hu.trans hx)).trans ?_
    simpa only [Function.comp_apply,F,mul_assoc] using
      mul_le_mul_of_nonneg_left (shift_bound hs hl hx) hp
  rw [integral_const_mul,show (∫ x in Ioi u, (w s ∘ F) x) = _ from ht]
  have ht' := setIntegral_mono_set (w_int hs)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => (w_pos hx s).le)
    (Eventually.of_forall (show Ioi (1:ℝ) ⊆ Ioi 0 from Ioi_subset_Ioi zero_le_one))
  rw [mass hs] at ht'
  rw [mul_right_comm _ (Gamma (1+s))]
  exact mul_le_mul_of_nonneg_left ht' (mul_nonneg (mul_nonneg hp (exp_pos _).le) (w_pos hu s).le)

-- This majorant is uniform in the input with a prescribed bound D.
def uniform (s D : ℝ) :=
  max ((D+D)*exp 1) ((D+D)*exp 1*Gamma (1+s))

theorem sol_bound (hs : 0 < s) (hf : BoundedTest f D) :
    ∀ x, 0 < x → ‖sol s f x‖ ≤ uniform s D := by
  intro x hx
  unfold uniform
  rw [sol_eq hx,norm_div,Real.norm_of_nonneg (w_pos hx s).le,div_le_iff₀ (w_pos hx s)]
  rcases le_total x 1 with h | h
  · exact (near_origin hs hf hx h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (w_pos hx _).le)
  exact (far_origin hs hf h).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (w_pos hx _).le)

end PateAllOrders.Stoch

end
