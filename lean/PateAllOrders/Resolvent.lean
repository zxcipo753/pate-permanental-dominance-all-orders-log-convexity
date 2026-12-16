module

public import PateAllOrders.Multiplier

@[expose] public section

noncomputable section

namespace PateAllOrders.Resolvent

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open Real Set

def scale (s x : ℝ) := exp (-2*x)*x^(-2*s)

def green (s a x : ℝ) := exp (-2*(x-a))*(a/x)^(2*s)

variable {s a x : ℝ}

theorem scale_pos (s : ℝ) (hx : 0 < x) : 0 < scale s x := by unfold scale; positivity

theorem scale_deriv (s : ℝ) (hx : 0 < x) :
    HasDerivAt (scale s) (-2*(s+x)/x * scale s x) x := by
  have h := ((hasDerivAt_id' x).const_mul (-2:ℝ)).exp.mul
    ((hasDerivAt_id' x).rpow_const (p := -2*s) (Or.inl hx.ne'))
  convert h using 1
  · rfl
  simp only [scale,Real.rpow_sub_one hx.ne']
  field_simp
  ring

theorem green_ratio (s : ℝ) (ha : 0 < a) (hx : 0 < x) :
    green s a x = scale s x/scale s a := by
  rw [green,scale,scale,Real.div_rpow ha.le hx.le,show -2*(x-a) = -2*x-(-2*a) by ring,
    exp_sub,neg_mul 2 s,Real.rpow_neg hx.le,Real.rpow_neg ha.le]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem rectangle (hs : 0 < s) (ha : a ∈ Ioc (1/2:ℝ) 1) (hx : x ∈ Ioc (1:ℝ) 2) :
    exp (-4) * (4:ℝ)^(-2*s) ≤ green s a x := by
  have ha' : 0 < a := by linarith [ha.1]
  have hx' : 0 < x := by linarith [hx.1]
  rw [green,neg_mul,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4),← Real.inv_rpow (by norm_num : (0:ℝ) ≤ 4)]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact exp_le_exp.mpr (by linarith [hx.2,ha.1])
  exact rpow_le_rpow (by norm_num) ((le_div_iff₀ hx').mpr (by linarith [ha.1,hx.2]))
    (by positivity)

variable {B g r : ℝ → ℝ} {m : ℝ}

theorem decay (hs : 0 < s) (hb : ∀ x, 0 < x → |B x| ≤ m/x) :
    Tendsto (fun x => scale s x * B x) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => m/x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using! tendsto_inv_atTop_zero.const_mul m
  refine squeeze_zero_norm' ?_ ht
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have hp : 0 < x := by linarith
    have h1 : scale s x ≤ 1 := by
      unfold scale
      exact (mul_le_of_le_one_left (by positivity : 0 ≤ x ^ (-2*s))
        (exp_le_one_iff.mpr (by linarith))).trans
          (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith))
    rw [norm_mul,Real.norm_of_nonneg (scale_pos s hp).le,Real.norm_eq_abs]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) h1) (hb x hp)

theorem integrated_equation (hs : 0 < s) (hb : ∀ x, 0 < x → |B x| ≤ m/x)
    (hd : ∀ x, 0 < x → HasDerivAt B (2*(s+x)/x*B x - (g x+r x)) x)
    (hg : ∀ x, 0 < x → 0 ≤ g x) (hr : ∀ x, 0 < x → 0 ≤ r x) (ha : 0 < a) :
    IntegrableOn (fun x => green s a x * (g x+r x)) (Ioi a) ∧
    (∫ x in Ioi a, green s a x * (g x+r x)) = B a := by
  let F (x : ℝ) := scale s x * B x
  let P (x : ℝ) := -(scale s x * (g x+r x))
  have hf (x : ℝ) (hx : x ∈ Ici a) : HasDerivAt F (P x) x := by
    have h := ha.trans_le hx
    convert (scale_deriv s h).mul (hd x h) using 1
    unfold P
    ring
  have hn (x : ℝ) (hx : x ∈ Ioi a) : P x ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg (scale_pos _ (ha.trans hx)).le
      (add_nonneg (hg x (ha.trans hx)) (hr x (ha.trans hx))))
  have hi := integrableOn_Ioi_deriv_of_nonpos' hf hn (decay hs hb)
  have he := integral_Ioi_of_hasDerivAt_of_nonpos' hf hn (decay hs hb)
  have he' : (fun x => green s a x * (g x+r x)) =ᵐ[volume.restrict (Ioi a)]
      fun x => -P x/scale s a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [green_ratio s ha (ha.trans hx)]
    unfold P
    ring
  refine ⟨(hi.neg.div_const _).congr he'.symm,?_⟩
  rw [integral_congr_ae he',integral_div,integral_neg,he,zero_sub,neg_neg]
  exact mul_div_cancel_left₀ (B a) (scale_pos s ha).ne'

theorem green_bound (hs : 0 < s) (hb : ∀ x, 0 < x → |B x| ≤ m/x)
    (hd : ∀ x, 0 < x → HasDerivAt B (2*(s+x)/x*B x - (g x+r x)) x)
    (hg : ∀ x, 0 < x → 0 ≤ g x) (hr : ∀ x, 0 < x → 0 ≤ r x)
    (hc : ContinuousOn g (Ioi 0)) (ha : 0 < a) :
    IntegrableOn (fun x => green s a x * g x) (Ioi a) ∧
    0 ≤ (∫ x in Ioi a, green s a x * g x) ∧
    (∫ x in Ioi a, green s a x * g x) ≤ B a := by
  obtain ⟨hi,he⟩ := integrated_equation hs hb hd hg hr ha
  have hp (x : ℝ) (hx : x ∈ Ioi a) : 0 ≤ green s a x := by
    have hx' := ha.trans hx
    unfold green
    positivity
  have hm : ContinuousOn (fun x => green s a x * g x) (Ioi a) := by
    refine ContinuousOn.mul ?_ (hc.mono (Ioi_subset_Ioi ha.le))
    intro x hx
    have hx' := ha.trans hx
    unfold green
    exact (show ContinuousAt (fun y => exp (-2*(y-a)) * (a/y)^(2*s)) x by
      fun_prop (disch := positivity)).continuousWithinAt
  have hl (x : ℝ) (hx : x ∈ Ioi a) : green s a x * g x ≤ green s a x * (g x+r x) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hr x (ha.trans hx))) (hp _ hx)
  have hz (x : ℝ) (hx : x ∈ Ioi a) : 0 ≤ green s a x * g x :=
    mul_nonneg (hp _ hx) (hg _ (ha.trans hx))
  have hi' : IntegrableOn (fun x => green s a x * g x) (Ioi a) := by
    apply Integrable.mono' hi (hm.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (hz x hx)]
    exact hl x hx
  exact ⟨hi',setIntegral_nonneg measurableSet_Ioi hz,
    (setIntegral_mono_on hi' hi measurableSet_Ioi hl).trans_eq he⟩

theorem slope_factor (hs : 0 < s) (hb : ∀ x, 0 < x → |B x| ≤ m/x)
    (hd : ∀ x, 0 < x → HasDerivAt B (2*(s+x)/x*B x - (g x+r x)) x)
    (hg : ∀ x, 0 < x → 0 ≤ g x) (hr : ∀ x, 0 < x → 0 ≤ r x)
    (hc : ContinuousOn g (Ioi 0)) (hi : IntegrableOn B (Ioi (0:ℝ))) :
    1/2 * exp (-4) * (4:ℝ)^(-2*s) * (∫ x in (1:ℝ)..2, g x) ≤
      ∫ a in Ioi (0:ℝ), B a := by
  let c := exp (-4) * (4:ℝ)^(-2*s)
  let d := c * ∫ x in (1:ℝ)..2, g x
  have hsub : Ioc (1/2:ℝ) 1 ⊆ Ioi 0 := fun a ha => lt_trans (by norm_num) ha.1
  have hj : IntegrableOn g (Ioc (1:ℝ) 2) :=
    ((hc.mono (show Icc (1:ℝ) 2 ⊆ Ioi 0 from fun _ h =>
      lt_of_lt_of_le zero_lt_one h.1)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hB : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    obtain ⟨_,h₁,h₂⟩ := green_bound hs hb hd hg hr hc hx
    exact h₁.trans h₂
  have hl (a : ℝ) (ha : a ∈ Ioc (1/2:ℝ) 1) : d ≤ B a := by
    have ha' : 0 < a := hsub ha
    have hsub' : Ioc (1:ℝ) 2 ⊆ Ioi a := fun _ h => lt_of_le_of_lt ha.2 h.1
    obtain ⟨hi',_,h₂⟩ := green_bound hs hb hd hg hr hc ha'
    have hn : 0 ≤ᵐ[volume.restrict (Ioi a)] (fun x => green s a x * g x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' := ha'.trans hx
      exact mul_nonneg (by unfold green; positivity) (hg x hx')
    refine le_trans ?_ ((setIntegral_mono_set hi' hn (Eventually.of_forall hsub')).trans h₂)
    unfold d
    rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),← integral_const_mul]
    exact setIntegral_mono_on (hj.const_mul c) (hi'.mono_set hsub') measurableSet_Ioc
      (fun x hx => mul_le_mul_of_nonneg_right (rectangle hs ha hx) (hg _ (ha'.trans (hsub' hx))))
  have h := (setIntegral_mono_on (f := fun _ => d) (integrableOn_const (by simp))
    (hi.mono_set hsub) measurableSet_Ioc hl).trans
      (setIntegral_mono_set hi hB (Eventually.of_forall hsub))
  rw [setIntegral_const,Real.volume_real_Ioc_of_le (by norm_num : (1/2:ℝ) ≤ 1),smul_eq_mul] at h
  unfold d c at h
  linarith

end PateAllOrders.Resolvent

end
