module

public import PateAllOrders.GammaKernel

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open Set Real

variable {v : ℝ}

theorem barrier {f : ℝ → ℝ}
    (hb : ∀ x, 0 < x → -1 ≤ f x)
    (hd : ∀ x, 0 < x → ∃ p, HasDerivAt f p x ∧ x*p < (1+x)*f x)
    (hv : 0 < v) : 0 < f v := by
  let g (x : ℝ) := exp (-x) * f x / x
  have hg (x : ℝ) (hx : 0 < x) : ∃ q, HasDerivAt g q x ∧ q < 0 := by
    obtain ⟨p,hp,h⟩ := hd x hx
    refine ⟨_,(((hasDerivAt_id' x).neg.exp.mul hp).div (hasDerivAt_id' x) hx.ne'),?_⟩
    simp only [Pi.neg_apply,Pi.mul_apply]
    apply div_neg_of_neg_of_pos _ (by positivity)
    linear_combination (exp (-x)) * h
  have ha : StrictAntiOn g (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi _) (fun x hx =>
      (hg x hx).choose_spec.1.continuousAt.continuousWithinAt) ?_
    rw [isOpen_Ioi.interior_eq]
    intro x hx
    obtain ⟨q,hq,h⟩ := hg x hx
    rwa [hq.deriv]
  have hlim : Tendsto (fun x => -(exp (-x))/x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,neg_zero,mul_zero] using!
      tendsto_exp_neg_atTop_nhds_zero.neg.mul tendsto_inv_atTop_zero
  have h1 : 0 ≤ g (v+1) := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (v+1)] with x hx
    have hx' : 0 < x := by linarith
    refine le_trans ?_ (ha.antitoneOn (by exact show 0 < v+1 by positivity) hx' hx.le)
    have hhb := mul_le_mul_of_nonneg_left (hb x hx') (exp_pos (-x)).le
    rw [mul_neg_one] at hhb
    exact div_le_div_of_nonneg_right hhb hx'.le
  have h2 := h1.trans_lt (ha (show v ∈ Ioi (0:ℝ) from hv)
    (show v+1 ∈ Ioi (0:ℝ) from show 0 < v+1 by positivity) (by linarith))
  unfold g at h2
  rw [lt_div_iff₀ hv,zero_mul] at h2
  exact pos_of_mul_pos_right h2 (exp_pos _).le

theorem H_below (hv : 0 < v) : H v < (1+v)⁻¹ := by
  refine sub_pos.mp (barrier (f := fun x => (1+x)⁻¹-H x) ?_ ?_ hv)
  · intro x hx
    linarith [(H_bounds hx).2,show 0 < (1+x)⁻¹ by positivity]
  intro x hx
  have hn : 1+x ≠ 0 := by positivity
  refine ⟨_,(((hasDerivAt_id' x).const_add 1).inv hn).sub (H_deriv hx),?_⟩
  field_simp
  nlinarith

theorem H_above (hv : 0 < v) : (2+v)⁻¹ < H v := by
  refine sub_pos.mp (barrier (f := fun x => H x-(2+x)⁻¹) ?_ ?_ hv)
  · intro x hx
    have hh : (2+x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith [(H_bounds hx).1]
  intro x hx
  have hn : 2+x ≠ 0 := by positivity
  refine ⟨_,(H_deriv hx).sub (((hasDerivAt_id' x).const_add 2).inv hn),?_⟩
  field_simp
  linarith

def lam := Real.sqrt (2/7)
def minorant (v : ℝ) := (1+v+lam*Real.sqrt v)⁻¹

theorem lam_pos : 0 < lam := by unfold lam; positivity
theorem lam_sq : lam^2 = 2/7 := Real.sq_sqrt (by norm_num)

theorem quad_pos (t : ℝ) : 0 < lam/2+(lam^2-1)*t+lam*t^2 := by
  apply pos_of_mul_pos_right (a := 4*lam) _ (by linarith [lam_pos])
  rw [show 4*lam*(lam/2+(lam^2-1)*t+lam*t^2) =
    (2*lam*t+(lam^2-1))^2 + (2*lam^2-(lam^2-1)^2) by ring]
  have he : 2*lam^2-(lam^2-1)^2 = 3/49 := by rw [lam_sq]; norm_num
  rw [he]
  positivity

theorem minorant_deriv (hv : 0 < v) :
    ∃ p, HasDerivAt minorant p v ∧ (1+v)*minorant v - 1 < v*p := by
  have hl := lam_pos
  have ht : 0 < Real.sqrt v := by positivity
  have he : 1+v+lam*Real.sqrt v ≠ 0 := by positivity
  refine ⟨_,(((hasDerivAt_id' v).const_add 1).add
    (((hasDerivAt_id' v).sqrt hv.ne').const_mul lam)).inv he,?_⟩
  simp only [minorant,Pi.add_apply]
  have hq := quad_pos (Real.sqrt v)
  generalize ht' : Real.sqrt v = t at *
  have ht2 : t^2 = v := ht' ▸ Real.sq_sqrt hv.le
  subst v
  field_simp
  nlinarith [mul_pos (sq_pos_of_pos ht) hq]

theorem H_minorant (hv : 0 < v) : minorant v < H v := by
  refine sub_pos.mp (barrier (f := fun x => H x - minorant x) ?_ ?_ hv)
  · intro x hx
    have hl := lam_pos
    have hh : minorant x ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [show 0 < lam*Real.sqrt x by positivity])
    linarith [(H_bounds hx).1]
  intro x hx
  obtain ⟨p,hp,h⟩ := minorant_deriv hx
  refine ⟨_,(H_deriv hx).sub hp,?_⟩
  rw [mul_sub,mul_div_cancel₀ _ hx.ne']
  linarith

theorem derivative_bounds (hv : 0 < v) :
    0 < H v ∧ H v < 1 ∧ -v*deriv H v = 1-(1+v)*H v ∧
    0 < -v*deriv H v ∧ -v*deriv H v ≤ H v ∧
    -v*deriv H v ≤ lam*Real.sqrt v*H v := by
  have hb := H_below hv
  have ha := H_above hv
  have h1 : (1+v)*H v < 1 := by
    rw [mul_comm,← lt_div_iff₀ (by positivity : 0 < 1+v),one_div]
    exact hb
  have h2 : 1 < (2+v)*H v := by
    rw [mul_comm,← div_lt_iff₀ (by positivity : 0 < 2+v),one_div]
    exact ha
  have hl := lam_pos
  have h3 : 1 < (1+v+lam*Real.sqrt v)*H v := by
    rw [mul_comm,← div_lt_iff₀ (by positivity : 0 < 1+v+lam*Real.sqrt v),one_div]
    exact H_minorant hv
  have he : -v*deriv H v = 1-(1+v)*H v := by
    rw [(H_deriv hv).deriv,neg_mul,mul_div_cancel₀ _ hv.ne']
    ring
  have hp : 0 < H v := lt_trans (by positivity) ha
  rw [he]
  exact ⟨hp,by nlinarith,rfl,by linarith,by linarith,by linarith⟩

end PateAllOrders.Radial

end
