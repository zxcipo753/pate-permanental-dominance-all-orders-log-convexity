module

public import PateAllOrders.BetaCalculus

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set Real
variable {s u v y : ℝ}

def flux (s u y : ℝ) := -((1-y)^(s+1) * H (u*y))
def fluxD (s u y : ℝ) :=
  u*(powWeight s y * kernel (u*y)) - (u-s-1)*(powWeight s y * H (u*y)) -
    bw s u y / s

theorem flux_deriv (hs : 0 < s) (hu : 0 < u) (hy : y ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (flux s u) (fluxD s u y) y := by
  have hx := sub_pos.mpr hy.2
  have h := ((hasDerivAt_id' y).const_sub 1).rpow_const (p := s+1) (Or.inl hx.ne')
  have hy' := hy.1
  have hh := (H_deriv (mul_pos hu hy')).comp y ((hasDerivAt_id' y).const_mul u)
  convert (h.mul hh).neg using 1
  · rfl
  unfold fluxD bw weight powWeight H
  simp only [Function.comp_apply,add_sub_cancel_right,Real.rpow_add_one hx.ne']
  field_simp
  ring

theorem H_zero (hu : 0 < u) :
    Tendsto (fun y => H (u*y)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hc : ContinuousAt (fun y => minorant (u*y)) 0 := by
    unfold minorant
    apply ContinuousAt.inv₀
    · fun_prop
    simp
  have hl : Tendsto (fun y => minorant (u*y)) (𝓝[>] 0) (𝓝 1) := by
    simpa [minorant] using! (hc.continuousWithinAt (s := Ioi 0)).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (H_minorant (mul_pos hu hy)).le
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (H_bounds (mul_pos hu hy)).2

theorem flux_zero (hs : 0 < s) (hu : 0 < u) :
    Tendsto (flux s u) (𝓝[>] 0) (𝓝 (-1)) := by
  have hc : Continuous (fun y : ℝ => (1-y)^(s+1)) :=
    (continuous_const.sub continuous_id').rpow_const (fun _ => Or.inr (by positivity))
  have hl := ((hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.mul (H_zero hu)).neg
  simpa only [sub_zero,one_rpow,one_mul,flux] using! hl

theorem flux_one (hs : 0 < s) (hu : 0 < u) :
    Tendsto (flux s u) (𝓝[<] 1) (𝓝 0) := by
  have hc : ContinuousAt (flux s u) 1 :=
    (((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by positivity : 0 ≤ s+1))).mul
      ((H_deriv (mul_pos hu zero_lt_one)).continuousAt.comp
        (continuousAt_const.mul continuousAt_id))).neg
  simpa only [flux,sub_self,zero_rpow (by positivity : s+1 ≠ 0),zero_mul,neg_zero]
    using! (hc.continuousWithinAt (s := Iio 1)).tendsto

theorem flux_mass (hs : 0 < s) (hu : 0 < u) :
    u*beta s u - (u-s-1)*ell s u - bval s u/s = 1 := by
  have h1 := ((powBound hs).intK hu).const_mul u
  have h2 := ((powBound hs).intH hu).const_mul (u-s-1)
  have h3 := (bw_integrable hs hu).div_const s
  have hi : Integrable (fluxD s u) unitMeasure := (h1.sub h2).sub h3
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun _ hy => flux_deriv hs hu hy)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hi)
    (flux_zero hs hu) (flux_one hs hu)
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at he
  change (∫ y, fluxD s u y ∂unitMeasure) = _ at he
  unfold fluxD at he
  have h12 : Integrable (fun y => u*(powWeight s y * kernel (u*y)) -
      (u-s-1)*(powWeight s y*H (u*y))) unitMeasure := h1.sub h2
  rw [integral_sub h12 h3,integral_sub h1 h2,integral_div,integral_const_mul,
    integral_const_mul,zero_sub,neg_neg] at he
  exact he

end PateAllOrders.Radial

end
