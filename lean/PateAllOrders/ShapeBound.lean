module

public import PateAllOrders.ShapeGap

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set Real
variable {s u v y : ℝ}

theorem shapePrimitive_cont (hs : 0 < s) (hu : 0 < u) :
    ContinuousOn (shapePrimitive s u) (Icc (0:ℝ) 1) := by
  have hh : ContinuousOn (fun t => H (u*t)) (Icc (0:ℝ) 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with he|hp
    · subst t
      refine (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Set.Icc_subset_Ici_self
      simpa only [ContinuousWithinAt,H,mul_zero,zero_mul,sub_zero] using! H_zero hu
    exact ((H_deriv (mul_pos hu hp)).continuousAt.comp (f := fun t => u*t) (x := t)
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hw : Continuous (powWeight s) := (continuous_const.sub continuous_id').rpow_const
    (fun _ => Or.inr hs.le)
  exact ((continuousOn_const.mul hw.continuousOn).mul (continuousOn_const.sub
    continuousOn_id)).mul (continuousOn_const.sub hh)

theorem gap_integral (hs : 0 < s) (hu : 0 < u) :
    Integrable (shapeGap s u) unitMeasure ∧
    (∫ y, shapeGap s u y ∂unitMeasure) =
      s*u*(beta s u-ell s u-s*shape s u)-(rho s-aval s u+bval s u)/2 := by
  have hk := (powBound hs).intK hu
  have hh := (powBound hs).intH hu
  have hl := ((logBound hs).intK hu).const_mul s
  have h1 := (((hk.sub hh).sub hl).const_mul (s*u))
  have hw := weight_integrable hs
  have ha := aw_integrable hs hu
  have hb := bw_integrable hs hu
  have h2 := ((hw.sub ha).add hb).div_const (2:ℝ)
  refine ⟨h1.sub h2,?_⟩
  simp only [Pi.sub_apply,Pi.add_apply] at h1 h2
  unfold shapeGap
  rw [integral_sub h1 h2,integral_const_mul,integral_sub (by exact hk.sub hh) hl,integral_sub hk hh,
    integral_const_mul,integral_div,integral_add (by exact hw.sub ha) hb,integral_sub hw ha,weight_mass hs]
  rfl

theorem shape_bound (hs : 0 < s) (hu : 0 < u) :
    (rho s-aval s u+bval s u)/2 ≤ s*u*(beta s u-ell s u-s*shape s u) := by
  obtain ⟨hi,he⟩ := gap_integral hs hu
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le zero_le_one
    (shapePrimitive_cont hs hu) (g' := fun t => shapeGap s u t-slack s u t)
    (fun _ ht => (shapePrimitive_deriv hu ht).hasDerivWithinAt)
    (φ := shapeGap s u) (by rw [integrableOn_Icc_iff_integrableOn_Ioo]; exact hi)
    (fun _ ht => sub_le_self _ (slack_pos hu ht))
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,he] at h
  simp only [shapePrimitive,powWeight,sub_self,zero_rpow hs.ne',mul_zero,zero_mul,H,
    sub_zero] at h
  linarith

end PateAllOrders.Radial

end
