module

public import PateAllOrders.BetaODE

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set Real
variable {s u v y : ℝ}

theorem log_gap (hy : y ∈ Ioo (0:ℝ) 1) :
    0 ≤ y + (1-y)*log (1-y) - y^2/2 := by
  let f (t : ℝ) := t+(1-t)*log (1-t)-t^2/2
  have hd (t : ℝ) (ht : t < 1) : HasDerivAt f (-log (1-t)-t) t := by
    have hx := sub_pos.mpr ht
    have h := (hasDerivAt_id' t).const_sub 1
    convert ((hasDerivAt_id' t).add (h.mul (h.log hx.ne'))).sub
      (((hasDerivAt_id' t).pow 2).div_const 2) using 1
    norm_num
    field_simp
    ring
  have hf : DifferentiableOn ℝ f (Iio 1) :=
    fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  have hm : MonotoneOn f (Iio 1) :=
    monotoneOn_of_deriv_nonneg (convex_Iio _) hf.continuousOn (hf.mono interior_subset)
      fun t ht => by
        have h := mem_Iio.mp (interior_subset ht)
        rw [(hd t h).deriv]
        linarith [log_le_sub_one_of_pos (sub_pos.mpr h)]
  simpa [f] using hm (show (0:ℝ) ∈ Set.Iio 1 from zero_lt_one) hy.2 hy.1.le

def shapeGap (s u y : ℝ) :=
  s*u*((powWeight s y*kernel (u*y)-powWeight s y*H (u*y)) -
    s*(logWeight s y*kernel (u*y))) - (weight s y-aw s u y+bw s u y)/2

def shapePrimitive (s u y : ℝ) := (s/2)*powWeight s y*(2-y)*(1-H (u*y))

def slack (s u y : ℝ) :=
  s^2*u*powWeight s y*kernel (u*y)/(1-y)*(y+(1-y)*log (1-y)-y^2/2)

theorem slack_pos (hu : 0 < u) (hy : y ∈ Ioo (0:ℝ) 1) : 0 ≤ slack s u y := by
  have hp := sub_pos.mpr hy.2
  have hk := kernel_pos (mul_pos hu hy.1)
  unfold slack powWeight
  exact mul_nonneg (by positivity) (log_gap hy)

theorem shapePrimitive_deriv (hu : 0 < u) (hy : y ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (shapePrimitive s u) (shapeGap s u y - slack s u y) y := by
  have h0 := hy.1
  have hp := sub_pos.mpr hy.2
  have hw := ((hasDerivAt_id' y).const_sub 1).rpow_const (p := s) (Or.inl hp.ne')
  have hh := (H_deriv (mul_pos hu h0)).comp y ((hasDerivAt_id' y).const_mul u)
  convert (((hw.const_mul (s/2)).mul ((hasDerivAt_id' y).const_sub 2)).mul
    (hh.const_sub 1)) using 1
  · rfl
  simp only [Function.comp_apply,Pi.mul_apply,shapeGap,slack,aw,bw,weight,powWeight,logWeight,H,
    Real.rpow_sub_one hp.ne']
  field_simp
  ring

end PateAllOrders.Radial

end
