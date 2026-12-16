module

public import PateAllOrders.RadialData

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set Real
variable {s u v y : ℝ}

def hinge (x : ℝ) := (max x 0)^2

theorem hinge_deriv (x : ℝ) : HasDerivAt hinge (2*max x 0) x := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [max_eq_right hx.le,mul_zero]
    refine (hasDerivAt_const x 0).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with t ht
    simp [hinge,max_eq_right ht.le]
  · subst x
    have hl : HasDerivWithinAt hinge 0 (Iic 0) 0 :=
      (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
        (fun t ht => by simp [hinge,max_eq_right (mem_Iic.mp ht)]) (by simp [hinge])
    have h : HasDerivAt (fun t : ℝ => t^2) 0 0 := by
      simpa using! (hasDerivAt_id' (0:ℝ)).pow 2
    have hr : HasDerivWithinAt hinge 0 (Ici 0) 0 :=
      h.hasDerivWithinAt.congr (fun t ht => by simp [hinge,max_eq_left (mem_Ici.mp ht)])
        (by simp [hinge])
    simpa using (hl.union hr).hasDerivAt (by rw [Set.Iic_union_Ici]; exact univ_mem)
  rw [max_eq_left hx.le]
  have h : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by simpa using! (hasDerivAt_id' x).pow 2
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with t ht
  simp [hinge,max_eq_left ht.le]

def baseCost (s u : ℝ) := aval s u*(1-aval s u)+hinge (aval s u-1/2)
def baseD (s u : ℝ) := -bval s u*(1-2*aval s u+2*max (aval s u-1/2) 0)
def cost (s u : ℝ) := baseCost s u + eta s u

theorem base_deriv (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (baseCost s) (baseD s u/u) u := by
  have ha := aval_deriv hs hu
  convert (ha.mul (ha.const_sub 1)).add
    ((hinge_deriv _).comp u (ha.sub_const (1/2))) using 1
  · rfl
  unfold baseD
  ring

theorem base_smooth (hs : 0 < s) (hu : 0 < u) : ContDiffAt ℝ 1 (baseCost s) u :=
  smooth_one (g := fun t => baseD s t/t) (fun _ ht => base_deriv hs ht)
    (fun t ht => by
      have hb := bval_cont hs ht
      have ha := (aval_deriv hs ht).continuousAt
      have hn := ht.ne'
      unfold baseD
      fun_prop) hu

theorem base_bounds (hs : 0 < s) (hu : 0 < u) :
    |baseCost s u| ≤ 2 ∧ |baseD s u| ≤ 5 := by
  obtain ⟨hb,hba,ha⟩ := ab_order hs hu
  have h0 := hb.trans hba
  have h1 : 0 ≤ max (aval s u-1/2) 0 := le_max_right _ _
  have h2 : max (aval s u-1/2) 0 ≤ 1 := max_le (by linarith) zero_le_one
  constructor
  · unfold baseCost hinge
    rw [abs_le]
    constructor <;> nlinarith
  rw [baseD,abs_mul,abs_neg,abs_of_pos hb]
  have hl : |1-2*aval s u+2*max (aval s u-1/2) 0| ≤ 5 :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  exact (mul_le_of_le_one_left (abs_nonneg _) (hba.trans ha).le).trans hl

theorem cost_meas (s : ℝ) : Measurable (cost s) := by
  have hm := aval_meas s
  unfold cost baseCost hinge eta
  fun_prop

end PateAllOrders.Radial

end
