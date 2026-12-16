module

public import PateAllOrders.CostLimit

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set Real
variable {s u v y : ℝ}

def profit (s u : ℝ) := (u*beta s u)*(1-aval s u)
def bonus (s u : ℝ) :=
  s*profit s u - s^2*(u*shape s u) - fee s u - s^2*kappa s

theorem beta_recurrence (hs : 0 < s) (hu : 0 < u) :
    s*u*beta s u = s+(u-s-1)*aval s u+bval s u := by
  have h := flux_mass hs hu
  rw [ell_eq]
  field_simp at h
  linarith

theorem gamma_gap (hs : 0 < s) (hu : 0 < u) :
    aval s u ^ 2 - (1-aval s u)*bval s u + s*u*(beta s u-ell s u-s*shape s u) =
      (1-aval s u)*(s-aval s u)+aval s u*bval s u - s^2*u*shape s u := by
  let l' := -bval s u/(s*u)
  have hb : bval s u = -(s*u*l') := by unfold l'; field_simp
  have he : u*beta s u = 1+(u-s-1)*ell s u-u*l' := by
    unfold l'
    have h := flux_mass hs hu
    field_simp at h ⊢
    linarith
  rw [← cancel_gamma (ell_eq s u) hb he (rfl : beta s u-ell s u-s*shape s u = _)]
  linear_combination (1-aval s u)* (ell_eq s u) - aval s u*hb

-- After the Gamma terms cancel, the remaining pointwise margin pays
-- both the shape variation and the multiplier cost. Its strict sign
-- is preserved when the radial sign theorem is applied at a factor
-- with a nonorthogonal partner.
theorem bonus_pos (hs : 0 < s) (hu : 0 < u) : 0 < bonus s u := by
  obtain ⟨ha,hb,_,hr⟩ := abc_pos hs hu
  have h := cval_lower hs hu
  rw [cval_eq hs hu] at h
  have hm := strict_margin hs hu ha hr hb (ab_order hs hu).2.1 (aval_threshold hs hu) h
  unfold bonus
  rw [sub_pos]
  refine hm.trans_le ?_
  unfold margin fee cost baseCost baseD hinge profit
  linear_combination (shape_bound hs hu) + (cap_correction hs hu) +
    -(1-aval s u) * (beta_recurrence hs hu) + (gamma_gap hs hu)

theorem bonus_meas (s : ℝ) : Measurable (bonus s) := by
  have ha := aval_meas s
  have hb := beta_meas s
  have hc := shape_meas s
  have hd := fee_meas s
  unfold bonus profit
  fun_prop

end PateAllOrders.Radial

end
