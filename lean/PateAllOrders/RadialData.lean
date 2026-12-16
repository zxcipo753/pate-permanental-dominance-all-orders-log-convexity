module

public import PateAllOrders.ShapeBound
public import PateAllOrders.IntegratedBounds
public import PateAllOrders.Multiplier

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set Real
variable {s u v y : ℝ}

theorem kernel_meas : Measurable kernel := by
  have hm : Measurable (fun p : ℝ × ℝ => exp (-p.2)/(p.2+p.1)) := by fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable

theorem H_meas : Measurable H := measurable_const.sub (measurable_id.mul kernel_meas)

theorem transK_meas {w : ℝ → ℝ} (hw : Measurable w) : Measurable (transK w) := by
  have hm : Measurable (fun p : ℝ × ℝ => w p.2 * kernel (p.1*p.2)) :=
    (hw.comp measurable_snd).mul (kernel_meas.comp (measurable_fst.mul measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := unitMeasure)).measurable

theorem beta_meas (s : ℝ) : Measurable (beta s) :=
  transK_meas (by unfold powWeight; fun_prop)

theorem shape_meas (s : ℝ) : Measurable (shape s) :=
  transK_meas (by unfold logWeight; fun_prop)

theorem ell_meas (s : ℝ) : Measurable (ell s) := by
  have hm : Measurable (fun p : ℝ × ℝ => powWeight s p.2 * H (p.1*p.2)) :=
    (by unfold powWeight; fun_prop : Measurable (fun p : ℝ × ℝ => powWeight s p.2)).mul
      (H_meas.comp (measurable_fst.mul measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := unitMeasure)).measurable

theorem aval_meas (s : ℝ) : Measurable (aval s) := by
  simp_rw [show aval s = fun x => s*ell s x from funext (ell_eq s)]
  exact measurable_const.mul (ell_meas s)

theorem bval_meas (s : ℝ) : Measurable (bval s) := by
  have hh := H_meas
  have hm : Measurable (fun p : ℝ × ℝ => bw s p.1 p.2) := by unfold bw weight; fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := unitMeasure)).measurable

theorem ab_order (hs : 0 < s) (hu : 0 < u) :
    0 < bval s u ∧ bval s u < aval s u ∧ aval s u < 1 := by
  obtain ⟨ha,hb,_,hr⟩ := abc_pos hs hu
  have hl := div_pos ha (rho_pos hs)
  exact ⟨hb,(bval_tangent hs hu).trans_lt
    (mul_lt_of_lt_one_right ha (sub_lt_self 1 hl)),hr.trans (rho_lt hs)⟩

theorem ell_bound (hs : 0 < s) (hu : 0 < u) : 0 < ell s u ∧ ell s u ≤ 1 := by
  have ha := (abc_pos hs hu).1
  rw [ell_eq] at ha
  exact ⟨pos_of_mul_pos_right ha hs.le,(le_abs_self _).trans ((powBound hs).boundH hu)⟩

theorem aval_smooth (hs : 0 < s) (hu : 0 < u) : ContDiffAt ℝ 2 (aval s) u := by
  rw [show aval s = fun x => s*ell s x from funext (ell_eq s)]
  exact contDiffAt_const.mul (ell_smooth_two hs hu)

theorem bval_cont (hs : 0 < s) (hu : 0 < u) : ContinuousAt (bval s) u := by
  have hb := (beta_deriv hs hu).continuousAt
  have hl := (ell_deriv hs hu).continuousAt
  have hc : ContinuousAt (fun x => s*(x*beta s x-(x-s-1)*ell s x-1)) u := by fun_prop
  refine hc.congr ?_
  filter_upwards [lt_mem_nhds hu] with x hx
  have h := flux_mass hs hx
  field_simp at h
  linarith

end PateAllOrders.Radial

end
