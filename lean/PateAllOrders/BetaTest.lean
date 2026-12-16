module

public import PateAllOrders.TiltRadial
public import PateAllOrders.BetaCalculus

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) [Nonempty I]

open Radial Real

theorem log_L2 [Nonempty E] (i : I) :
    MemLp (fun z => log (P.u i z)) 2 P.μ := by
  have hi := ((P.L2_X i).norm.add (P.L2_inv i).norm).const_mul (2:ℝ)
  refine hi.mono (by apply Measurable.aestronglyMeasurable; unfold u X herm dotProduct; fun_prop) ?_
  filter_upwards [P.ae] with z hz
  have hx := norm_pos_iff.mpr (P.X_ne hz i)
  have hl := log_le_sub_one_of_pos hx
  have hr := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at hr
  simp only [Pi.add_apply,u,log_pow, Nat.cast_ofNat,norm_inv,
    Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*(‖P.X i z‖+‖P.X i z‖⁻¹)),abs_le]
  constructor <;> linarith [inv_pos.mpr hx]

theorem testK (i : I) {w : ℝ → ℝ} {C : ℝ} (hw : UnitBound w C) :
    MemLp (P.test i (fun x => x*transK w x)) 2 P.μ := by
  have hc (x : ℝ) (hx : 0 < x) : ContDiffAt ℝ 1 (fun t => t*transK w t) x :=
    contDiffAt_id.mul (hw.smoothK hx)
  refine MemLp.of_bound (P.meas_on fun z hz =>
    (P.test_smooth i hc z hz).continuousAt) (C*2) ?_
  filter_upwards [P.ae] with z hz
  have hx := norm_pos_iff.mpr (P.X_ne hz i)
  have hu := P.u_pos hz i
  rw [test,norm_mul,norm_inv,Complex.norm_real,
    norm_mul,Real.norm_of_nonneg hu.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hw.boundK hu) hu.le) (by positivity : 0 ≤ ‖P.X i z‖⁻¹)).trans ?_
  rw [u,sqrt_sq hx.le]
  exact le_of_eq (by field_simp)

theorem transK_L2 (i : I) {w : ℝ → ℝ} {C : ℝ} (hw : UnitBound w C) :
    MemLp (fun z => transK w (P.u i z)) 2 P.μ := by
  refine ((P.L2_inv i).norm.const_mul (C*2)).mono (P.meas_on fun z hz =>
    ((hw.derivK (P.u_pos hz i)).continuousAt.comp
      (P.smooth_u i (k := 1)).continuousAt)) ?_
  filter_upwards [P.ae] with z hz
  refine (hw.boundK (P.u_pos hz i)).trans ?_
  simp only [u,sqrt_sq (norm_nonneg _),norm_inv]
  rw [Real.norm_of_nonneg (by have := hw.pos; positivity : 0 ≤ C*2*‖P.X i z‖⁻¹)]
  exact le_of_eq (by ring)

end PateAllOrders.Tilt.Model

end
