module

public import PateAllOrders.TiltGauge

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)
open Real

def cut (m : ℕ) (z : E → ℂ) := smoothTransition (m * P.gauge z - 1)

theorem cut_nn (m : ℕ) (z : E → ℂ) : 0 ≤ P.cut m z := smoothTransition.nonneg _
theorem cut_le (m : ℕ) (z : E → ℂ) : P.cut m z ≤ 1 := smoothTransition.le_one _

theorem cut_eq (m : ℕ) {z : E → ℂ} (hz : 2 < m * P.gauge z) :
    P.cut m =ᶠ[𝓝 z] fun _ => 1 := by
  filter_upwards [((continuous_const.mul P.gauge_cont).continuousAt (x := z)).eventually
    (lt_mem_nhds hz)] with y hy
  exact smoothTransition.one_of_one_le (by change 2 < m * P.gauge y at hy; linarith)

theorem cut_eventual {z : E → ℂ} (hz : z ∈ P.Ω) :
    ∀ᶠ m : ℕ in atTop, P.cut m =ᶠ[𝓝 z] fun _ => 1 := by
  have h := tendsto_natCast_atTop_atTop.atTop_mul_const (P.gauge_pos hz)
  exact (h.eventually (eventually_gt_atTop 2)).mono fun _ hm => P.cut_eq _ hm

theorem support_cut_le (m : ℕ) {z : E → ℂ} (hz : z ∈ tsupport (P.cut m)) :
    1 ≤ m * P.gauge z := by
  refine closure_minimal (s := Function.support (P.cut m))
    (t := {x | 1 ≤ m * P.gauge x}) ?_ (isClosed_le continuous_const
      (continuous_const.mul P.gauge_cont)) hz
  intro x hx
  exact le_of_not_gt fun hf => hx (smoothTransition.zero_of_nonpos (sub_nonpos.mpr hf.le))

theorem support_cut (m : ℕ) : tsupport (P.cut m) ⊆ P.Ω := by
  intro z hz
  by_contra hn
  have he := P.support_cut_le m hz
  rw [gauge,P.w_zero hn,zero_div,mul_zero] at he
  exact one_pos.not_ge he

theorem compact_cut (m : ℕ) : HasCompactSupport (P.cut m) := by
  refine (isCompact_closedBall (0 : E → ℂ) (m:ℝ)).of_isClosed_subset
    (isClosed_tsupport _) ?_
  intro z hz
  have hu := P.support_cut_le m hz
  have hs := radius_nn z
  have hr : 1+radiusSq z ≤ (m:ℝ) := by
    have h := mul_le_mul_of_nonneg_right hu (show 0 ≤ 1+radiusSq z by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (P.gauge_bound z) (Nat.cast_nonneg (α := ℝ) m)]
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have hl : ‖z j‖^2 ≤ radiusSq z :=
    single_le_sum (f := fun k => ‖z k‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)
  nlinarith [sq_nonneg (‖z j‖-1)]

theorem smooth_cut (m : ℕ) {k : ℕ∞} : ContDiff ℝ (k : WithTop ℕ∞) (P.cut m) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : z ∈ P.Ω
  · exact smoothTransition.contDiff.contDiffAt.comp _
      ((contDiffAt_const.mul (P.smooth_gauge hz)).sub contDiffAt_const)
  exact contDiffAt_const.congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (fun he => hz (P.support_cut m he)))

theorem db_cut (m : ℕ) (h : E → ℂ) {z : E → ℂ} (hz : z ∈ P.Ω) :
    db h (fun y => (P.cut m y : ℂ)) z =
      ((deriv smoothTransition (m*P.gauge z-1) * (m:ℝ) : ℝ) : ℂ) *
      db h (fun y => (P.gauge y : ℂ)) z := by
  have hd := (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have hd' := ((hd (m*P.gauge z-1)).hasDerivAt.comp (P.gauge z)
    (((hasDerivAt_id' _).const_mul (m:ℝ)).sub_const 1))
  simp only [mul_one,Function.comp_def] at hd'
  exact db_chain h ((P.smooth_gauge hz (k := 1)).differentiableAt one_ne_zero) hd'

end PateAllOrders.Tilt.Model

end
