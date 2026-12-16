module

public import PateAllOrders.DbarLine

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)
open Real

def grad (α : I → ℝ) (h z : E → ℂ) :=
  ∑ i, (α i : ℂ) * conj (P.X i h / P.X i z)

def drift (h z : E → ℂ) := herm h z - P.grad P.p h z
def score (i : I) (z : E → ℂ) :=
  ∑ j ∈ univ.erase i, (P.p j : ℂ) * (P.X j (P.n i) / P.X j z)

def logw (z : E → ℂ) := rayY P.v P.p z - radiusSq z - log (π ^ Fintype.card E)

theorem w_exp {z : E → ℂ} (hz : z ∈ P.Ω) : P.w z = exp (P.logw z) := by
  rw [w,productWeight,gauss_radius,logw,exp_sub,exp_log (by positivity),sub_eq_add_neg,
    exp_add,rayY,exp_sum]
  rw [mul_comm (exp _ / _),← mul_div_assoc]
  congr 2
  refine prod_congr rfl fun i _ => ?_
  rw [Real.rpow_def_of_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hz i))),mul_comm]

theorem w_zero {z : E → ℂ} (hz : z ∉ P.Ω) : P.w z = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp hz
  have hi' := not_not.mp hi
  rw [w,productWeight,prod_eq_zero (mem_univ i) (by
    rw [hi',norm_zero,zero_pow (by decide : 2 ≠ 0),Real.zero_rpow (P.pos i).ne']),mul_zero]

theorem smooth_Y (α : I → ℝ) {z : E → ℂ} (hz : z ∈ P.Ω) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (rayY P.v α) z :=
  ContDiffAt.sum fun i _ => contDiffAt_const.mul
    (((smooth_line _).norm_sq ℂ).log (pow_ne_zero _ (norm_ne_zero_iff.mpr (hz i))))

theorem smooth_logw {z : E → ℂ} (hz : z ∈ P.Ω) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k P.logw z :=
  ((P.smooth_Y P.p hz).sub
    (ContDiffAt.sum fun _ _ => ContDiffAt.norm_sq ℂ (by fun_prop))).sub contDiffAt_const

theorem smooth_w {z : E → ℂ} (hz : z ∈ P.Ω) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k P.w z := by
  refine (P.smooth_logw (k := k) hz).exp.congr_of_eventuallyEq ?_
  exact (P.isOpen.eventually_mem hz).mono fun _ hx => P.w_exp hx

theorem db_Y (α : I → ℝ) (h : E → ℂ) {z : E → ℂ} (hz : z ∈ P.Ω) :
    db h (fun y => (rayY P.v α y : ℂ)) z = P.grad α h z := by
  have hu (i : I) : DifferentiableAt ℝ (fun y => ‖herm (P.v i) y‖^2) z :=
    ((hol _).restrictScalars ℝ).norm_sq ℂ
  have he (i : I) := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hz i))
  have hl (i : I) := diff_cast ((hu i).log (he i))
  simp only [rayY,Complex.ofReal_sum,Complex.ofReal_mul]
  rw [db_sum h (fun i _ => (differentiableAt_const (α i : ℂ)).fun_mul (hl i))]
  apply sum_congr rfl
  intro i _
  rw [db_mul h (differentiableAt_const _) (hl i),db_const,zero_mul,add_zero,
    db_chain h (hu i) (Real.hasDerivAt_log (he i)),db_line,
    P.X_eq,P.X_eq,div_div_div_cancel_right₀ (P.len_ne i),Complex.ofReal_inv,
    ← norm_square,Complex.star_def,map_div₀]
  have hn := hz i
  have hc : conj (herm (P.v i) z) ≠ 0 := by simpa using hn
  field_simp

theorem db_logw (h : E → ℂ) {z : E → ℂ} (hz : z ∈ P.Ω) :
    db h (fun y => (P.logw y : ℂ)) z = -P.drift h z := by
  have hY := diff_cast ((P.smooth_Y P.p hz (k := 1)).differentiableAt one_ne_zero)
  have hr : DifferentiableAt ℝ (fun y => (radiusSq y : ℂ)) z :=
    diff_cast (DifferentiableAt.fun_sum fun _ _ => DifferentiableAt.norm_sq ℂ (by fun_prop))
  simp only [logw,Complex.ofReal_sub]
  rw [db_sub h (hY.fun_sub hr) (differentiableAt_const _),db_sub h hY hr,db_const,
    db_radius,P.db_Y _ _ hz,drift]
  ring

theorem db_w (h : E → ℂ) {z : E → ℂ} (hz : z ∈ P.Ω) :
    db h (fun y => (P.w y : ℂ)) z = -(P.w z : ℂ) * P.drift h z := by
  have he : (fun y => (P.w y : ℂ)) =ᶠ[𝓝 z] fun y => (exp (P.logw y) : ℂ) :=
    (P.isOpen.eventually_mem hz).mono fun _ hx => congrArg Complex.ofReal (P.w_exp hx)
  rw [db_congr h he,db_chain h ((P.smooth_logw hz (k := 1)).differentiableAt one_ne_zero)
    (Real.hasDerivAt_exp _),P.db_logw h hz,P.w_exp hz]
  ring

end PateAllOrders.Tilt.Model

end
