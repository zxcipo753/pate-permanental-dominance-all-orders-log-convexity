module

public import PateAllOrders.TiltScore

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)

def den (z : E → ℂ) := 1+(1+radiusSq z)*P.w z
def gauge (z : E → ℂ) := P.w z / P.den z

theorem radius_nn (z : E → ℂ) : 0 ≤ radiusSq z := by unfold radiusSq; positivity

theorem den_ge (z : E → ℂ) : 1 ≤ P.den z :=
  le_add_of_nonneg_right (mul_nonneg (by have := radius_nn z; positivity) (P.w_nn z))

theorem den_pos (z : E → ℂ) : 0 < P.den z := zero_lt_one.trans_le (P.den_ge _)

theorem gauge_pos {z : E → ℂ} (hz : z ∈ P.Ω) : 0 < P.gauge z := by
  rw [gauge,P.w_exp hz]
  exact div_pos (Real.exp_pos _) (P.den_pos z)

theorem gauge_cont : Continuous P.gauge :=
  P.w_cont.div (continuous_const.add ((continuous_const.add
    (by unfold radiusSq; fun_prop : Continuous (radiusSq (D := E)))).mul P.w_cont))
    (fun z => (P.den_pos z).ne')

theorem gauge_bound (z : E → ℂ) : P.gauge z * (1+radiusSq z) ≤ 1 := by
  rw [gauge,div_mul_eq_mul_div,div_le_one (P.den_pos z)]
  unfold den
  nlinarith

theorem smooth_den {z : E → ℂ} (hz : z ∈ P.Ω) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k P.den z :=
  contDiffAt_const.add ((contDiffAt_const.add
    (ContDiffAt.sum fun _ _ => ContDiffAt.norm_sq ℂ (by fun_prop))).mul (P.smooth_w hz))

theorem smooth_gauge {z : E → ℂ} (hz : z ∈ P.Ω) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k P.gauge z :=
  (P.smooth_w hz).div (P.smooth_den hz) (P.den_pos z).ne'

theorem db_den (h : E → ℂ) {z : E → ℂ} (hz : z ∈ P.Ω) :
    db h (fun y => (P.den y : ℂ)) z =
      (P.w z : ℂ)*(herm h z - (1+radiusSq z)*P.drift h z) := by
  have hw := diff_cast ((P.smooth_w hz (k := 1)).differentiableAt one_ne_zero)
  have hr : DifferentiableAt ℝ (fun y => (radiusSq y : ℂ)) z :=
    diff_cast (DifferentiableAt.fun_sum fun _ _ => DifferentiableAt.norm_sq ℂ (by fun_prop))
  have ht := (differentiableAt_const (1:ℂ)).fun_add hr
  simp only [den,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul]
  rw [db_add h (differentiableAt_const _) (ht.fun_mul hw),db_const,db_mul h ht hw,
    db_add h (differentiableAt_const _) hr,db_radius,db_const,P.db_w h hz]
  ring

theorem db_gauge (h : E → ℂ) {z : E → ℂ} (hz : z ∈ P.Ω) :
    db h (fun y => (P.gauge y : ℂ)) z = -(P.gauge z : ℂ) *
      ((P.den z : ℂ)⁻¹ * P.drift h z + (P.gauge z : ℂ)*herm h z) := by
  have hd := (P.smooth_den hz (k := 1)).differentiableAt one_ne_zero
  have hw := diff_cast ((P.smooth_w hz (k := 1)).differentiableAt one_ne_zero)
  have he : (fun y => (P.gauge y : ℂ)) =
      fun y => (P.w y : ℂ)*((P.den y)⁻¹ : ℝ) := by
    simp only [gauge,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]
  have hi := hasDerivAt_inv (P.den_pos z).ne'
  rw [he,db_mul h hw (diff_cast (hd.fun_inv (P.den_pos z).ne')),
    db_chain h hd hi,P.db_den h hz,P.db_w h hz]
  have hn : (P.den z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (P.den_pos z).ne'
  simp only [gauge,Complex.ofReal_div,Complex.ofReal_inv,Complex.ofReal_neg,Complex.ofReal_pow]
  field_simp
  simp only [den,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul]
  ring

end PateAllOrders.Tilt.Model

end
