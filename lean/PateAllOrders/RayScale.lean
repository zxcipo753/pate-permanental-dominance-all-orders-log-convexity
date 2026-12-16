module

public import PateAllOrders.TiltBound

@[expose] public section

noncomputable section

namespace PateAllOrders

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Real Radial

namespace Tilt.Model

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)

theorem mixed_exp {z : E → ℂ} (hz : z ∈ P.Ω) :
    P.w z = gauss z * exp (rayY P.v P.p z) := by
  rw [w,productWeight,rayY,exp_sum]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [rpow_def_of_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hz i))),mul_comm (P.p i)]

theorem ray_rescale (α : I → ℝ) (t c : ℝ) (hp : P.p = fun i => t*α i) :
    (∫ z, (rayY P.v P.p z-t*c)^2 ∂P.μ) =
      t^2 * ∫ z, gauss z * ((rayY P.v α z-c)^2 * exp (t*rayY P.v α z)) := by
  have hY (z) : rayY P.v P.p z = t*rayY P.v α z := by
    simp only [hp,rayY,mul_sum,mul_assoc]
  rw [P.integral,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [P.full] with z hz
  rw [smul_eq_mul,P.mixed_exp hz,hY]
  ring

theorem ray_floor (α : I → ℝ) (t : ℝ) (hp : P.p = fun i => t*α i) :
    (∑ i, P.floorTerm i) = t^2 *
      ((∑ i, (α i)^2*iteratedDeriv 2 logGamma (t*α i)) +
       ∑ i, (α i)^2*kappa (t*α i)*deficit P.M P.v P.p i) := by
  rw [← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun i _ => by rw [floorTerm,hp]; ring

theorem rescaled_bound [Nonempty I] [Nonempty E] (α : I → ℝ) {t : ℝ} (ht : 0 < t)
    (hp : P.p = fun i => t*α i) (c : ℝ) :
    let lower := ∑ i, (α i)^2*kappa (t*α i)*deficit P.M P.v P.p i
    let V := (∫ z, gauss z * ((rayY P.v α z-c)^2 * exp (t*rayY P.v α z))) /
      mixedMass P.v P.p - ∑ i, (α i)^2*iteratedDeriv 2 logGamma (t*α i)
    lower ≤ V ∧ (¬Diag P.M → lower < V) := by
  have h := P.tilted_bound (t*c)
  dsimp only at h ⊢
  rw [P.ray_floor α t hp,P.ray_rescale α t c hp,mul_left_comm _ (t^2),
    mul_le_mul_iff_right₀ (sq_pos_of_pos ht),mul_lt_mul_iff_right₀ (sq_pos_of_pos ht)] at h
  rw [le_sub_iff_add_le,le_div_iff₀ P.mass_pos,lt_sub_iff_add_lt,lt_div_iff₀ P.mass_pos]
  constructor
  · linarith [h.1]
  intro hn
  linarith [h.2 hn]

end Tilt.Model

end PateAllOrders

end
