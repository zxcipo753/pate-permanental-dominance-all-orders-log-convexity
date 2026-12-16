module

public import PateAllOrders.RayScale
public import PateAllOrders.Diagonal
public import PateAllOrders.Curvature

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Real Radial

variable {I E : Type} [Fintype I] [Fintype E] [Nonempty I] [Nonempty E]
    {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ k, star (v i k) * v j k)
    (hd : PositiveDiag M) (α : I → ℝ) (ha : ∀ i, 0 < α i) {t : ℝ}

def rayGain (M : Matrix I I ℂ) (v : I → E → ℂ) (α : I → ℝ) (t : ℝ) :=
  ∑ i, (α i)^2*kappa (t*α i)*deficit M v (fun j => t*α j) i

include hv hd ha in
theorem ray_lower (ht : 0 < t) :
    rayGain M v α t ≤ iteratedDeriv 2 (rayLog v α) t ∧
      (¬Diag M → rayGain M v α t < iteratedDeriv 2 (rayLog v α) t) := by
  let P := Tilt.Model.mk M v hv hd (fun i => t*α i) (fun i => mul_pos ht (ha i))
  have he := ray_variance v hv hd α ha ht
  dsimp only at he
  rw [ray_weight_eq] at he
  rw [he]
  exact P.rescaled_bound α ht rfl ((∫ z, gauss z * (rayY v α z * exp (t*rayY v α z))) /
    mixedMass v (fun i => t*α i))

include hv hd ha in
theorem ray_gain_nonneg (ht : 0 < t) : 0 ≤ rayGain M v α t := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (kappa_pos (mul_pos ht (ha i))).le)
    (deficit_real v hv hd (fun i => t*α i) (fun i => mul_pos ht (ha i)) i).1

include hv hd ha in
theorem convex_ray : ConvexOn ℝ (Set.Ici 0) (rayLog v α) :=
  convex_by_second (ray_continuous v hv hd α ha) (fun _ ht => ray_smooth v hv hd α ha ht)
    fun _ ht => (ray_gain_nonneg v hv hd α ha ht).trans (ray_lower v hv hd α ha ht).1

include hv hd in
theorem constant_variance [DecidableEq I] (ht : 0 < t) :
    let b := Fintype.card I * iteratedDeriv 2 logGamma t +
      kappa t * ∑ i, deficit M v (fun _ => t) i
    b ≤ tiltedVariance v t ∧ (¬Diag M → b < tiltedVariance v t) := by
  have h := ray_lower v hv hd (fun _ => 1) (fun _ => zero_lt_one) ht
  have h1 : iteratedDeriv 2 (logMoment v) t =
      tiltedVariance v t - Fintype.card I * iteratedDeriv 2 logGamma t :=
    curvature_identity v hv hd ht
  rw [ray_constant,h1,rayGain] at h
  simp only [mul_one,one_pow,one_mul,← mul_sum] at h
  exact ⟨by linarith [h.1],fun hn => by linarith [h.2 hn]⟩

theorem ray_coeff {a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    (if 1 ≤ t*a then 1/(12*t^2) else a^2 * coeff (t*a)) = a^2 * kappa (t*a) := by
  unfold kappa
  split
  next h =>
    simp only [not_lt.mpr h,ite_false]
    field_simp
  next h => simp [lt_of_not_ge h]

end PateAllOrders.Fock

end
