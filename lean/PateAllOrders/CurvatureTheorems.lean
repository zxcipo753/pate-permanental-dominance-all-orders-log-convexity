module

public import PateAllOrders.RayCurvature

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
variable [DecidableEq I]

include hv hd ha in
theorem ray_conclusion (ht : 0 < t) :
    let D (i : I) := 1-t*α i*((∫ z, rayWeight v α t z /
      (‖herm (v i) z‖^2/(M i i).re)) / (∫ z, rayWeight v α t z))
    let K (i : I) := if 1 ≤ t*α i then 1/(12*t^2) else (α i)^2 * coeff (t*α i)
    (∀ i, 0 ≤ D i ∧ 0 ≤ K i*D i) ∧
      (∑ i, K i*D i) ≤ iteratedDeriv 2 (rayLog v α) t ∧
      (0 < iteratedDeriv 2 (rayLog v α) t ↔ ¬Diag M) ∧
      (Diag M → iteratedDeriv 2 (rayLog v α) t = 0) := by
  dsimp only
  rw [ray_weight_eq]
  simp_rw [fun i => ray_coeff ht (ha i)]
  have h := ray_lower v hv hd α ha ht
  have h0 (he : Diag M) := (diagonal_ray v hv hd he α ha).2 t ht
  refine ⟨fun i => ?_,h.1,⟨fun hp he => hp.ne (h0 he).symm,fun hn =>
    (ray_gain_nonneg v hv hd α ha ht).trans_lt (h.2 hn)⟩,h0⟩
  have hi := (deficit_real v hv hd (fun j => t*α j) (fun j => mul_pos ht (ha j)) i).1
  exact ⟨hi,mul_nonneg (mul_nonneg (sq_nonneg _) (kappa_pos (mul_pos ht (ha i))).le) hi⟩

include hv hd in
theorem curvature_theorem :
    ContinuousOn (logMoment v) (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) (logMoment v) ∧
    ContDiffOn ℝ ⊤ (logMoment v) (Set.Ioi 0) ∧
    (Diag M → ∀ s : ℝ, 0 ≤ s → logMoment v s = s*log (P M)) ∧
    Tendsto coeff (𝓝[>] 0) (𝓝 (1/24)) ∧
    ∀ s : ℝ, 0 < s →
      (∀ i, Integrable (inverseDensity M v (fun _ => s) i) ∧
        0 ≤ deficit M v (fun _ => s) i ∧
        (0 < deficit M v (fun _ => s) i ↔ ∃ j, i ≠ j ∧ M i j ≠ 0)) ∧
      (s < 1 → 0 < delta s ∧ 0 < coeff s) ∧
      let b := kappa s * ∑ i, deficit M v (fun _ => s) i
      0 ≤ b ∧ b ≤ iteratedDeriv 2 (logMoment v) s ∧
      (¬Diag M → 0 < b ∧ b < iteratedDeriv 2 (logMoment v) s) := by
  have hD (s : ℝ) (hs : 0 < s) := deficit_real v hv hd (fun _ => s) (fun _ => hs)
  have h := curvature_assembly v hv hd hD (fun _ hs => constant_variance v hv hd hs)
  exact ⟨continuous_log v hv hd,h.1,log_smooth_all v hv hd,
    fun he _ hs => log_affine v hv hd he hs,coeff_limit,
    fun s hs => ⟨fun i => ⟨(inverse_identity v hv hd (fun _ => s) (fun _ => hs) i).1,
      hD s hs i⟩,fun hl => ⟨delta_pos hs.le hl,coeff_pos hs hl⟩,h.2 s hs⟩⟩

end PateAllOrders.Fock

end
