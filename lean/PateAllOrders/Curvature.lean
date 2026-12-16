module

public import PateAllOrders.RayVariance
public import PateAllOrders.Multiplier

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open Real

variable {I E : Type} [Fintype I] [Fintype E]

def tiltedVariance (v : I → E → ℂ) (s : ℝ) :=
  let Z := mass v 0 s
  let μ := (∫ z, gauss z * (Y v z * exp (s * Y v z))) / Z
  (∫ z, gauss z * ((Y v z - μ)^2 * exp (s * Y v z))) / Z

theorem ray_constant (v : I → E → ℂ) : rayLog v (fun _ => 1) = logMoment v := by
  funext t
  simp only [rayLog,ray_weight_eq,mul_one,mixed_const,prod_const,card_univ,
    logMoment,normalized]

variable [DecidableEq I] [Nonempty E] {M : Matrix I I ℂ}
    (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (hp : PositiveDiag M)

include hv hp

theorem variance_convex
    (h : ∀ s, 0 < s → Fintype.card I * iteratedDeriv 2 logGamma s ≤ tiltedVariance v s) :
    ConvexOn ℝ (Set.Ici 0) (logMoment v) := by
  apply convex_by_second (continuous_log v hv hp) (fun _ hs => smooth_log v hv hp hs)
  intro s hs
  rw [curvature_identity v hv hp hs]
  exact sub_nonneg.mpr (h s hs)

omit [Nonempty E] in
theorem log_affine (hd : Diag M) {s : ℝ} (hs : 0 ≤ s) :
    logMoment v s = s*log (P M) := by
  rw [logMoment,orthogonal_moment v hv hd hs,Real.log_rpow (P_pos (of_gram v hv) hp)]

theorem log_smooth_all : ContDiffOn ℝ ⊤ (logMoment v) (Set.Ioi 0) :=
  fun _ hs => (smooth_log v hv hp hs).contDiffAt.contDiffWithinAt

theorem curvature_assembly
    (hD : ∀ s : ℝ, 0 < s → ∀ i, 0 ≤ deficit M v (fun _ => s) i ∧
      (0 < deficit M v (fun _ => s) i ↔ ∃ j, i ≠ j ∧ M i j ≠ 0))
    (hV : ∀ s : ℝ, 0 < s →
      let bound := Fintype.card I * iteratedDeriv 2 logGamma s +
        Radial.kappa s * ∑ i, deficit M v (fun _ => s) i
      bound ≤ tiltedVariance v s ∧ (¬Diag M → bound < tiltedVariance v s)) :
    ConvexOn ℝ (Set.Ici 0) (logMoment v) ∧ ∀ s : ℝ, 0 < s →
      let gain := Radial.kappa s * ∑ i, deficit M v (fun _ => s) i
      0 ≤ gain ∧ gain ≤ iteratedDeriv 2 (logMoment v) s ∧
        (¬Diag M → 0 < gain ∧ gain < iteratedDeriv 2 (logMoment v) s) := by
  have h0 (s : ℝ) (hs : 0 < s) :
      0 ≤ Radial.kappa s * ∑ i, deficit M v (fun _ => s) i :=
    mul_nonneg (Radial.kappa_pos hs).le (sum_nonneg fun i _ => (hD s hs i).1)
  refine ⟨variance_convex v hv hp (fun s hs =>
    le_trans (le_add_of_nonneg_right (h0 s hs)) (hV s hs).1),fun s hs => ?_⟩
  have hi : iteratedDeriv 2 (logMoment v) s =
      tiltedVariance v s - Fintype.card I * iteratedDeriv 2 logGamma s :=
    curvature_identity v hv hp hs
  rw [hi]
  obtain ⟨hl,hu⟩ := hV s hs
  refine ⟨h0 s hs,by linarith,fun hn => ⟨?_,by linarith [hu hn]⟩⟩
  unfold Diag at hn
  push Not at hn
  obtain ⟨i,j,hne,hm⟩ := hn
  exact mul_pos (Radial.kappa_pos hs) (sum_pos' (fun k _ => (hD s hs k).1)
    ⟨i,mem_univ _,(hD s hs i).2.mpr ⟨j,hne,hm⟩⟩)

end PateAllOrders.Fock

end
