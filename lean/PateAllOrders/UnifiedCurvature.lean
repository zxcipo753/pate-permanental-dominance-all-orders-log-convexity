module

public import PateAllOrders.UnifiedMargin
public import PateAllOrders.CurvatureTheorems

@[expose] public section

noncomputable section

namespace PateAllOrders

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Real Radial

namespace Tilt.Model

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)

def targetFor (K : ℝ → ℝ) (i : I) := P.p i * mixedMass P.v P.p *
  (iteratedDeriv 2 logGamma (P.p i) + K (P.p i) * deficit P.M P.v P.p i)

def floorTermFor (K : ℝ → ℝ) (i : I) := P.p i ^ 2 *
  (iteratedDeriv 2 logGamma (P.p i) + K (P.p i) * deficit P.M P.v P.p i)

theorem ray_floorFor (K : ℝ → ℝ) (α : I → ℝ) (t : ℝ) (hp : P.p = fun i => t * α i) :
    (∑ i, P.floorTermFor K i) = t^2 *
      ((∑ i, (α i)^2 * iteratedDeriv 2 logGamma (t * α i)) +
       ∑ i, (α i)^2 * K (t * α i) * deficit P.M P.v P.p i) := by
  rw [← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun i _ => by rw [floorTermFor, hp]; ring

variable [Nonempty I] [Nonempty E]

theorem bonusFor_int (K : ℝ → ℝ) (i : I) :
    Integrable (fun z => P.cross i z * bonusFor K (P.p i) (P.u i z)) P.μ := by
  have heq : (fun z => P.cross i z * bonusFor K (P.p i) (P.u i z)) =
      fun z => P.cross i z * bonus (P.p i) (P.u i z) +
        P.cross i z * ((P.p i)^2 * (kappa (P.p i) - K (P.p i))) := by
    funext z
    rw [bonusFor_eq_add]
    ring
  rw [heq]
  exact (P.bonus_int i).add ((P.cross_int i).mul_const _)

theorem factor_bonusFor (K : ℝ → ℝ) (i : I) :
    (∫ z, P.cross i z * bonusFor K (P.p i) (P.u i z) ∂P.μ) =
      P.p i * (P.gain i - P.targetFor K i) := by
  have heq : (fun z => P.cross i z * bonusFor K (P.p i) (P.u i z)) =
      fun z => P.cross i z * bonus (P.p i) (P.u i z) +
        P.cross i z * ((P.p i)^2 * (kappa (P.p i) - K (P.p i))) := by
    funext z
    rw [bonusFor_eq_add]
    ring
  rw [heq, integral_add (P.bonus_int i) ((P.cross_int i).mul_const _),
    integral_mul_const, P.factor_bonus i, P.deficit_eq i]
  unfold target targetFor
  ring

theorem factor_gainFor (K : ℝ → ℝ) (i : I) (hpos : ∀ u, 0 < u → 0 < bonusFor K (P.p i) u) :
    P.targetFor K i ≤ P.gain i ∧ (P.partner i → P.targetFor K i < P.gain i) := by
  have h := P.radial_strict i (bonusFor_meas K (P.p i)) (P.bonusFor_int K i)
    (P.ae.mono fun _ hz => hpos _ (P.u_pos hz i))
  rw [P.factor_bonusFor K i, mul_pos_iff_of_pos_left (P.pos i)] at h
  exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right h.1 (P.pos i)),
    fun hp => sub_pos.mp (h.2.mpr hp)⟩

theorem factor_contributionFor (K : ℝ → ℝ) (i : I)
    (hpos : ∀ u, 0 < u → 0 < bonusFor K (P.p i) u) :
    mixedMass P.v P.p * P.floorTermFor K i ≤ P.p i * P.contribution i ∧
    (P.partner i → mixedMass P.v P.p * P.floorTermFor K i < P.p i * P.contribution i) := by
  have he : P.gain i ≤ P.contribution i := by
    rw [gain, contribution_eq]
    exact sub_le_sub_left (P.residual_cost i) _
  have hg := P.factor_gainFor K i hpos
  have hc : P.targetFor K i ≤ P.contribution i ∧ (P.partner i → P.targetFor K i < P.contribution i) :=
    ⟨hg.1.trans he, fun hp => (hg.2 hp).trans_le he⟩
  rw [show mixedMass P.v P.p * P.floorTermFor K i = P.p i * P.targetFor K i by
    unfold floorTermFor targetFor; ring]
  exact ⟨mul_le_mul_of_nonneg_left hc.1 (P.pos i).le,
    fun hp => mul_lt_mul_of_pos_left (hc.2 hp) (P.pos i)⟩

theorem tilted_boundFor (K : ℝ → ℝ) (hpos : ∀ i u, 0 < u → 0 < bonusFor K (P.p i) u) (c : ℝ) :
    let lower := mixedMass P.v P.p * ∑ i, P.floorTermFor K i
    let V := ∫ z, (rayY P.v P.p z - c)^2 ∂P.μ
    lower ≤ V ∧ (¬Diag P.M → lower < V) := by
  dsimp only
  rw [mul_sum]
  have he (i) (_ : i ∈ univ) := (P.factor_contributionFor K i (hpos i)).1
  refine ⟨(sum_le_sum he).trans (P.variance c), fun h => ?_⟩
  unfold Diag at h
  push Not at h
  obtain ⟨i, j, hne, hij⟩ := h
  exact (sum_lt_sum he ⟨i, mem_univ _,
    (P.factor_contributionFor K i (hpos i)).2 ⟨j, hne, hij⟩⟩).trans_le (P.variance c)

theorem rescaled_boundFor (K : ℝ → ℝ) (hpos : ∀ i u, 0 < u → 0 < bonusFor K (P.p i) u)
    (α : I → ℝ) {t : ℝ} (ht : 0 < t) (hp : P.p = fun i => t * α i) (c : ℝ) :
    let lower := ∑ i, (α i)^2 * K (t * α i) * deficit P.M P.v P.p i
    let V := (∫ z, gauss z * ((rayY P.v α z - c)^2 * exp (t * rayY P.v α z))) /
      mixedMass P.v P.p - ∑ i, (α i)^2 * iteratedDeriv 2 logGamma (t * α i)
    lower ≤ V ∧ (¬Diag P.M → lower < V) := by
  have h := P.tilted_boundFor K hpos (t * c)
  dsimp only at h ⊢
  rw [P.ray_floorFor K α t hp, P.ray_rescale α t c hp, mul_left_comm _ (t^2),
    mul_le_mul_iff_right₀ (sq_pos_of_pos ht), mul_lt_mul_iff_right₀ (sq_pos_of_pos ht)] at h
  rw [le_sub_iff_add_le, le_div_iff₀ P.mass_pos, lt_sub_iff_add_lt, lt_div_iff₀ P.mass_pos]
  exact ⟨by linarith [h.1], fun hn => by linarith [h.2 hn]⟩

end Tilt.Model

namespace Fock

variable {I E : Type} [Fintype I] [Fintype E] [Nonempty I] [Nonempty E]
    {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ k, star (v i k) * v j k)
    (hd : PositiveDiag M)

include hv hd in
theorem unified_ray_lower (α : I → ℝ) (ha : ∀ i, 0 < α i) {t : ℝ} (ht : 0 < t) :
    let lower := ∑ i, (α i)^2 * kappaUnif (t * α i) * deficit M v (fun j => t * α j) i
    lower ≤ iteratedDeriv 2 (rayLog v α) t ∧
      (¬Diag M → lower < iteratedDeriv 2 (rayLog v α) t) := by
  let P := Tilt.Model.mk M v hv hd (fun i => t * α i) (fun i => mul_pos ht (ha i))
  have he := ray_variance v hv hd α ha ht
  dsimp only at he ⊢
  rw [ray_weight_eq] at he
  rw [he]
  exact P.rescaled_boundFor kappaUnif (fun i _ hu => bonusUnif_pos (mul_pos ht (ha i)) hu)
    α ht rfl ((∫ z, gauss z * (rayY v α z * exp (t * rayY v α z))) /
      mixedMass v (fun i => t * α i))

include hv hd in
theorem unified_ray_theorem [DecidableEq I] (α : I → ℝ) (ha : ∀ i, 0 < α i) :
    ContinuousOn (rayLog v α) (Set.Ici 0) ∧
    ConvexOn ℝ (Set.Ici 0) (rayLog v α) ∧
    ContDiffOn ℝ ⊤ (rayLog v α) (Set.Ioi 0) ∧
    (Diag M → ∀ t : ℝ, 0 ≤ t → rayLog v α t = t * ∑ i, α i * log (M i i).re) ∧
    ∀ t : ℝ, 0 < t →
      let D (i : I) := deficit M v (fun j => t * α j) i
      let lower := ∑ i, (α i)^2 * kappaUnif (t * α i) * D i
      (∀ i, Integrable (inverseDensity M v (fun j => t * α j) i) ∧
        0 ≤ D i ∧ (0 < D i ↔ ∃ j, i ≠ j ∧ M i j ≠ 0)) ∧
      0 ≤ lower ∧ lower ≤ iteratedDeriv 2 (rayLog v α) t ∧
      (¬Diag M → 0 < lower ∧ lower < iteratedDeriv 2 (rayLog v α) t) := by
  refine ⟨ray_continuous v hv hd α ha, convex_ray v hv hd α ha,
    fun t ht => (ray_smooth v hv hd α ha ht).contDiffAt.contDiffWithinAt,
    fun hdiag t ht => ray_diagonal v hv hd α hdiag ha ht, fun t ht => ?_⟩
  dsimp only
  have hD (i : I) := deficit_real v hv hd (fun j => t * α j) (fun j => mul_pos ht (ha j)) i
  have hI (i : I) := (inverse_identity v hv hd (fun j => t * α j) (fun j => mul_pos ht (ha j)) i).1
  have hlow := unified_ray_lower v hv hd α ha ht
  have hterm_nn (i : I) : 0 ≤ (α i)^2 * kappaUnif (t * α i) * deficit M v (fun j => t * α j) i :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (kappaUnif_pos (mul_pos ht (ha i))).le) (hD i).1
  refine ⟨fun i => ⟨hI i, hD i⟩, sum_nonneg fun i _ => hterm_nn i, hlow.1, fun hnd => ⟨?_, hlow.2 hnd⟩⟩
  unfold Diag at hnd
  push Not at hnd
  obtain ⟨i, j, hne, hij⟩ := hnd
  exact sum_pos' (fun k _ => hterm_nn k) ⟨i, mem_univ _,
    mul_pos (mul_pos (sq_pos_of_pos (ha i)) (kappaUnif_pos (mul_pos ht (ha i))))
      ((hD i).2.mpr ⟨j, hne, hij⟩)⟩

include hv hd in
theorem high_curvature_lower [DecidableEq I] {s : ℝ} (hs : 1 ≤ s) :
    let D := ∑ i, deficit M v (fun _ => s) i
    highCoeff s * D ≤ s^2 * iteratedDeriv 2 (logMoment v) s ∧
      (¬Diag M → highCoeff s * D < s^2 * iteratedDeriv 2 (logMoment v) s) := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  let P := Tilt.Model.mk M v hv hd (fun _ => s) (fun _ => hs0)
  have he := ray_variance v hv hd (fun _ => 1) (fun _ => zero_lt_one) hs0
  dsimp only at he ⊢
  rw [ray_weight_eq, ray_constant] at he
  have hb := P.rescaled_boundFor (fun t => highCoeff t / t^2)
    (fun _ _ hu => bonusHigh_pos hs hu) (fun _ => 1) hs0 (by funext i; simp [P])
    ((∫ z, gauss z * (rayY v (fun _ => 1) z * exp (s * rayY v (fun _ => 1) z))) /
      mixedMass v (fun _ => s))
  dsimp only at hb
  simp only [mul_one, one_pow, one_mul, ← mul_sum] at hb he
  change highCoeff s / s^2 * ∑ i, deficit M v (fun _ => s) i ≤ _ ∧ _ at hb
  have hV : iteratedDeriv 2 (logMoment v) s =
      (∫ z, gauss z * ((rayY v (fun _ => 1) z -
        (∫ z, gauss z * (rayY v (fun _ => 1) z * exp (s * rayY v (fun _ => 1) z))) /
          mixedMass v (fun _ => s))^2 * exp (s * rayY v (fun _ => 1) z))) /
        mixedMass v (fun _ => s) - ∑ _ : I, iteratedDeriv 2 logGamma s := he
  rw [← hV] at hb
  have hs2 : 0 < s^2 := sq_pos_of_pos hs0
  have hmul : s^2 * (highCoeff s / s^2 * ∑ i, deficit M v (fun _ => s) i) =
      highCoeff s * ∑ i, deficit M v (fun _ => s) i := by field_simp
  refine ⟨?_, fun hnd => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hb.1 hs2.le
    rwa [hmul] at h1
  · have h2 := mul_lt_mul_of_pos_left (hb.2 hnd) hs2
    rwa [hmul] at h2

include hv hd in
theorem unified_curvature_theorem [DecidableEq I] :
    ContinuousOn (logMoment v) (Set.Ici 0) ∧
    ConvexOn ℝ (Set.Ici 0) (logMoment v) ∧
    ContDiffOn ℝ ⊤ (logMoment v) (Set.Ioi 0) ∧
    (Diag M → ∀ s : ℝ, 0 ≤ s → logMoment v s = s * log (P M)) ∧
    ∀ s : ℝ, 0 < s →
      (∀ i, Integrable (inverseDensity M v (fun _ => s) i) ∧
        0 ≤ deficit M v (fun _ => s) i ∧
        (0 < deficit M v (fun _ => s) i ↔ ∃ j, i ≠ j ∧ M i j ≠ 0)) ∧
      let D := ∑ i, deficit M v (fun _ => s) i
      0 ≤ kappaUnif s * D ∧ kappaUnif s * D ≤ iteratedDeriv 2 (logMoment v) s ∧
      (¬Diag M → 0 < kappaUnif s * D ∧ kappaUnif s * D < iteratedDeriv 2 (logMoment v) s) ∧
      (1 ≤ s → highCoeff s * D ≤ s^2 * iteratedDeriv 2 (logMoment v) s ∧
        (¬Diag M → highCoeff s * D < s^2 * iteratedDeriv 2 (logMoment v) s)) := by
  have hray := unified_ray_theorem v hv hd (fun _ => 1) (fun _ => zero_lt_one)
  have hcurv := curvature_theorem v hv hd
  refine ⟨hcurv.1, hcurv.2.1, hcurv.2.2.1, hcurv.2.2.2.1, fun s hs => ?_⟩
  have hr := hray.2.2.2.2 s hs
  dsimp only at hr ⊢
  simp only [mul_one, one_pow, one_mul, ← mul_sum, ray_constant] at hr
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, fun hs1 => high_curvature_lower v hv hd hs1⟩

end Fock

end PateAllOrders

end
