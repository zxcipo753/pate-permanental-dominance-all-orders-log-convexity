module

public import PateAllOrders.GammaAsymptotics
public import PateAllOrders.UnifiedCurvature
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter Set Real Metric
open scoped Classical ComplexOrder Topology Real ENNReal

variable {I E : Type} [Fintype I] [Fintype E]

def rayProd (v : I → E → ℂ) (α : I → ℝ) (z : E → ℂ) : ℝ :=
  ∏ i, (‖herm (v i) z‖ ^ 2) ^ (α i)

def rayValues (v : I → E → ℂ) (α : I → ℝ) : Set ℝ :=
  {r | ∃ z : E → ℂ, radiusSq z = 1 ∧ rayProd v α z = r}

def U_ray (v : I → E → ℂ) (α : I → ℝ) : ℝ := sSup (rayValues v α)

def R_ray (v : I → E → ℂ) (α : I → ℝ) : ℝ :=
  let A := ∑ i, α i
  (A ^ A / ∏ i, (α i) ^ (α i)) * U_ray v α

def weightedSphereSet (v : I → E → ℂ) (α : I → ℝ) : Set ℝ :=
  {r | ∃ z : E → ℂ, radiusSq z = ∑ i, α i ∧
    (∏ i, (‖herm (v i) z‖ ^ 2 / α i) ^ (α i)) = r}

def Q_ray (v : I → E → ℂ) (α : I → ℝ) (t : ℝ) : ℝ :=
  mixedMass v (fun i => t * α i) / ∏ i, Real.Gamma (1 + t * α i)

instance area_isFiniteMeasure (E : Type) [Fintype E] : IsFiniteMeasure (area E) := by
  unfold area
  infer_instance

theorem rayProd_nonneg (v : I → E → ℂ) (α : I → ℝ) (z : E → ℂ) : 0 ≤ rayProd v α z :=
  prod_nonneg fun _ _ => rpow_nonneg (sq_nonneg _) _

theorem rayProd_continuous (v : I → E → ℂ) (α : I → ℝ) (ha : ∀ i, 0 < α i) :
    Continuous (rayProd v α) := by
  unfold rayProd
  refine continuous_finsetProd _ fun i _ => ?_
  have h : Continuous (fun z : E → ℂ => ‖herm (v i) z‖ ^ 2) := by
    unfold herm dotProduct; fun_prop
  exact h.rpow_const fun _ => Or.inr (ha i).le

theorem rayProd_scale (v : I → E → ℂ) (α : I → ℝ) (ha : ∀ i, 0 < α i) (c : ℝ) (z : E → ℂ) :
    rayProd v α (fun j => (c : ℂ) * z j) = (c ^ 2) ^ (∑ i, α i) * rayProd v α z := by
  have hi (i : I) : ‖herm (v i) (fun j => (c : ℂ) * z j)‖ ^ 2 = c ^ 2 * ‖herm (v i) z‖ ^ 2 := by
    have hl : herm (v i) (fun j => (c : ℂ) * z j) = (c : ℂ) * herm (v i) z :=
      herm_smul_right (c : ℂ) (v i) z
    rw [hl, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  unfold rayProd
  simp_rw [hi, Real.mul_rpow (sq_nonneg c) (sq_nonneg _), prod_mul_distrib]
  congr 1
  rw [← Real.rpow_sum_of_nonneg (sq_nonneg c) (fun i _ => (ha i).le)]

theorem ray_sphere_max [Nonempty E] (v : I → E → ℂ) (α : I → ℝ) (ha : ∀ i, 0 < α i) :
    ∃ x : Dir E, U_ray v α = rayProd v α x.val.ofLp ∧
      ∀ y : Dir E, rayProd v α y.val.ofLp ≤ rayProd v α x.val.ofLp := by
  have hne : (Metric.sphere (0 : BallSpace E) 1).Nonempty := by
    obtain ⟨j⟩ := ‹Nonempty E›
    let z : E → ℂ := fun k => if k = j then 1 else 0
    refine ⟨eucl E z, ?_⟩
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖eucl E z‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      change radiusSq z = 1
      unfold radiusSq
      rw [sum_eq_single j]
      · simp [z]
      · intro k _ hk; simp [z, hk]
      · simp
    nlinarith [norm_nonneg (eucl E z)]
  have hcomp : IsCompact (Metric.sphere (0 : BallSpace E) 1) := isCompact_sphere 0 1
  have hcont : Continuous (fun y : BallSpace E => rayProd v α y.ofLp) :=
    (rayProd_continuous v α ha).comp (eucl E).symm.continuous
  obtain ⟨x0, hx0, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  have heq_set : rayValues v α = (fun y : BallSpace E => rayProd v α y.ofLp) ''
      Metric.sphere (0 : BallSpace E) 1 := by
    ext r
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨eucl E z, ?_, by simp [eucl]⟩
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖eucl E z‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; exact hz
      nlinarith [norm_nonneg (eucl E z)]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.ofLp, unit_radius ⟨y, hy⟩, rfl⟩
  have hgreatest : IsGreatest (rayValues v α) (rayProd v α x0.ofLp) := by
    rw [heq_set]
    exact ⟨⟨x0, hx0, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
  exact ⟨⟨x0, hx0⟩, hgreatest.csSup_eq, fun y => hmax y.property⟩

theorem U_ray_ge [Nonempty E] (v : I → E → ℂ) (α : I → ℝ) (ha : ∀ i, 0 < α i)
    {z : E → ℂ} (hz : radiusSq z = 1) : rayProd v α z ≤ U_ray v α := by
  obtain ⟨x, hx, hmax⟩ := ray_sphere_max v α ha
  rw [hx]
  have hmem : eucl E z ∈ Metric.sphere (0 : BallSpace E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖eucl E z‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; exact hz
    nlinarith [norm_nonneg (eucl E z)]
  exact hmax ⟨eucl E z, hmem⟩

theorem U_ray_pos [Nonempty I] [Nonempty E] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    (α : I → ℝ) (ha : ∀ i, 0 < α i) : 0 < U_ray v α := by
  obtain ⟨z, hz⟩ := (all_nonzero v hv hd).exists
  have hrad : 0 < radiusSq z := by
    obtain ⟨i⟩ := ‹Nonempty I›
    have hne : z ≠ 0 := fun h => hz i (by simp [h, herm, dotProduct])
    have ⟨k, hk⟩ : ∃ k, z k ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨k, mem_univ _, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hk)⟩
  let c := (Real.sqrt (radiusSq z))⁻¹
  let w : E → ℂ := fun j => (c : ℂ) * z j
  have hw_rad : radiusSq w = 1 := by
    simp only [radiusSq, w, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_sum]
    rw [show c ^ 2 = (radiusSq z)⁻¹ by unfold c; rw [inv_pow, Real.sq_sqrt hrad.le]]
    exact inv_mul_cancel₀ hrad.ne'
  have hw_pos : 0 < rayProd v α w := by
    rw [rayProd_scale v α ha c z]
    have hc : 0 < c ^ 2 := by unfold c; positivity
    exact mul_pos (rpow_pos_of_pos hc _)
      (prod_pos fun i _ => rpow_pos_of_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hz i))) _)
  exact hw_pos.trans_le (U_ray_ge v α ha hw_rad)

theorem R_ray_pos [Nonempty I] [Nonempty E] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    (α : I → ℝ) (ha : ∀ i, 0 < α i) : 0 < R_ray v α := by
  unfold R_ray
  have hA : 0 < ∑ i, α i := sum_pos (fun i _ => ha i) univ_nonempty
  have h1 : 0 < (∑ i, α i) ^ (∑ i, α i) := rpow_pos_of_pos hA _
  have h2 : 0 < ∏ i, (α i) ^ (α i) := prod_pos fun i _ => rpow_pos_of_pos (ha i) _
  have h3 := U_ray_pos v hv hd α ha
  positivity

theorem R_ray_isGreatest [Nonempty I] [Nonempty E] (v : I → E → ℂ)
    (α : I → ℝ) (ha : ∀ i, 0 < α i) :
    IsGreatest (weightedSphereSet v α) (R_ray v α) := by
  let A := ∑ i, α i
  have hA : 0 < A := sum_pos (fun i _ => ha i) univ_nonempty
  have hprod_div (z : E → ℂ) :
      (∏ i, (‖herm (v i) z‖ ^ 2 / α i) ^ (α i)) = rayProd v α z / ∏ i, (α i) ^ (α i) := by
    unfold rayProd
    rw [← prod_div_distrib]
    exact prod_congr rfl fun i _ => Real.div_rpow (sq_nonneg _) (ha i).le _
  obtain ⟨x, hx, _⟩ := ray_sphere_max v α ha
  constructor
  · let z : E → ℂ := fun j => ((Real.sqrt A : ℝ) : ℂ) * x.val.ofLp j
    refine ⟨z, ?_, ?_⟩
    · simp only [radiusSq, z, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        ← mul_sum, Real.sq_sqrt hA.le]
      change A * radiusSq x.val.ofLp = A
      rw [unit_radius x, mul_one]
    · rw [hprod_div, rayProd_scale v α ha (Real.sqrt A) x.val.ofLp, Real.sq_sqrt hA.le, ← hx]
      unfold R_ray
      ring
  · rintro _ ⟨z, hz, rfl⟩
    let c := (Real.sqrt A)⁻¹
    let w : E → ℂ := fun j => (c : ℂ) * z j
    have hw_rad : radiusSq w = 1 := by
      simp only [radiusSq, w, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        ← mul_sum]
      change c ^ 2 * radiusSq z = 1
      rw [hz, show c ^ 2 = A⁻¹ by unfold c; rw [inv_pow, Real.sq_sqrt hA.le]]
      exact inv_mul_cancel₀ hA.ne'
    have hz_eq : z = fun j => ((Real.sqrt A : ℝ) : ℂ) * w j := by
      funext j
      simp only [w, c, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hA).ne', Complex.ofReal_one, one_mul]
    rw [hprod_div, hz_eq, rayProd_scale v α ha (Real.sqrt A) w, Real.sq_sqrt hA.le]
    have hle : rayProd v α w ≤ U_ray v α := U_ray_ge v α ha hw_rad
    unfold R_ray
    have hden : 0 < ∏ i, (α i) ^ (α i) := prod_pos fun i _ => rpow_pos_of_pos (ha i) _
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (rpow_pos_of_pos hA _).le) hden.le

theorem area_open_pos [Nonempty E] {S : Set (Dir E)} (hS : IsOpen S) (hne : S.Nonempty) :
    0 < (area E).real S := by
  have hfin : (area E) S ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top _ _) (measure_mono (subset_univ _))
  refine ENNReal.toReal_pos ?_ hfin
  intro hzero
  let Pset : Set (Dir E × Ioi (0 : ℝ)) :=
    S ×ˢ ((Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' Ioo (1 / 2 : ℝ) 2)
  let U : Set (BallSpace E) :=
    (Subtype.val : ({0}ᶜ : Set (BallSpace E)) → BallSpace E) ''
      ((homeomorphUnitSphereProd (BallSpace E)) ⁻¹' Pset)
  have hP_open : IsOpen Pset := hS.prod (isOpen_Ioo.preimage continuous_subtype_val)
  have hU_open : IsOpen U :=
    isOpen_compl_singleton.isOpenMap_subtype_val _
      (hP_open.preimage (homeomorphUnitSphereProd (BallSpace E)).continuous)
  obtain ⟨x0, hx0⟩ := hne
  have hU_ne : U.Nonempty := by
    refine ⟨x0.val, ?_⟩
    have hx0_ne : x0.val ≠ 0 := by
      intro h
      have := mem_sphere_zero_iff_norm.mp x0.property
      simp [h] at this
    refine ⟨⟨x0.val, hx0_ne⟩, ?_, rfl⟩
    refine ⟨?_, ?_⟩
    · change (homeomorphUnitSphereProd (BallSpace E) ⟨x0.val, hx0_ne⟩).1 ∈ S
      have heq : (homeomorphUnitSphereProd (BallSpace E) ⟨x0.val, hx0_ne⟩).1 = x0 := by
        ext
        simp [homeomorphUnitSphereProd, mem_sphere_zero_iff_norm.mp x0.property]
      rwa [heq]
    · change ((homeomorphUnitSphereProd (BallSpace E) ⟨x0.val, hx0_ne⟩).2 : ℝ) ∈ Ioo (1 / 2 : ℝ) 2
      have heq : ((homeomorphUnitSphereProd (BallSpace E) ⟨x0.val, hx0_ne⟩).2 : ℝ) = 1 := by
        simp [homeomorphUnitSphereProd, mem_sphere_zero_iff_norm.mp x0.property]
      rw [heq]
      constructor <;> norm_num
  have hpos : 0 < (planar E) U := hU_open.measure_pos (planar E) hU_ne
  have hmp := (planar E).measurePreserving_homeomorphUnitSphereProd
  have hcomap : (planar E) U =
      ((planar E).comap (Subtype.val : ({0}ᶜ : Set (BallSpace E)) → BallSpace E))
        ((homeomorphUnitSphereProd (BallSpace E)) ⁻¹' Pset) := by
    symm
    exact Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs => isOpen_compl_singleton.measurableSet.subtype_image hs) (planar E)
      ((hP_open.preimage (homeomorphUnitSphereProd (BallSpace E)).continuous).measurableSet)
  have hmeas_U : (planar E) U =
      ((area E).prod (Measure.volumeIoiPow (Module.finrank ℝ (BallSpace E) - 1))) Pset := by
    rw [hcomap, area]
    exact hmp.measure_preimage hP_open.measurableSet.nullMeasurableSet
  rw [hmeas_U, Measure.prod_prod, hzero, zero_mul] at hpos
  exact lt_irrefl 0 hpos

theorem angular_ray_limit [Nonempty I] [Nonempty E] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    (α : I → ℝ) (ha : ∀ i, 0 < α i) :
    Tendsto (fun t : ℝ =>
      Real.log ((∫ x : Dir E, (rayProd v α x.val.ofLp) ^ t ∂area E) /
        (area E).real Set.univ) / t)
      atTop (𝓝 (Real.log (U_ray v α))) := by
  have hμ : 0 < (area E).real Set.univ := area_pos E
  have hU : 0 < U_ray v α := U_ray_pos v hv hd α ha
  obtain ⟨x0, hx0, hmax⟩ := ray_sphere_max v α ha
  have hcont : Continuous (fun x : Dir E => rayProd v α x.val.ofLp) :=
    (rayProd_continuous v α ha).comp ((eucl E).symm.continuous.comp continuous_subtype_val)
  have hint (t : ℝ) (ht : 0 < t) :
      Integrable (fun x : Dir E => (rayProd v α x.val.ofLp) ^ t) (area E) :=
    (hcont.rpow_const fun _ => Or.inr ht.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let c := U_ray v α * Real.exp (-ε / 2)
  have hc_pos : 0 < c := by positivity
  have hc_lt : c < U_ray v α := by
    unfold c
    have : Real.exp (-ε / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  let S : Set (Dir E) := {x | c < rayProd v α x.val.ofLp}
  have hS_open : IsOpen S := isOpen_lt continuous_const hcont
  have hS_ne : S.Nonempty := ⟨x0, by change c < rayProd v α x0.val.ofLp; rw [← hx0]; exact hc_lt⟩
  have hS_pos : 0 < (area E).real S := area_open_pos hS_open hS_ne
  let ratio := (area E).real S / (area E).real Set.univ
  have hratio_pos : 0 < ratio := div_pos hS_pos hμ
  have hlog_ratio : Tendsto (fun t : ℝ => Real.log ratio / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [Metric.tendsto_atTop] at hlog_ratio
  obtain ⟨N, hN⟩ := hlog_ratio (ε / 2) (half_pos hε)
  refine ⟨max N 1, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have htN : N ≤ t := le_trans (le_max_left _ _) ht
  have hupper_int : (∫ x : Dir E, (rayProd v α x.val.ofLp) ^ t ∂area E) ≤
      (area E).real Set.univ * (U_ray v α) ^ t := by
    have hle : ∀ x : Dir E, (rayProd v α x.val.ofLp) ^ t ≤ (U_ray v α) ^ t := fun x =>
      rpow_le_rpow (rayProd_nonneg v α _) (hx0 ▸ hmax x) ht0.le
    calc (∫ x : Dir E, (rayProd v α x.val.ofLp) ^ t ∂area E)
        ≤ ∫ _ : Dir E, (U_ray v α) ^ t ∂area E :=
          integral_mono (hint t ht0) (integrable_const _) hle
      _ = (area E).real Set.univ * (U_ray v α) ^ t := by rw [integral_const, smul_eq_mul]
  have hlower_int : (area E).real S * c ^ t ≤ ∫ x : Dir E, (rayProd v α x.val.ofLp) ^ t ∂area E := by
    have hnn : 0 ≤ᵐ[area E] fun x : Dir E => (rayProd v α x.val.ofLp) ^ t :=
      Eventually.of_forall fun x => rpow_nonneg (rayProd_nonneg v α _) _
    have h1 := setIntegral_le_integral (hint t ht0) hnn (s := S)
    have h2 : (area E).real S * c ^ t ≤ ∫ x in S, (rayProd v α x.val.ofLp) ^ t ∂area E := by
      rw [← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
        (hint t ht0).integrableOn hS_open.measurableSet fun x hx =>
          rpow_le_rpow hc_pos.le (le_of_lt hx) ht0.le
    exact h2.trans h1
  have havg_lo : ratio * c ^ t ≤
      (∫ x : Dir E, (rayProd v α x.val.ofLp) ^ t ∂area E) / (area E).real Set.univ := by
    unfold ratio
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hlower_int hμ.le
  have havg_hi : (∫ x : Dir E, (rayProd v α x.val.ofLp) ^ t ∂area E) / (area E).real Set.univ ≤
      (U_ray v α) ^ t := by
    rw [div_le_iff₀ hμ, mul_comm]
    exact hupper_int
  have havg_pos : 0 < (∫ x : Dir E, (rayProd v α x.val.ofLp) ^ t ∂area E) / (area E).real Set.univ :=
    lt_of_lt_of_le (mul_pos hratio_pos (rpow_pos_of_pos hc_pos _)) havg_lo
  have hlog_hi : Real.log ((∫ x : Dir E, (rayProd v α x.val.ofLp) ^ t ∂area E) / (area E).real Set.univ) / t ≤
      Real.log (U_ray v α) := by
    rw [div_le_iff₀ ht0]
    have := Real.log_le_log havg_pos havg_hi
    rwa [Real.log_rpow hU, mul_comm] at this
  have hlog_lo : Real.log ratio / t + Real.log c ≤
      Real.log ((∫ x : Dir E, (rayProd v α x.val.ofLp) ^ t ∂area E) / (area E).real Set.univ) / t := by
    have := Real.log_le_log (mul_pos hratio_pos (rpow_pos_of_pos hc_pos _)) havg_lo
    rw [Real.log_mul hratio_pos.ne' (rpow_pos_of_pos hc_pos _).ne', Real.log_rpow hc_pos] at this
    rw [← div_le_div_iff_of_pos_right ht0] at this
    have heq : (Real.log ratio + t * Real.log c) / t = Real.log ratio / t + Real.log c := by
      field_simp
    rwa [heq] at this
  have hlogc : Real.log c = Real.log (U_ray v α) - ε / 2 := by
    unfold c
    rw [Real.log_mul hU.ne' (exp_pos _).ne', Real.log_exp]
    ring
  have hN_err := hN t htN
  rw [Real.dist_eq, sub_zero] at hN_err
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [(abs_lt.mp hN_err).1, (abs_lt.mp hN_err).2]

theorem rayLog_eq_log_Q_ray [Nonempty I] [Nonempty E] (v : I → E → ℂ) (α : I → ℝ) (t : ℝ) :
    rayLog v α t = Real.log (Q_ray v α t) := by
  rw [rayLog, ray_weight_eq, ← mixedMass, Q_ray]

theorem rayLog_div_limit [Nonempty I] [Nonempty E] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    (α : I → ℝ) (ha : ∀ i, 0 < α i) :
    Tendsto (fun t : ℝ => rayLog v α t / t) atTop (𝓝 (Real.log (R_ray v α))) := by
  let A := ∑ i, α i
  have hA : 0 < A := sum_pos (fun i _ => ha i) univ_nonempty
  have hd_pos : (0 : ℝ) < Fintype.card E := by positivity
  have h1 := GammaAsymp.tendsto_log_Gamma_prefactor hd_pos α ha
  have h2 := angular_ray_limit v hv hd α ha
  have hsum := h1.add h2
  have hlim : Real.log (A ^ A / ∏ i, (α i) ^ (α i)) + Real.log (U_ray v α) =
      Real.log (R_ray v α) := by
    rw [← Real.log_mul (div_pos (rpow_pos_of_pos hA _)
        (prod_pos fun i _ => rpow_pos_of_pos (ha i) _)).ne' (U_ray_pos v hv hd α ha).ne']
    rfl
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hpol : mixedMass v (fun i => t * α i) =
      (Real.Gamma (Fintype.card E + t * A) / Real.Gamma (Fintype.card E)) *
        ((∫ x : Dir E, (rayProd v α x.val.ofLp) ^ t ∂area E) / (area E).real Set.univ) :=
    polar_ray_moment v α ha ht.le
  have hgam_pos : 0 < Real.Gamma (Fintype.card E + t * A) / Real.Gamma (Fintype.card E) :=
    div_pos (Gamma_pos_of_pos (by positivity)) (Gamma_pos_of_pos hd_pos)
  have hprod_pos : 0 < ∏ i, Real.Gamma (1 + t * α i) :=
    prod_pos fun i _ => Gamma_pos_of_pos (by linarith [mul_pos ht (ha i)])
  have hmass_pos : 0 < mixedMass v (fun i => t * α i) :=
    mixed_pos v hv hd (fun i => t * α i) fun i => (mul_pos ht (ha i)).le
  have havg_pos : 0 < (∫ x : Dir E, (rayProd v α x.val.ofLp) ^ t ∂area E) /
      (area E).real Set.univ := by
    have : 0 < (Real.Gamma (Fintype.card E + t * A) / Real.Gamma (Fintype.card E)) *
        ((∫ x : Dir E, (rayProd v α x.val.ofLp) ^ t ∂area E) / (area E).real Set.univ) := by
      rwa [← hpol]
    exact pos_of_mul_pos_right this hgam_pos.le
  rw [rayLog_eq_log_Q_ray, Q_ray, hpol,
    Real.log_div (mul_pos hgam_pos havg_pos).ne' hprod_pos.ne',
    Real.log_mul hgam_pos.ne' havg_pos.ne',
    Real.log_prod fun i _ => (Gamma_pos_of_pos (by linarith [mul_pos ht (ha i)])).ne']
  ring

theorem Q_ray_pos [Nonempty I] [Nonempty E] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    (α : I → ℝ) (ha : ∀ i, 0 < α i) {t : ℝ} (ht : 0 ≤ t) :
    0 < Q_ray v α t := by
  unfold Q_ray
  exact div_pos (mixed_pos v hv hd _ fun i => mul_nonneg ht (ha i).le)
    (prod_pos fun i _ => Gamma_pos_of_pos (by linarith [mul_nonneg ht (ha i).le]))

theorem Q_ray_zero [Nonempty I] [Nonempty E] (v : I → E → ℂ) (α : I → ℝ) :
    Q_ray v α 0 = 1 := by
  unfold Q_ray mixedMass productWeight
  simp [gauss_total]

theorem weighted_sphere_upper [DecidableEq I] [Nonempty I] [Nonempty E]
    {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    (α : I → ℝ) (ha : ∀ i, 0 < α i) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) :
    Q_ray v α b ≤ R_ray v α ^ (b - a) * Q_ray v α a ∧
      (Q_ray v α b = R_ray v α ^ (b - a) * Q_ray v α a ↔ Diag M) := by
  have hconv := convex_ray v hv hd α ha
  have hlim := rayLog_div_limit v hv hd α ha
  have hR := R_ray_pos v hv hd α ha
  have hQa := Q_ray_pos v hv hd α ha ha0
  have hQb := Q_ray_pos v hv hd α ha (ha0.trans hab.le)
  have hsec_le (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) :
      (rayLog v α y - rayLog v α x) / (y - x) ≤ Real.log (R_ray v α) := by
    have htend : Tendsto (fun t : ℝ => (rayLog v α t - rayLog v α y) / (t - y))
        atTop (𝓝 (Real.log (R_ray v α))) := by
      have hsub1 : Tendsto (fun t : ℝ => (rayLog v α t / t - rayLog v α y / t) / (1 - y / t))
          atTop (𝓝 ((Real.log (R_ray v α) - 0) / (1 - 0))) :=
        (hlim.sub (tendsto_const_nhds.div_atTop tendsto_id)).div
          (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num)
      simp only [sub_zero, div_one] at hsub1
      refine hsub1.congr' ?_
      filter_upwards [eventually_gt_atTop (max y 0)] with t ht
      have ht0 : 0 < t := lt_of_le_of_lt (le_max_right _ _) ht
      have hty : y < t := lt_of_le_of_lt (le_max_left _ _) ht
      have hne : t - y ≠ 0 := by linarith
      field_simp
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_gt_atTop y] with t ht
    have h1 := hconv.secant_mono hx (hx.trans hxy.le) (hx.trans (hxy.trans ht).le)
      hxy.ne' (hxy.trans ht).ne' ht.le
    have h2 := hconv.secant_mono (hx.trans (hxy.trans ht).le) hx (hx.trans hxy.le)
      (hxy.trans ht).ne (sub_ne_zero.mp (by linarith)) hxy.le
    have hflip : (rayLog v α x - rayLog v α t) / (x - t) = (rayLog v α t - rayLog v α x) / (t - x) := by
      have : x - t ≠ 0 := by linarith
      have : t - x ≠ 0 := by linarith
      field_simp; ring
    have hflip2 : (rayLog v α y - rayLog v α t) / (y - t) = (rayLog v α t - rayLog v α y) / (t - y) := by
      have : y - t ≠ 0 := by linarith
      have : t - y ≠ 0 := by linarith
      field_simp; ring
    rw [hflip, hflip2] at h2
    exact h1.trans h2
  have hlog_le : rayLog v α b - rayLog v α a ≤ (b - a) * Real.log (R_ray v α) := by
    have := hsec_le a b ha0 hab
    rwa [div_le_iff₀ (sub_pos.mpr hab), mul_comm] at this
  have hmain : Q_ray v α b ≤ R_ray v α ^ (b - a) * Q_ray v α a := by
    rw [← Real.log_le_log_iff hQb (mul_pos (rpow_pos_of_pos hR _) hQa),
      Real.log_mul (rpow_pos_of_pos hR _).ne' hQa.ne', Real.log_rpow hR,
      ← rayLog_eq_log_Q_ray, ← rayLog_eq_log_Q_ray]
    linarith
  refine ⟨hmain, ⟨fun heq => ?_, fun hdiag => ?_⟩⟩
  · by_contra hnd
    have hc1 : ContinuousOn (rayLog v α) (Icc a b) :=
      (ray_continuous v hv hd α ha).mono fun _ hx => ha0.trans hx.1
    have hd1 : DifferentiableOn ℝ (rayLog v α) (Ioo a b) := fun x hx =>
      (ray_smooth v hv hd α ha (ha0.trans_lt hx.1)).differentiableAt.differentiableWithinAt
    obtain ⟨ξ1, hξ1, he1⟩ := exists_deriv_eq_slope (rayLog v α) hab hc1 hd1
    have hc2 : ContinuousOn (rayLog v α) (Icc b (b + 1)) :=
      (ray_continuous v hv hd α ha).mono fun _ hx => (ha0.trans hab.le).trans hx.1
    have hd2 : DifferentiableOn ℝ (rayLog v α) (Ioo b (b + 1)) := fun x hx =>
      (ray_smooth v hv hd α ha ((ha0.trans hab.le).trans_lt hx.1)).differentiableAt.differentiableWithinAt
    obtain ⟨ξ2, hξ2, he2⟩ := exists_deriv_eq_slope (rayLog v α) (by linarith : b < b + 1) hc2 hd2
    have hξ1_pos : 0 < ξ1 := ha0.trans_lt hξ1.1
    have hξ12 : ξ1 < ξ2 := hξ1.2.trans hξ2.1
    have hmono : StrictMonoOn (deriv (rayLog v α)) (Ioi 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
      · intro x hx
        exact ((ray_smooth v hv hd α ha hx).deriv.continuousAt).continuousWithinAt
      · rw [isOpen_Ioi.interior_eq]
        intro x hx
        have h2 := ((unified_ray_theorem v hv hd α ha).2.2.2.2 x hx).2.2.2 hnd
        have h2' : 0 < iteratedDeriv 2 (rayLog v α) x := h2.1.trans h2.2
        rwa [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one] at h2'
    have hlt_d : deriv (rayLog v α) ξ1 < deriv (rayLog v α) ξ2 :=
      hmono hξ1_pos (hξ1_pos.trans hξ12) hξ12
    have hle2 := hsec_le b (b + 1) (ha0.trans hab.le) (by linarith)
    rw [he1, he2] at hlt_d
    have hlt_log : rayLog v α b - rayLog v α a < (b - a) * Real.log (R_ray v α) := by
      have : (rayLog v α b - rayLog v α a) / (b - a) < Real.log (R_ray v α) := hlt_d.trans_le hle2
      rwa [div_lt_iff₀ (sub_pos.mpr hab), mul_comm] at this
    have heq_log := congrArg Real.log heq
    rw [Real.log_mul (rpow_pos_of_pos hR _).ne' hQa.ne', Real.log_rpow hR,
      ← rayLog_eq_log_Q_ray, ← rayLog_eq_log_Q_ray] at heq_log
    linarith
  · have hlin (t : ℝ) (ht : 0 ≤ t) := ray_diagonal v hv hd α hdiag ha ht
    have hR_log : Real.log (R_ray v α) = ∑ i, α i * Real.log (M i i).re := by
      have hconst : Tendsto (fun t : ℝ => rayLog v α t / t) atTop
          (𝓝 (∑ i, α i * Real.log (M i i).re)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [hlin t ht.le, mul_div_cancel_left₀ _ ht.ne']
      exact tendsto_nhds_unique hlim hconst
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr hQb) (Set.mem_Ioi.mpr (mul_pos (rpow_pos_of_pos hR _) hQa))
    rw [Real.log_mul (rpow_pos_of_pos hR _).ne' hQa.ne', Real.log_rpow hR,
      ← rayLog_eq_log_Q_ray, ← rayLog_eq_log_Q_ray, hlin b (ha0.trans hab.le), hlin a ha0, hR_log]
    ring

theorem circle_avg_log_norm {a b : ℂ} (ha : a ≠ 0) (hne : ‖a‖ ≠ ‖b‖) :
    (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Real.log ‖a + Complex.exp (θ * Complex.I) * b‖ =
      Real.log (max ‖a‖ ‖b‖) := by
  by_cases hb : b = 0
  · subst hb
    simp only [mul_zero, add_zero, norm_zero, max_eq_left (norm_nonneg a),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [Real.pi_pos.ne']
  have h1 := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog
    (a := -a / b) (c := 0) (R := 1) one_ne_zero
  simp only [Real.log_one, zero_add, inv_one, one_mul, zero_sub, norm_neg, norm_div] at h1
  have hnorm_eq : ∀ z : ℂ, ‖a + z * b‖ = ‖b‖ * ‖z - (-a / b)‖ := by
    intro z
    rw [← norm_mul]
    congr 1
    field_simp [hb]
    ring
  have hsub_ne : ∀ θ : ℝ, ‖circleMap 0 1 θ - (-a / b)‖ ≠ 0 := by
    intro θ h0
    have heq : circleMap 0 1 θ = -a / b := sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hnorm := congrArg norm heq
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I,
      norm_div, norm_neg] at hnorm
    have := (eq_div_iff (norm_ne_zero_iff.mpr hb)).mp hnorm
    rw [one_mul] at this
    exact hne this.symm
  have hlog_eq : ∀ θ : ℝ, Real.log ‖a + Complex.exp (θ * Complex.I) * b‖ =
      Real.log ‖b‖ + Real.log ‖circleMap 0 1 θ - (-a / b)‖ := by
    intro θ
    have hcm : circleMap 0 1 θ = Complex.exp (θ * Complex.I) := by simp [circleMap]
    rw [← hcm, hnorm_eq]
    exact Real.log_mul (norm_ne_zero_iff.mpr hb) (hsub_ne θ)
  have hint_const : IntervalIntegrable (fun _ : ℝ => Real.log ‖b‖) volume 0 (2 * π) :=
    intervalIntegrable_const
  have hint_log : IntervalIntegrable (fun θ : ℝ => Real.log ‖circleMap 0 1 θ - (-a / b)‖)
      volume 0 (2 * π) := by
    have hcont : Continuous (fun θ : ℝ => Real.log ‖circleMap 0 1 θ - (-a / b)‖) :=
      Continuous.log (by unfold circleMap; fun_prop) hsub_ne
    exact hcont.intervalIntegrable _ _
  have havg_eq : (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
      Real.log ‖circleMap 0 1 θ - (-a / b)‖ =
      circleAverage (fun z : ℂ => Real.log ‖z - (-a / b)‖) 0 1 := by
    rw [Real.circleAverage_def, smul_eq_mul]
  calc (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Real.log ‖a + Complex.exp (θ * Complex.I) * b‖
      = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
          (Real.log ‖b‖ + Real.log ‖circleMap 0 1 θ - (-a / b)‖) := by
        congr 1
        refine intervalIntegral.integral_congr fun θ _ => hlog_eq θ
    _ = (2 * π)⁻¹ * ((∫ _ in (0 : ℝ)..(2 * π), Real.log ‖b‖) +
          ∫ θ in (0 : ℝ)..(2 * π), Real.log ‖circleMap 0 1 θ - (-a / b)‖) := by
        rw [intervalIntegral.integral_add hint_const hint_log]
    _ = Real.log ‖b‖ + circleAverage (fun z : ℂ => Real.log ‖z - (-a / b)‖) 0 1 := by
        rw [mul_add, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ (mul_pos two_pos Real.pi_pos).ne', one_mul, havg_eq]
    _ = Real.log ‖b‖ + posLog (‖a‖ / ‖b‖) := by rw [h1]
    _ = Real.log (max ‖a‖ ‖b‖) := by
        rw [Real.posLog_def]
        change Real.log ‖b‖ + max 0 (Real.log (‖a‖ / ‖b‖)) = _
        rw [Real.log_div (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]
        rcases le_total ‖a‖ ‖b‖ with hle | hle
        · rw [max_eq_right hle, max_eq_left (sub_nonpos.mpr
            (Real.log_le_log (norm_pos_iff.mpr ha) hle)), add_zero]
        · rw [max_eq_left hle, max_eq_right (sub_nonneg.mpr
            (Real.log_le_log (norm_pos_iff.mpr hb) hle)), add_sub_cancel]

theorem circle_avg_prod_ge (a b : I → ℂ) (α : I → ℝ) (ha : ∀ i, 0 < α i)
    (ha0 : ∀ i, a i ≠ 0) (hne : ∀ i, ‖a i‖ ≠ ‖b i‖) :
    (∏ i, (‖a i‖ ^ 2) ^ (α i)) ≤
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        ∏ i, (‖a i + Complex.exp (θ * Complex.I) * b i‖ ^ 2) ^ (α i) ∧
    ((∃ i, ‖a i‖ < ‖b i‖) →
      (∏ i, (‖a i‖ ^ 2) ^ (α i)) <
        (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
          ∏ i, (‖a i + Complex.exp (θ * Complex.I) * b i‖ ^ 2) ^ (α i)) := by
  let μ : Measure ℝ := ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Ioc (0 : ℝ) (2 * π))
  have h2pi : 0 < 2 * π := mul_pos two_pos Real.pi_pos
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc,
      sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.mpr h2pi.le), inv_mul_cancel₀ h2pi.ne',
      ENNReal.ofReal_one]
  let g (θ : ℝ) : ℝ := ∑ i, 2 * α i * Real.log ‖a i + Complex.exp (θ * Complex.I) * b i‖
  have hpos_i (i : I) (θ : ℝ) : 0 < ‖a i + Complex.exp (θ * Complex.I) * b i‖ := by
    rw [norm_pos_iff]
    intro h0
    have heq : a i = -(Complex.exp (θ * Complex.I) * b i) := eq_neg_of_add_eq_zero_left h0
    have hnorm := congrArg norm heq
    rw [norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at hnorm
    exact hne i hnorm
  have hg_cont : Continuous g := by
    unfold g
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    exact Continuous.log (by fun_prop) fun θ => (hpos_i i θ).ne'
  have hg_int : Integrable g μ := by
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact (hg_cont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hexpg_int : Integrable (Real.exp ∘ g) μ := by
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact ((Real.continuous_exp.comp hg_cont).continuousOn.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hjensen : Real.exp (∫ θ, g θ ∂μ) ≤ ∫ θ, Real.exp (g θ) ∂μ :=
    convexOn_exp.map_integral_le continuousOn_exp isClosed_univ (Eventually.of_forall fun _ => trivial)
      hg_int hexpg_int
  have hmu_int (f : ℝ → ℝ) : (∫ θ, f θ ∂μ) = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), f θ := by
    simp only [μ, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr h2pi.le), smul_eq_mul,
      intervalIntegral.integral_of_le h2pi.le]
  have hexp_eq (θ : ℝ) :
      Real.exp (g θ) = ∏ i, (‖a i + Complex.exp (θ * Complex.I) * b i‖ ^ 2) ^ (α i) := by
    unfold g
    rw [Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    have hp := hpos_i i θ
    rw [Real.rpow_def_of_pos (sq_pos_of_pos hp), Real.log_pow]
    congr 1
    ring
  have hint_g : (∫ θ, g θ ∂μ) = ∑ i, 2 * α i * Real.log (max ‖a i‖ ‖b i‖) := by
    rw [hmu_int]
    have hcont_i (i : I) : IntervalIntegrable
        (fun θ => 2 * α i * Real.log ‖a i + Complex.exp (θ * Complex.I) * b i‖)
        volume 0 (2 * π) :=
      (continuous_const.mul (Continuous.log (by fun_prop) fun θ => (hpos_i i θ).ne')).intervalIntegrable _ _
    simp only [g, intervalIntegral.integral_finsetSum fun i _ => hcont_i i, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, mul_left_comm, circle_avg_log_norm (ha0 i) (hne i)]
  have hexp_max : Real.exp (∫ θ, g θ ∂μ) = ∏ i, (max ‖a i‖ ‖b i‖ ^ 2) ^ (α i) := by
    rw [hint_g, Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    have hm : 0 < max ‖a i‖ ‖b i‖ := lt_of_lt_of_le (norm_pos_iff.mpr (ha0 i)) (le_max_left _ _)
    rw [Real.rpow_def_of_pos (sq_pos_of_pos hm), Real.log_pow]
    congr 1
    ring
  rw [hexp_max] at hjensen
  simp_rw [hexp_eq] at hjensen
  rw [hmu_int] at hjensen
  have hle_prod : (∏ i, (‖a i‖ ^ 2) ^ (α i)) ≤ ∏ i, (max ‖a i‖ ‖b i‖ ^ 2) ^ (α i) := by
    refine Finset.prod_le_prod₀ (fun i _ => rpow_nonneg (sq_nonneg _) _) fun i _ => ?_
    exact rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2) (ha i).le
  refine ⟨hle_prod.trans hjensen, fun ⟨i0, hi0⟩ => ?_⟩
  have hlt_prod : (∏ i, (‖a i‖ ^ 2) ^ (α i)) < ∏ i, (max ‖a i‖ ‖b i‖ ^ 2) ^ (α i) := by
    have hpos_a (i : I) : 0 < (‖a i‖ ^ 2) ^ (α i) :=
      rpow_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr (ha0 i))) _
    have hlt_i0 : (‖a i0‖ ^ 2) ^ (α i0) < (max ‖a i0‖ ‖b i0‖ ^ 2) ^ (α i0) := by
      rw [max_eq_right hi0.le]
      exact Real.rpow_lt_rpow (sq_nonneg _) (sq_lt_sq' (by linarith [norm_nonneg (a i0)]) hi0) (ha i0)
    have hprod_erase : (∏ i ∈ univ.erase i0, (‖a i‖ ^ 2) ^ (α i)) ≤
        ∏ i ∈ univ.erase i0, (max ‖a i‖ ‖b i‖ ^ 2) ^ (α i) :=
      Finset.prod_le_prod₀ (fun i _ => (hpos_a i).le) fun i _ =>
        rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2) (ha i).le
    rw [← Finset.mul_prod_erase univ _ (mem_univ i0), ← Finset.mul_prod_erase univ _ (mem_univ i0)]
    have hpos_rest : 0 < ∏ i ∈ univ.erase i0, (‖a i‖ ^ 2) ^ (α i) := prod_pos fun i _ => hpos_a i
    have hpos_i0_max : 0 < (max ‖a i0‖ ‖b i0‖ ^ 2) ^ (α i0) := (hpos_a i0).trans hlt_i0
    exact (mul_lt_mul_of_pos_right hlt_i0 hpos_rest).trans_le
      (mul_le_mul_of_nonneg_left hprod_erase hpos_i0_max.le)
  exact hlt_prod.trans_le hjensen

theorem weighted_sphere_lower [DecidableEq I] [Nonempty I] [Nonempty E]
    {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    (α : I → ℝ) (ha : ∀ i, 0 < α i) :
    let A := ∑ i, α i
    Real.Gamma (1 + A) * U_ray v α ≤ mixedMass v α ∧
      (Real.Gamma (1 + A) * U_ray v α = mixedMass v α ↔ M.rank = 1) := by
  intro A
  have hA : 0 < A := sum_pos (fun i _ => ha i) univ_nonempty
  obtain ⟨x0, hx0, _⟩ := ray_sphere_max v α ha
  have hU_pos : 0 < U_ray v α := U_ray_pos v hv hd α ha
  let e0 : E → ℂ := x0.val.ofLp
  have he0_rad : radiusSq e0 = 1 := unit_radius x0
  have he0_val : ∀ i, herm (v i) e0 ≠ 0 := by
    intro i hi
    have : rayProd v α e0 = 0 := by
      unfold rayProd
      exact prod_eq_zero (mem_univ i) (by simp [hi, Real.zero_rpow (ha i).ne'])
    linarith [hx0]
  obtain ⟨k0⟩ := ‹Nonempty E›
  let std : E → ℂ := fun j => if j = k0 then 1 else 0
  have hstd_rad : radiusSq std = 1 := by
    unfold radiusSq
    rw [sum_eq_single k0]
    · simp [std]
    · intro k _ hk; simp [std, hk]
    · simp
  have hpair : herm e0 e0 = herm std std := by
    rw [herm_self, herm_self, he0_rad, hstd_rad]
  obtain ⟨T, hTe0, hTiso, _⟩ := align_pair e0 std hpair
  let w : I → E → ℂ := fun i => T (v i)
  have hw_gram (i j : I) : M i j = ∑ x, star (w i x) * w j x := by
    change M i j = herm (T (v i)) (T (v j))
    rw [hTiso]
    exact hv i j
  have hw_k0 (i : I) : herm (w i) std = herm (v i) e0 := by
    rw [← hTe0]; exact hTiso (v i) e0
  have hw_k0_val (i : I) : star (w i k0) = herm (v i) e0 := by
    have : herm (w i) std = star (w i k0) := by
      change (∑ j, star (w i j) * std j) = _
      rw [sum_eq_single k0]
      · simp [std]
      · intro b _ hb; simp [std, hb]
      · simp
    rw [← this, hw_k0]
  have hw_mass : mixedMass w α = mixedMass v α := mixed_gram w v hw_gram hv α
  rw [← hw_mass]
  let E' := {j : E // j ≠ k0}
  let sumEquiv : Unit ⊕ E' ≃ E :=
    { toFun := Sum.elim (fun _ => k0) Subtype.val
      invFun := fun j => if h : j = k0 then Sum.inl () else Sum.inr ⟨j, h⟩
      left_inv := fun x => by cases x with | inl u => simp | inr y => simp [y.property]
      right_inv := fun j => by by_cases h : j = k0 <;> simp [h] }
  let split (ξ : ℂ) (ζ : E' → ℂ) : E → ℂ := fun j => if h : j = k0 then ξ else ζ ⟨j, h⟩
  let e1 : (E → ℂ) ≃ᵐ (Unit ⊕ E' → ℂ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : E => ℂ) sumEquiv).symm
  let e2 : (Unit ⊕ E' → ℂ) ≃ᵐ (Unit → ℂ) × (E' → ℂ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ E' => ℂ)
  let e3 : (Unit → ℂ) × (E' → ℂ) ≃ᵐ ℂ × (E' → ℂ) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.piUnique (fun _ : Unit => ℂ))
      (MeasurableEquiv.refl (E' → ℂ))
  let eEquiv : (E → ℂ) ≃ᵐ ℂ × (E' → ℂ) := (e1.trans e2).trans e3
  have hmp_split : MeasurePreserving eEquiv volume (volume.prod volume) := by
    have h1 : MeasurePreserving e1 volume volume :=
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ : E => (volume : Measure ℂ)) sumEquiv).symm
    have h2 : MeasurePreserving e2 volume (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Unit ⊕ E' => ℂ)).symm
    have h3 : MeasurePreserving e3 (volume.prod volume) (volume.prod volume) :=
      (MeasureTheory.volume_preserving_piUnique (fun _ : Unit => ℂ)).prod (MeasurePreserving.id volume)
    exact h3.comp (h2.comp h1)
  have heEquiv_symm (p : ℂ × (E' → ℂ)) : eEquiv.symm p = split p.1 p.2 := by
    rw [MeasurableEquiv.symm_apply_eq]
    ext
    · change p.1 = split p.1 p.2 (sumEquiv (Sum.inl ()))
      simp [sumEquiv, split]
    · rename_i y
      change p.2 y = split p.1 p.2 (sumEquiv (Sum.inr y))
      simp [sumEquiv, split, y.property]
  let a (ξ : ℂ) (i : I) : ℂ := star (w i k0) * ξ
  let b (ζ : E' → ℂ) (i : I) : ℂ := ∑ j : E', star (w i j.val) * ζ j
  have hherm_split (ξ : ℂ) (ζ : E' → ℂ) (i : I) :
      herm (w i) (split ξ ζ) = a ξ i + b ζ i := by
    unfold herm dotProduct
    simp only [Pi.star_apply]
    rw [← Fintype.sum_equiv sumEquiv (fun x => star (w i (sumEquiv x)) * split ξ ζ (sumEquiv x))
      (fun j => star (w i j) * split ξ ζ j) (fun _ => rfl), Fintype.sum_sum_type,
      Fintype.sum_unique]
    congr 1
    · simp [sumEquiv, a, split]
    · dsimp only [b]
      refine sum_congr rfl fun j _ => ?_
      simp [sumEquiv, split, j.property]
  have hgauss_split (ξ : ℂ) (ζ : E' → ℂ) :
      gauss (split ξ ζ) = density ξ * gauss ζ := by
    unfold gauss
    rw [← Fintype.prod_equiv sumEquiv (fun x => density (split ξ ζ (sumEquiv x)))
      (fun j => density (split ξ ζ j)) (fun _ => rfl), Fintype.prod_sum_type,
      Fintype.prod_unique]
    congr 1
    · simp [sumEquiv, split]
    · refine prod_congr rfl fun j _ => ?_
      simp [sumEquiv, split, j.property]
  let rot (θ : ℝ) : (E → ℂ) →ₗ[ℂ] (E → ℂ) :=
    { toFun := fun z j => if j = k0 then z j else Complex.exp (θ * Complex.I) * z j
      map_add' := fun x y => by funext j; by_cases hj : j = k0 <;> simp [hj, mul_add]
      map_smul' := fun c x => by funext j; by_cases hj : j = k0 <;> simp [hj, mul_left_comm] }
  have hrot_iso (θ : ℝ) (x y : E → ℂ) : herm (rot θ x) (rot θ y) = herm x y := by
    unfold herm dotProduct
    refine sum_congr rfl fun j _ => ?_
    simp only [rot, LinearMap.coe_mk, AddHom.coe_mk, Pi.star_apply]
    by_cases hj : j = k0
    · simp [hj]
    · simp only [hj, ite_false]
      have hu : star (Complex.exp (θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
        rw [norm_square, Complex.norm_exp_ofReal_mul_I]
        simp
      rw [star_mul]
      calc star (x j) * star (Complex.exp (θ * Complex.I)) * (Complex.exp (θ * Complex.I) * y j)
          = (star (Complex.exp (θ * Complex.I)) * Complex.exp (θ * Complex.I)) * (star (x j) * y j) := by ring
        _ = star (x j) * y j := by rw [hu, one_mul]
  have hrot_split (θ : ℝ) (ξ : ℂ) (ζ : E' → ℂ) :
      rot θ (split ξ ζ) = split ξ (fun j => Complex.exp (θ * Complex.I) * ζ j) := by
    funext j
    simp only [rot, LinearMap.coe_mk, AddHom.coe_mk, split]
    split <;> rfl
  have hmass_rot (θ : ℝ) :
      mixedMass w α = ∫ p : ℂ × (E' → ℂ),
        density p.1 * gauss p.2 *
          ∏ i, (‖a p.1 i + Complex.exp (θ * Complex.I) * b p.2 i‖ ^ 2) ^ (α i) := by
    rw [mixedMass, ← herm_integral (rot θ) (hrot_iso θ) (productWeight w α),
      ← hmp_split.symm.integral_comp eEquiv.symm.measurableEmbedding, Measure.volume_eq_prod]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only [Function.comp_apply]
    rw [heEquiv_symm, hrot_split, productWeight, hgauss_split p.1 (fun j => Complex.exp (θ * Complex.I) * p.2 j)]
    have hgd : gauss (fun j : E' => Complex.exp (θ * Complex.I) * p.2 j) = gauss p.2 := by
      unfold gauss density
      refine prod_congr rfl fun j _ => ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hgd]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [hherm_split p.1 (fun j => Complex.exp (θ * Complex.I) * p.2 j) i]
    congr 2
    simp only [b, mul_sum, mul_left_comm]
  have h2pi : 0 < 2 * π := mul_pos two_pos Real.pi_pos
  let K (p : ℂ × (E' → ℂ)) (θ : ℝ) : ℝ :=
    density p.1 * gauss p.2 *
      ∏ i, (‖a p.1 i + Complex.exp (θ * Complex.I) * b p.2 i‖ ^ 2) ^ (α i)
  have hK_nn (p : ℂ × (E' → ℂ)) (θ : ℝ) : 0 ≤ K p θ :=
    mul_nonneg (mul_nonneg (by unfold density; positivity) (gauss_nonneg _))
      (prod_nonneg fun _ _ => rpow_nonneg (sq_nonneg _) _)
  have hK_cont : Continuous (fun q : ℝ × (ℂ × (E' → ℂ)) => K q.2 q.1) := by
    dsimp only [K, a, b]
    unfold gauss density
    refine Continuous.mul (Continuous.mul (by fun_prop) (by fun_prop)) ?_
    refine continuous_finsetProd _ fun i _ => ?_
    have hnorm : Continuous (fun q : ℝ × (ℂ × (E' → ℂ)) =>
        ‖star (w i k0) * q.2.1 + Complex.exp (q.1 * Complex.I) *
          ∑ j : E', star (w i j.val) * q.2.2 j‖ ^ 2) := by fun_prop
    exact hnorm.rpow_const fun _ => Or.inr (ha i).le
  have hK_int_prod : Integrable (fun q : ℝ × (ℂ × (E' → ℂ)) => K q.2 q.1)
      ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume) := by
    rw [integrable_prod_iff hK_cont.aestronglyMeasurable]
    constructor
    · refine Eventually.of_forall fun θ => ?_
      have h1 : Integrable (productWeight w α) volume :=
        product_integrable w hw_gram hd α fun i => (ha i).le
      have hrot_int : Integrable (fun z => productWeight w α (rot θ z)) volume := by
        let hL := (rot θ).restrictScalars ℝ
        have hinj : Function.Injective hL := by
          intro x y h
          have he : rot θ (x - y) = 0 := by
            rw [map_sub]; exact sub_eq_zero.mpr (show rot θ x = rot θ y from h)
          have h0 : herm (x - y) (x - y) = 0 := by rw [← hrot_iso θ, he, herm, dotProduct_zero]
          exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp h0)
        have hdet : LinearMap.det hL ≠ 0 := fun h =>
          (LinearMap.range_lt_top_of_det_eq_zero h).ne
            (LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective hinj))
        let eL := (hL.equivOfDetNeZero hdet).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
        have hmeas : Measure.map eL volume =
            ENNReal.ofReal |(LinearMap.det hL)⁻¹| • volume :=
          Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
        have hi' : Integrable (productWeight w α) (Measure.map eL volume) := by
          rw [hmeas]
          exact h1.smul_measure ENNReal.ofReal_ne_top
        exact (integrable_map_equiv eL (productWeight w α)).mp hi'
      have hcomp := (hmp_split.symm.integrable_comp_emb eEquiv.symm.measurableEmbedding).mpr hrot_int
      rw [← Measure.volume_eq_prod] at hcomp
      refine hcomp.congr (Eventually.of_forall fun p => ?_)
      change productWeight w α (rot θ (eEquiv.symm p)) = K p θ
      rw [heEquiv_symm, hrot_split, productWeight, hgauss_split p.1 (fun j => Complex.exp (θ * Complex.I) * p.2 j)]
      have hgd : gauss (fun j : E' => Complex.exp (θ * Complex.I) * p.2 j) = gauss p.2 := by
        unfold gauss density
        refine prod_congr rfl fun j _ => ?_
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [hgd]
      dsimp only [K]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      rw [hherm_split p.1 (fun j => Complex.exp (θ * Complex.I) * p.2 j) i]
      congr 2
      simp only [b, mul_sum, mul_left_comm]
    · have hconst_eq : (fun θ : ℝ => ∫ p, ‖K p θ‖) = fun _ => mixedMass w α := by
        funext θ
        simp_rw [Real.norm_of_nonneg (hK_nn _ _)]
        exact (hmass_rot θ).symm
      rw [hconst_eq]
      exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  let avgK (p : ℂ × (E' → ℂ)) : ℝ :=
    density p.1 * gauss p.2 *
      ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        ∏ i, (‖a p.1 i + Complex.exp (θ * Complex.I) * b p.2 i‖ ^ 2) ^ (α i))
  have havg_int : Integrable avgK volume := by
    have hswap := hK_int_prod.integral_prod_right
    refine (hswap.const_mul (2 * π)⁻¹).congr (Eventually.of_forall fun p => ?_)
    dsimp only [avgK, K]
    rw [← intervalIntegral.integral_of_le h2pi.le, intervalIntegral.integral_const_mul]
    ring
  have hmass_avg : mixedMass w α = ∫ p : ℂ × (E' → ℂ), avgK p := by
    have h1 : mixedMass w α = (2 * π)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π), ∫ p, K p θ := by
      have hcongr : (fun θ : ℝ => ∫ p, K p θ) = fun _ => mixedMass w α :=
        funext fun θ => (hmass_rot θ).symm
      rw [hcongr, setIntegral_const, Real.volume_real_Ioc_of_le h2pi.le, sub_zero, smul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ h2pi.ne', one_mul]
    rw [h1, integral_integral_swap hK_int_prod, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only [avgK, K]
    rw [← intervalIntegral.integral_of_le h2pi.le, intervalIntegral.integral_const_mul]
    ring
  let base (p : ℂ × (E' → ℂ)) : ℝ :=
    density p.1 * gauss p.2 * ((‖p.1‖ ^ 2) ^ A * U_ray v α)
  have hbase_int : Integrable base volume := by
    have h1 : Integrable (fun ξ : ℂ => density ξ * (‖ξ‖ ^ 2) ^ A) volume := by
      apply Integrable.of_integral_ne_zero
      rw [shifted_gamma (by linarith)]
      exact (Gamma_pos_of_pos (by linarith)).ne'
    have h2 : Integrable (fun ζ : E' → ℂ => gauss ζ) volume := by
      apply Integrable.of_integral_ne_zero
      rw [gauss_total]; exact one_ne_zero
    have h3 : Integrable (fun p : ℂ × (E' → ℂ) =>
        (density p.1 * (‖p.1‖ ^ 2) ^ A) * gauss p.2) volume := by
      rw [Measure.volume_eq_prod]
      exact h1.mul_prod h2
    refine (h3.mul_const (U_ray v α)).congr (Eventually.of_forall fun p => ?_)
    dsimp only [base]; ring
  have hbase_eq : (∫ p : ℂ × (E' → ℂ), base p) = Real.Gamma (1 + A) * U_ray v α := by
    have heq : base = fun p : ℂ × (E' → ℂ) =>
        ((density p.1 * (‖p.1‖ ^ 2) ^ A) * gauss p.2) * U_ray v α := by
      funext p; dsimp only [base]; ring
    rw [heq, integral_mul_const, Measure.volume_eq_prod,
      integral_prod_mul (f := fun ξ : ℂ => density ξ * (‖ξ‖ ^ 2) ^ A) (g := fun ζ : E' → ℂ => gauss ζ),
      shifted_gamma (by linarith), gauss_total, mul_one]
  have hbase_prod (p : ℂ × (E' → ℂ)) :
      (∏ i, (‖a p.1 i‖ ^ 2) ^ (α i)) = (‖p.1‖ ^ 2) ^ A * U_ray v α := by
    have ha_eq (i : I) : ‖a p.1 i‖ ^ 2 = ‖p.1‖ ^ 2 * ‖herm (v i) e0‖ ^ 2 := by
      dsimp only [a]
      rw [hw_k0_val, norm_mul, mul_pow, mul_comm]
    simp_rw [ha_eq, Real.mul_rpow (sq_nonneg _) (sq_nonneg _), prod_mul_distrib]
    rw [← Real.rpow_sum_of_nonneg (sq_nonneg _) fun i _ => (ha i).le, hx0]
    rfl
  have hae_good : ∀ᵐ p : ℂ × (E' → ℂ) ∂volume,
      p.1 ≠ 0 ∧ ∀ i, ‖a p.1 i‖ ≠ ‖b p.2 i‖ := by
    have hne_i (i : I) : ∀ᵐ p : ℂ × (E' → ℂ) ∂volume, ‖a p.1 i‖ ≠ ‖b p.2 i‖ := by
      have hmeas_set : MeasurableSet {p : ℂ × (E' → ℂ) | ‖a p.1 i‖ = ‖b p.2 i‖} :=
        isClosed_eq (by dsimp only [a]; fun_prop) (by dsimp only [b]; fun_prop) |>.measurableSet
      rw [ae_iff]
      simp only [not_not]
      rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas_set]
      refine (lintegral_congr fun ζ => ?_).trans lintegral_zero
      have hw_ne : ‖w i k0‖ ≠ 0 := by
        rw [norm_ne_zero_iff]
        intro h0
        have := hw_k0_val i
        rw [h0, star_zero] at this
        exact he0_val i this.symm
      have hset_eq : (Prod.mk · ζ) ⁻¹' {p : ℂ × (E' → ℂ) | ‖a p.1 i‖ = ‖b p.2 i‖} =
          Metric.sphere (0 : ℂ) (‖b ζ i‖ / ‖w i k0‖) := by
        ext ξ
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_sphere_zero_iff_norm, a, norm_mul,
          norm_star]
        rw [eq_div_iff hw_ne, mul_comm]
      rw [hset_eq]
      exact Measure.addHaar_sphere volume 0 _
    have hne_zero : ∀ᵐ p : ℂ × (E' → ℂ) ∂volume, p.1 ≠ 0 := by
      have h0 : volume ({(0 : ℂ)} : Set ℂ) = 0 := measure_singleton 0
      rw [ae_iff]
      simp only [not_not]
      have : {p : ℂ × (E' → ℂ) | p.1 = 0} = ({(0 : ℂ)} : Set ℂ) ×ˢ Set.univ := by ext p; simp
      rw [this, Measure.volume_eq_prod, Measure.prod_prod, h0, zero_mul]
    exact hne_zero.and (ae_all_iff.mpr hne_i)
  have hpt_le : ∀ᵐ p : ℂ × (E' → ℂ) ∂volume, base p ≤ avgK p := by
    filter_upwards [hae_good] with p ⟨hp0, hpne⟩
    have ha0' : ∀ i, a p.1 i ≠ 0 := fun i => by
      dsimp only [a]
      rw [hw_k0_val]
      exact mul_ne_zero (he0_val i) hp0
    have hc := (circle_avg_prod_ge (a p.1) (b p.2) α ha ha0' hpne).1
    rw [hbase_prod] at hc
    exact mul_le_mul_of_nonneg_left hc
      (mul_nonneg (by unfold density; positivity) (gauss_nonneg _))
  have hlower : Real.Gamma (1 + A) * U_ray v α ≤ mixedMass w α := by
    rw [← hbase_eq, hmass_avg]
    exact integral_mono_ae hbase_int havg_int hpt_le
  refine ⟨hlower, ⟨fun heq => ?_, fun hr => ?_⟩⟩
  · by_contra hrank
    have hnot_par : ∃ i0 : I, ∃ j0 : E', w i0 j0.val ≠ 0 := by
      by_contra hall
      push Not at hall
      have hM_eq : M = Matrix.vecMulVec (fun i => star (w i k0)) (fun j => w j k0) := by
        ext i j
        rw [hw_gram i j, Matrix.vecMulVec_apply, sum_eq_single k0]
        · intro x _ hx
          have := hall i ⟨x, hx⟩
          simp [this]
        · simp
      have hle1 : M.rank ≤ 1 := hM_eq ▸ Matrix.rank_vecMulVec_le _ _
      have hge1 : 1 ≤ M.rank := rank_positive (of_gram v hv) hd
      exact hrank (le_antisymm hle1 hge1)
    obtain ⟨i0, j0, hj0⟩ := hnot_par
    let Ω : Set (ℂ × (E' → ℂ)) := {p | p.1 ≠ 0 ∧ ‖a p.1 i0‖ < ‖b p.2 i0‖}
    have hΩ_open : IsOpen Ω :=
      (isOpen_ne.preimage continuous_fst).inter
        (isOpen_lt
          (show Continuous (fun p : ℂ × (E' → ℂ) => ‖a p.1 i0‖) by dsimp only [a]; fun_prop)
          (show Continuous (fun p : ℂ × (E' → ℂ) => ‖b p.2 i0‖) by dsimp only [b]; fun_prop))
    have hΩ_ne : Ω.Nonempty := by
      let ζ0 : E' → ℂ := fun j => w i0 j.val
      have hb_pos : 0 < ‖b ζ0 i0‖ := by
        have hre : 0 < (b ζ0 i0).re := by
          dsimp only [b]
          rw [Complex.re_sum]
          refine sum_pos' (fun j _ => ?_) ⟨j0, mem_univ _, ?_⟩
          · rw [norm_square]; exact Complex.ofReal_re _ ▸ sq_nonneg _
          · rw [norm_square, Complex.ofReal_re]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hj0)
        exact norm_pos_iff.mpr fun h => by simp [h] at hre
      let r0 : ℝ := ‖b ζ0 i0‖ / (2 * (‖w i0 k0‖ + 1))
      have hr0 : 0 < r0 := by positivity
      refine ⟨((r0 : ℂ), ζ0), Complex.ofReal_ne_zero.mpr hr0.ne', ?_⟩
      dsimp only [a]
      rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      dsimp only [r0]
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (w i0 k0)]
    have hΩ_pos : 0 < volume Ω := hΩ_open.measure_pos volume hΩ_ne
    have hdiff_int : Integrable (fun p => avgK p - base p) volume := havg_int.sub hbase_int
    have hdiff_nn : 0 ≤ᵐ[volume] fun p => avgK p - base p :=
      hpt_le.mono fun _ h => sub_nonneg.mpr h
    have hdiff_zero : (∫ p, avgK p - base p) = 0 := by
      rw [integral_sub havg_int hbase_int, ← hmass_avg, hbase_eq, heq, sub_self]
    have hae_zero : (fun p => avgK p - base p) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_zero
    have hcontra : ∀ᵐ p : ℂ × (E' → ℂ) ∂volume, p ∉ Ω := by
      filter_upwards [hae_zero, hae_good] with p hp0 ⟨h1, hpne⟩ hmem
      have ha0' : ∀ i, a p.1 i ≠ 0 := fun i => by
        dsimp only [a]
        rw [hw_k0_val]
        exact mul_ne_zero (he0_val i) h1
      have hlt := (circle_avg_prod_ge (a p.1) (b p.2) α ha ha0' hpne).2 ⟨i0, hmem.2⟩
      rw [hbase_prod] at hlt
      have hd_pos : 0 < density p.1 * gauss p.2 :=
        mul_pos (div_pos (exp_pos _) Real.pi_pos) (prod_pos fun _ _ => div_pos (exp_pos _) Real.pi_pos)
      have hlt' : base p < avgK p := mul_lt_mul_of_pos_left hlt hd_pos
      have hzero : avgK p - base p = 0 := hp0
      linarith
    have hΩ_empty : volume Ω = 0 := by
      rw [ae_iff] at hcontra
      simpa only [not_not, Set.ofPred_mem_eq] using hcontra
    exact hΩ_pos.ne' hΩ_empty
  · rw [hw_mass, mixed_rank_one v hv hr α (by linarith)]
    suffices U_ray v α = ∏ i, (M i i).re ^ (α i) by rw [this, mul_comm]
    have hupper_U : U_ray v α ≤ ∏ i, (M i i).re ^ (α i) := by
      rw [hx0]
      unfold rayProd
      refine Finset.prod_le_prod₀ (fun _ _ => rpow_nonneg (sq_nonneg _) _) fun i _ => ?_
      have hcs : ‖herm (v i) e0‖ ^ 2 ≤ (M i i).re := by
        have h1 : ‖herm (v i) e0‖ ^ 2 ≤ radiusSq (v i) * radiusSq e0 := by
          have hnorm := norm_sum_le univ fun j => star (v i j) * e0 j
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          simp_rw [norm_mul, norm_star] at hsq
          exact hsq.trans (sum_mul_sq_le_sq_mul_sq univ (fun j => ‖v i j‖) (fun j => ‖e0 j‖))
        rw [he0_rad, mul_one] at h1
        have hdiag : (M i i).re = radiusSq (v i) := by
          rw [hv i i]; change (herm (v i) (v i)).re = _; rw [herm_self, Complex.ofReal_re]
        rwa [hdiag]
      exact rpow_le_rpow (sq_nonneg _) hcs (ha i).le
    have hlower_U : ∏ i, (M i i).re ^ (α i) ≤ U_ray v α := by
      obtain ⟨i1⟩ := ‹Nonempty I›
      let c := (Real.sqrt (M i1 i1).re)⁻¹
      let u1 : E → ℂ := fun j => (c : ℂ) * v i1 j
      have hu1_rad : radiusSq u1 = 1 := by
        simp only [radiusSq, u1, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
          ← mul_sum]
        have hdiag : radiusSq (v i1) = (M i1 i1).re := by
          rw [hv i1 i1]; change _ = (herm (v i1) (v i1)).re; rw [herm_self, Complex.ofReal_re]
        change c ^ 2 * radiusSq (v i1) = 1
        rw [hdiag, show c ^ 2 = ((M i1 i1).re)⁻¹ by unfold c; rw [inv_pow, Real.sq_sqrt (hd i1).le]]
        exact inv_mul_cancel₀ (hd i1).ne'
      have hval_eq (i : I) : ‖herm (v i) u1‖ ^ 2 = (M i i).re := by
        have hl : herm (v i) u1 = (c : ℂ) * M i i1 := by
          rw [hv i i1]; exact herm_smul_right (c : ℂ) (v i) (v i1)
        rw [hl, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
          show c ^ 2 = ((M i1 i1).re)⁻¹ by unfold c; rw [inv_pow, Real.sq_sqrt (hd i1).le]]
        have hdet2 : ‖M i i1‖ ^ 2 = (M i i).re * (M i1 i1).re := by
          obtain ⟨s, t, hst⟩ := rank_one_factors (A := M) hr.le
          have hconj : M i1 i = star (M i i1) := by
            rw [hv i1 i, hv i i1]; exact (herm_star (v i) (v i1)).symm
          have hprod_eq : M i i1 * star (M i i1) = M i i * M i1 i1 := by
            rw [← hconj, hst i i1, hst i1 i, hst i i, hst i1 i1]; ring
          have hre_diag (k : I) : M k k = ((M k k).re : ℂ) := ((diagonal_real (of_gram v hv) k).2).symm
          have hre := congrArg Complex.re hprod_eq
          rw [mul_comm (M i i1), norm_square, Complex.ofReal_re, hre_diag i, hre_diag i1,
            ← Complex.ofReal_mul, Complex.ofReal_re] at hre
          exact hre
        rw [hdet2, inv_mul_eq_div, mul_div_cancel_right₀ _ (hd i1).ne']
      calc ∏ i, (M i i).re ^ (α i) = rayProd v α u1 := by
            unfold rayProd; exact prod_congr rfl fun i _ => by rw [hval_eq i]
        _ ≤ U_ray v α := U_ray_ge v α ha hu1_rad
    exact le_antisymm hupper_U hlower_U

theorem weighted_sphere_corollary [DecidableEq I] [Nonempty I] [Nonempty E]
    {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    (α : I → ℝ) (ha : ∀ i, 0 < α i) :
    let A := ∑ i, α i
    let lower := (Real.Gamma (1 + A) / A ^ A) *
      (∏ i, (α i) ^ (α i) / Real.Gamma (1 + α i)) * R_ray v α
    IsGreatest (weightedSphereSet v α) (R_ray v α) ∧
    lower ≤ Q_ray v α 1 ∧ (lower = Q_ray v α 1 ↔ M.rank = 1) ∧
    Q_ray v α 1 ≤ R_ray v α ∧ (Q_ray v α 1 = R_ray v α ↔ Diag M) ∧
    ∀ a b : ℝ, 0 ≤ a → a < b →
      Q_ray v α b ≤ R_ray v α ^ (b - a) * Q_ray v α a ∧
        (Q_ray v α b = R_ray v α ^ (b - a) * Q_ray v α a ↔ Diag M) := by
  intro A lower
  have hA : 0 < A := sum_pos (fun i _ => ha i) univ_nonempty
  have hprod_gam : 0 < ∏ i, Real.Gamma (1 + α i) :=
    prod_pos fun i _ => Gamma_pos_of_pos (by linarith [ha i])
  have hprod_α : 0 < ∏ i, (α i) ^ (α i) :=
    prod_pos fun i _ => rpow_pos_of_pos (ha i) _
  have hAA : 0 < A ^ A := rpow_pos_of_pos hA _
  have hlow_eq : lower = Real.Gamma (1 + A) * U_ray v α / ∏ i, Real.Gamma (1 + α i) := by
    dsimp only [lower]
    unfold R_ray
    dsimp only
    rw [prod_div_distrib]
    change (Real.Gamma (1 + A) / A ^ A) * ((∏ i, (α i) ^ (α i)) / ∏ i, Real.Gamma (1 + α i)) *
      (A ^ A / (∏ i, (α i) ^ (α i)) * U_ray v α) = _
    field_simp
  have hQ1 : Q_ray v α 1 = mixedMass v α / ∏ i, Real.Gamma (1 + α i) := by
    unfold Q_ray
    simp only [one_mul]
  have hlow := weighted_sphere_lower v hv hd α ha
  have hup1 := weighted_sphere_upper v hv hd α ha le_rfl zero_lt_one
  rw [Q_ray_zero, sub_zero, Real.rpow_one, mul_one] at hup1
  refine ⟨R_ray_isGreatest v α ha, ?_, ?_, hup1.1, hup1.2,
    fun a b ha0 hab => weighted_sphere_upper v hv hd α ha ha0 hab⟩
  · rw [hlow_eq, hQ1]
    exact div_le_div_of_nonneg_right hlow.1 hprod_gam.le
  · rw [hlow_eq, hQ1, div_eq_div_iff hprod_gam.ne' hprod_gam.ne',
      mul_left_inj' hprod_gam.ne']
    exact hlow.2

theorem equal_weight_sphere_lower [DecidableEq I] [Nonempty I] [Nonempty E]
    {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {s : ℝ} (hs : 0 < s) :
    let m := Fintype.card I
    Real.Gamma (1 + (m : ℝ) * s) / ((m : ℝ) ^ ((m : ℝ) * s) * Real.Gamma (1 + s) ^ m) *
      R v ^ s ≤ normalized v s := by
  intro m
  have hm : 0 < m := Fintype.card_pos
  have hcor := weighted_sphere_corollary v hv hd (fun _ => s) (fun _ => hs)
  have hA : (∑ _ : I, s) = (m : ℝ) * s := by simp [m]
  have hQ : Q_ray v (fun _ => s) 1 = normalized v s := by
    unfold Q_ray normalized
    simp only [one_mul, prod_const, card_univ, mixedMass, mixed_const]
  have hU_eq : U_ray v (fun _ => s) = U v ^ s := by
    have hprod_eq (z : E → ℂ) : rayProd v (fun _ => s) z = (‖value v z‖ ^ 2) ^ s := by
      unfold rayProd value
      rw [norm_prod, ← Finset.prod_pow, Real.finsetProd_rpow _ _ (fun _ _ => sq_nonneg _)]
      rfl
    have hset : rayValues v (fun _ => s) = (fun r => r ^ s) '' values v := by
      ext r
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨‖value v z‖ ^ 2, ⟨z, hz, rfl⟩, (hprod_eq z).symm⟩
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, hprod_eq z⟩
    obtain ⟨x, hx, hmax⟩ := sphere_max v
    have hgr : IsGreatest (rayValues v (fun _ => s)) (U v ^ s) := by
      rw [hset]
      refine ⟨⟨U v, ⟨x, hx, hmax⟩, rfl⟩, ?_⟩
      rintro _ ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      exact rpow_le_rpow (sq_nonneg _) (le_csSup (values_bdd v hv) ⟨z, hz, rfl⟩) hs.le
    exact hgr.csSup_eq
  have hss : (s ^ m) ^ s = (s ^ s) ^ m := by
    rw [← Real.rpow_natCast s m, ← Real.rpow_mul hs.le, mul_comm (m : ℝ) s,
      Real.rpow_mul hs.le, Real.rpow_natCast]
  have hmm : ((m : ℝ) ^ m) ^ s = (m : ℝ) ^ ((m : ℝ) * s) := by
    rw [← Real.rpow_natCast (m : ℝ) m, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ m)]
  have hR_eq : R_ray v (fun _ => s) = R v ^ s := by
    unfold R_ray R
    dsimp only
    rw [hA, hU_eq, prod_const, card_univ,
      Real.mul_rpow (by positivity : (0 : ℝ) ≤ m) hs.le,
      Real.rpow_mul (by positivity : (0 : ℝ) ≤ m),
      Real.rpow_mul hs.le, Real.rpow_natCast, Real.rpow_natCast, hss,
      mul_div_cancel_right₀ _ (pow_pos (rpow_pos_of_pos hs _) _).ne',
      Real.mul_rpow (pow_nonneg (by positivity) _) (U_nonneg v)]
  have hlow := hcor.2.1
  rw [hA, hQ, hR_eq] at hlow
  refine le_trans (le_of_eq ?_) hlow
  rw [prod_div_distrib, prod_const, prod_const, card_univ,
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ m) hs.le,
    Real.rpow_mul (by positivity : (0 : ℝ) ≤ m),
    Real.rpow_mul hs.le, Real.rpow_natCast, Real.rpow_natCast, hss, hmm]
  have h1 : (s ^ s) ^ m ≠ 0 := (pow_pos (rpow_pos_of_pos hs _) _).ne'
  have h2 : (m : ℝ) ^ ((m : ℝ) * s) ≠ 0 := (rpow_pos_of_pos (by positivity) _).ne'
  have h3 : Real.Gamma (1 + s) ^ m ≠ 0 := (pow_pos (Gamma_pos_of_pos (by linarith)) _).ne'
  change Real.Gamma (1 + (m : ℝ) * s) / ((m : ℝ) ^ ((m : ℝ) * s) * Real.Gamma (1 + s) ^ m) * R v ^ s =
    Real.Gamma (1 + (m : ℝ) * s) / ((m : ℝ) ^ ((m : ℝ) * s) * (s ^ s) ^ m) *
      ((s ^ s) ^ m / Real.Gamma (1 + s) ^ m) * R v ^ s
  field_simp

end PateAllOrders.Fock

end
