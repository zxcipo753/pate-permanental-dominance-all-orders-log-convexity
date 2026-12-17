module

public import PateAllOrders.NegativeDual
public import PateAllOrders.ResolventTriangle
public import PateAllOrders.StochasticDominance
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.Asymptotics.Lemmas

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open MeasureTheory Complex Real Finset Matrix Filter Topology Asymptotics
open scoped ComplexOrder Classical ENNReal Polynomial

/-! ### Section 8.4: Moment Representations, Reciprocity, and Decay at the Sphere Maximum -/

section MomentHelpers

variable {I E E' : Type} [Fintype I] [Fintype E] [Fintype E']
    [DecidableEq I] [DecidableEq E] [DecidableEq E']

omit [DecidableEq I] [DecidableEq E] [DecidableEq E'] in
/-- Two Gram realizations of the same positive-diagonal matrix `M` have identical `tStar` along any ray `α`. -/
lemma tStar_eq_of_gram [Nonempty I] {M : Matrix I I ℂ}
    (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (v' : I → E' → ℂ) (hv' : ∀ i j, M i j = ∑ x, star (v' i x) * v' j x)
    (α : I → ℝ) :
    tStar v α = tStar v' α := by
  unfold tStar
  congr 1; funext S
  rw [spanRank_eq_submatrix_rank v hv S, spanRank_eq_submatrix_rank v' hv' S]

/-- Two Gram realizations of the same positive-diagonal matrix `M` have identical `normalized v s`
for all real `s > -tStar v (fun _ => 1)`. -/
lemma normalized_eq_of_gram [Nonempty I] [Nonempty E] [Nonempty E'] {M : Matrix I I ℂ}
    (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (v' : I → E' → ℂ) (hv' : ∀ i j, M i j = ∑ x, star (v' i x) * v' j x)
    (hd : PositiveDiag M) {s : ℝ} (hs : -tStar v (fun _ => 1) < s) :
    normalized v s = normalized v' s := by
  have hts : tStar v (fun _ => 1) = tStar v' (fun _ => 1) := tStar_eq_of_gram v hv v' hv' _
  have hts_pos : 0 < tStar v (fun _ => 1) := tStar_pos v hv hd (fun _ => zero_lt_one)
  have hnorm_eq_ray (u : I → E → ℂ) (t : ℝ) :
      normalized u t = mixedMass u (fun _ => t * (1 : ℝ)) / ∏ _ : I, Real.Gamma (1 + t * (1 : ℝ)) := by
    unfold normalized mixedMass productWeight value
    simp only [mul_one, Finset.prod_const, Finset.card_univ]
    congr 1; congr 1; funext z; congr 1
    rw [norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]; rfl
  have hnorm_eq_ray' (u : I → E' → ℂ) (t : ℝ) :
      normalized u t = mixedMass u (fun _ => t * (1 : ℝ)) / ∏ _ : I, Real.Gamma (1 + t * (1 : ℝ)) := by
    unfold normalized mixedMass productWeight value
    simp only [mul_one, Finset.prod_const, Finset.card_univ]
    congr 1; congr 1; funext z; congr 1
    rw [norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]; rfl
  have hstrip : ∀ t : ℝ, -tStar v (fun _ => 1) < t → t < 0 →
      rayLog v (fun _ => 1) t = rayLog v' (fun _ => 1) t := by
    intro t ht0 ht1
    have hdom1 : rankDomain v (fun _ => (-t) * (1 : ℝ)) :=
      (rankDomain_ray_iff v (fun _ => zero_lt_one) ht1).mpr ht0
    have hdom2 : rankDomain v' (fun _ => (-t) * (1 : ℝ)) :=
      (rankDomain_ray_iff v' (fun _ => zero_lt_one) ht1).mpr (hts ▸ ht0)
    have hmel1 := (mellin_determinant_eq v hv hd hdom1).2
    have hmel2 := (mellin_determinant_eq v' hv' hd hdom2).2
    have hdetZ_eq : detZ v (fun _ => (-t) * (1 : ℝ)) = detZ v' (fun _ => (-t) * (1 : ℝ)) := by
      unfold detZ; congr 1; funext y
      rw [Hdet_eq_gram v hv y, Hdet_eq_gram v' hv' y]
    have hG_ne : (∏ _ : I, Real.Gamma ((-t) * (1 : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hmass_eq : mixedMass v (fun _ => -((-t) * (1 : ℝ))) = mixedMass v' (fun _ => -((-t) * (1 : ℝ))) :=
      mul_left_cancel₀ hG_ne (hmel1.trans (hdetZ_eq.trans hmel2.symm))
    have ht_eq : (fun _ : I => -((-t) * (1 : ℝ))) = (fun _ : I => t * (1 : ℝ)) := by
      funext _; ring
    rw [ht_eq] at hmass_eq
    unfold rayLog
    rw [ray_weight_eq, ray_weight_eq]
    change Real.log (mixedMass v (fun _ => t * (1 : ℝ)) / ∏ _ : I, Real.Gamma (1 + t * (1 : ℝ))) =
      Real.log (mixedMass v' (fun _ => t * (1 : ℝ)) / ∏ _ : I, Real.Gamma (1 + t * (1 : ℝ)))
    rw [hmass_eq]
  have hana1 := rayLog_analyticOnNhd v hv hd (α := fun _ => 1) (fun _ => zero_lt_one)
  have hana2 := rayLog_analyticOnNhd v' hv' hd (α := fun _ => 1) (fun _ => zero_lt_one)
  rw [← hts] at hana2
  let t0 : ℝ := -tStar v (fun _ => 1) / 2
  have ht0_mem : t0 ∈ Set.Ioi (-tStar v (fun _ => 1)) := by
    simp only [Set.mem_Ioi, t0]; linarith
  have hfreq : ∃ᶠ t in 𝓝[≠] t0, rayLog v (fun _ => 1) t = rayLog v' (fun _ => 1) t := by
    have hmem : Set.Ioo (-tStar v (fun _ => 1)) 0 ∈ 𝓝 t0 :=
      Ioo_mem_nhds (by dsimp [t0]; linarith) (by dsimp [t0]; linarith)
    have hmem_ev : ∀ᶠ t in 𝓝[≠] t0, rayLog v (fun _ => 1) t = rayLog v' (fun _ => 1) t :=
      Filter.mem_of_superset (nhdsWithin_le_nhds hmem) fun t ht => hstrip t ht.1 ht.2
    exact hmem_ev.frequently
  have hall := hana1.eqOn_of_preconnected_of_frequently_eq hana2 isPreconnected_Ioi ht0_mem hfreq hs
  have hpos1 : 0 < normalized v s := by
    rw [hnorm_eq_ray]
    have hm := rayMass_pos_of_gt v hv hd (α := fun _ => 1) (fun _ => zero_lt_one) hs
    have hg : 0 < ∏ _ : I, Real.Gamma (1 + s * (1 : ℝ)) := by
      refine Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos ?_
      have hts1 := tStar_le_inv_alpha v hv hd (fun _ => 1) i
      simp only [div_one] at hts1
      linarith
    exact div_pos hm hg
  have hpos2 : 0 < normalized v' s := by
    rw [hnorm_eq_ray']
    have hm := rayMass_pos_of_gt v' hv' hd (α := fun _ => 1) (fun _ => zero_lt_one) (hts ▸ hs)
    have hg : 0 < ∏ _ : I, Real.Gamma (1 + s * (1 : ℝ)) := by
      refine Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos ?_
      have hts1 := tStar_le_inv_alpha v' hv' hd (fun _ => 1) i
      simp only [div_one] at hts1
      linarith
    exact div_pos hm hg
  have hlog1 : rayLog v (fun _ => 1) s = Real.log (normalized v s) := by
    unfold rayLog; rw [ray_weight_eq, hnorm_eq_ray]; rfl
  have hlog2 : rayLog v' (fun _ => 1) s = Real.log (normalized v' s) := by
    unfold rayLog; rw [ray_weight_eq, hnorm_eq_ray']; rfl
  rw [hlog1, hlog2] at hall
  rw [← Real.exp_log hpos1, ← Real.exp_log hpos2, hall]

omit [DecidableEq I] [DecidableEq E] [DecidableEq E'] in
/-- Two Gram realizations of the same positive-diagonal matrix `M` have the same sphere maximum `R v = R v'`. -/
lemma R_eq_of_gram [Nonempty I] [Nonempty E] [Nonempty E'] {M : Matrix I I ℂ}
    (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (v' : I → E' → ℂ) (hv' : ∀ i j, M i j = ∑ x, star (v' i x) * v' j x) :
    R v = R v' :=
  tendsto_nhds_unique (moment_limit v hv) (moment_limit v' hv')

omit [Fintype I] [Fintype E] [Fintype E'] [DecidableEq I] [DecidableEq E] [DecidableEq E'] in
/-- Two finite Borel measures on `ℝ` supported on `[a, b]` with identical integer moments integrate
every continuous function on `[a, b]` identically. -/
lemma integral_eq_of_moments_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b : ℝ} (_hab : a ≤ b)
    (hμ : μ (Set.Icc a b)ᶜ = 0) (hν : ν (Set.Icc a b)ᶜ = 0)
    (hmom : ∀ k : ℕ, (∫ x, x ^ k ∂μ) = ∫ x, x ^ k ∂ν)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    (∫ x, f x ∂μ) = ∫ x, f x ∂ν := by
  have hμ_ae : ∀ᵐ x ∂μ, x ∈ Set.Icc a b := ae_iff.mpr hμ
  have hν_ae : ∀ᵐ x ∂ν, x ∈ Set.Icc a b := ae_iff.mpr hν
  have hint_cont (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ∀ᵐ x ∂ρ, x ∈ Set.Icc a b)
      {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b)) : Integrable g ρ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    have hmeas : AEStronglyMeasurable g ρ := by
      have h1 := hg.aestronglyMeasurable (μ := ρ) measurableSet_Icc
      have hrest : ρ.restrict (Set.Icc a b) = ρ :=
        Measure.restrict_eq_self_of_ae_mem hρ
      rwa [hrest] at h1
    exact (integrable_const C).mono' hmeas (hρ.mono fun x hx => hC x hx)
  have hpoly (p : ℝ[X]) : (∫ x, p.eval x ∂μ) = ∫ x, p.eval x ∂ν := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have hpi_μ := hint_cont μ hμ_ae p.continuous.continuousOn
      have hqi_μ := hint_cont μ hμ_ae q.continuous.continuousOn
      have hpi_ν := hint_cont ν hν_ae p.continuous.continuousOn
      have hqi_ν := hint_cont ν hν_ae q.continuous.continuousOn
      simp_rw [Polynomial.eval_add]
      rw [integral_add hpi_μ hqi_μ, integral_add hpi_ν hqi_ν, hp, hq]
    | monomial n c =>
      simp_rw [Polynomial.eval_monomial]
      rw [integral_const_mul, integral_const_mul, hmom n]
  have hf_μ := hint_cont μ hμ_ae hf
  have hf_ν := hint_cont ν hν_ae hf
  have hclose : ∀ ε > 0, |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ ε * (μ.real Set.univ + ν.real Set.univ) := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b f hf ε hε
    have hp_μ := hint_cont μ hμ_ae p.continuous.continuousOn
    have hp_ν := hint_cont ν hν_ae p.continuous.continuousOn
    have h1 : |(∫ x, f x ∂μ) - ∫ x, p.eval x ∂μ| ≤ ε * μ.real Set.univ := by
      rw [← integral_sub hf_μ hp_μ]
      calc |∫ x, (f x - p.eval x) ∂μ|
          = ‖∫ x, (f x - p.eval x) ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x, ‖f x - p.eval x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : ℝ, ε ∂μ := by
            refine integral_mono_ae (hf_μ.sub hp_μ).norm (integrable_const ε) ?_
            filter_upwards [hμ_ae] with x hx
            rw [Real.norm_eq_abs, abs_sub_comm]
            exact (hp x hx).le
        _ = ε * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
    have h2 : |(∫ x, f x ∂ν) - ∫ x, p.eval x ∂ν| ≤ ε * ν.real Set.univ := by
      rw [← integral_sub hf_ν hp_ν]
      calc |∫ x, (f x - p.eval x) ∂ν|
          = ‖∫ x, (f x - p.eval x) ∂ν‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x, ‖f x - p.eval x‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : ℝ, ε ∂ν := by
            refine integral_mono_ae (hf_ν.sub hp_ν).norm (integrable_const ε) ?_
            filter_upwards [hν_ae] with x hx
            rw [Real.norm_eq_abs, abs_sub_comm]
            exact (hp x hx).le
        _ = ε * ν.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
    have htri : |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤
        |(∫ x, f x ∂μ) - ∫ x, p.eval x ∂μ| + |(∫ x, f x ∂ν) - ∫ x, p.eval x ∂ν| := by
      rw [hpoly p]
      have : (∫ x, f x ∂μ) - ∫ x, f x ∂ν =
          ((∫ x, f x ∂μ) - ∫ x, p.eval x ∂ν) - ((∫ x, f x ∂ν) - ∫ x, p.eval x ∂ν) := by ring
      rw [this]; exact abs_sub _ _
    linarith
  by_contra hne
  have hpos : 0 < |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hM : 0 < μ.real Set.univ + ν.real Set.univ + 1 := by
    have : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
    have : 0 ≤ ν.real Set.univ := ENNReal.toReal_nonneg
    linarith
  let ε : ℝ := |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| / (2 * (μ.real Set.univ + ν.real Set.univ + 1))
  have hε : 0 < ε := by positivity
  have hbd := hclose ε hε
  have hlt : ε * (μ.real Set.univ + ν.real Set.univ) < |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| := by
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

omit [Fintype I] [Fintype E] [Fintype E'] [DecidableEq I] [DecidableEq E] [DecidableEq E'] in
/-- Two finite Borel measures on `ℝ` supported on `[a, b]` with identical integer moments are equal. -/
lemma measure_eq_of_moments_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b : ℝ} (hab : a ≤ b)
    (hμ : μ (Set.Icc a b)ᶜ = 0) (hν : ν (Set.Icc a b)ᶜ = 0)
    (hmom : ∀ k : ℕ, (∫ x, x ^ k ∂μ) = ∫ x, x ^ k ∂ν) :
    μ = ν := by
  refine Measure.ext_of_Iic μ ν fun c => ?_
  let g (n : ℕ) (x : ℝ) : ℝ := max 0 (min 1 (1 - (n + 1 : ℝ) * (x - c)))
  have hg_cont (n : ℕ) : Continuous (g n) := by
    dsimp [g]; fun_prop
  have hg_bd (n : ℕ) (x : ℝ) : ‖g n x‖ ≤ 1 := by
    dsimp [g]
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hg_lim (x : ℝ) : Tendsto (fun n : ℕ => g n x) atTop (𝓝 ((Set.Iic c).indicator (1 : ℝ → ℝ) x)) := by
    by_cases hx : x ≤ c
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hx)]
      dsimp only [Pi.one_apply]
      have hconst (n : ℕ) : g n x = 1 := by
        dsimp [g]
        have h1 : 1 ≤ 1 - (n + 1 : ℝ) * (x - c) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
        rw [min_eq_left h1, max_eq_right zero_le_one]
      simp_rw [hconst]; exact tendsto_const_nhds
    · push Not at hx
      rw [Set.indicator_of_notMem (Set.notMem_Iic.mpr hx)]
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - c))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      dsimp [g]
      have hpos : 0 < x - c := sub_pos.mpr hx
      have hn' : (N : ℝ) ≤ (n + 1 : ℝ) := by
        have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith
      have h1 : 1 - (n + 1 : ℝ) * (x - c) ≤ 0 := by
        have hlt := (div_lt_iff₀ hpos).mp hN
        nlinarith
      rw [min_eq_right (by linarith), max_eq_left h1]
  have hlim_μ : Tendsto (fun n : ℕ => ∫ x, g n x ∂μ) atTop (𝓝 (μ.real (Set.Iic c))) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
      (fun n => (hg_cont n).aestronglyMeasurable) (integrable_const 1)
      (fun n => Eventually.of_forall (hg_bd n)) (Eventually.of_forall hg_lim)
    rwa [integral_indicator_one measurableSet_Iic] at h
  have hlim_ν : Tendsto (fun n : ℕ => ∫ x, g n x ∂ν) atTop (𝓝 (ν.real (Set.Iic c))) := by
    have h := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => (1 : ℝ))
      (fun n => (hg_cont n).aestronglyMeasurable) (integrable_const 1)
      (fun n => Eventually.of_forall (hg_bd n)) (Eventually.of_forall hg_lim)
    rwa [integral_indicator_one measurableSet_Iic] at h
  have heq_n (n : ℕ) : (∫ x, g n x ∂μ) = ∫ x, g n x ∂ν :=
    integral_eq_of_moments_eq hab hμ hν hmom (hg_cont n).continuousOn
  simp_rw [heq_n] at hlim_μ
  have hreal : μ.real (Set.Iic c) = ν.real (Set.Iic c) := tendsto_nhds_unique hlim_μ hlim_ν
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp hreal

omit [Fintype I] [Fintype E] [Fintype E'] [DecidableEq I] [DecidableEq E] [DecidableEq E'] in
/-- Global complex Taylor series for an entire function `G : ℂ → ℂ`. -/
lemma entire_taylor_hasSum {G : ℂ → ℂ} (hG : Differentiable ℂ G) (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ) * iteratedDeriv n G 0) (G z) := by
  have hps := hG.hasFPowerSeriesOnBall (0 : ℂ) (R := (1 : NNReal)) zero_lt_one
  have hsum := hps.hasSum (by simp : z ∈ Metric.eball (0 : ℂ) ∞)
  rw [zero_add] at hsum
  refine hsum.congr_fun fun n => ?_
  have hfac := hps.factorial_smul z n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_fin,
    smul_eq_mul, nsmul_eq_mul] at hfac
  have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hne
  rw [hfac]; field_simp [hne]

omit [Fintype I] [Fintype E] [Fintype E'] [DecidableEq I] [DecidableEq E] [DecidableEq E'] in
/-- Iterated real derivatives of `s ↦ (G ↑s).re` match `(iteratedDeriv n G ↑s).re` for entire `G`. -/
lemma iteratedDeriv_re_entire {G : ℂ → ℂ} (hG : Differentiable ℂ G) (n : ℕ) (s : ℝ) :
    iteratedDeriv n (fun t : ℝ => (G (t : ℂ)).re) s = (iteratedDeriv n G (s : ℂ)).re := by
  induction n generalizing G s with
  | zero => simp
  | succ n ih =>
    have hG' : Differentiable ℂ (deriv G) :=
      fun z => ((hG.differentiableOn.analyticOnNhd isOpen_univ) z (Set.mem_univ z)).deriv.differentiableAt
    have hd1 : deriv (fun t : ℝ => (G (t : ℂ)).re) = fun t : ℝ => (deriv G (t : ℂ)).re := by
      funext t
      have hc : HasDerivAt G (deriv G (t : ℂ)) (t : ℂ) := (hG (t : ℂ)).hasDerivAt
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc.comp_ofReal).deriv
    rw [iteratedDeriv_succ', hd1, ih hG' s, ← iteratedDeriv_succ']

end MomentHelpers

/-! ### Corollary 8.1 (`cor:reciprocal`): Stieltjes Moment Representations & Reciprocity -/

section ReciprocalRepresentation

variable {I E F : Type} [Fintype I] [Fintype E] [Fintype F]
    [DecidableEq I] [DecidableEq E] [DecidableEq F]

omit [DecidableEq E] in
/-- Upper support endpoint and compact support `[0, R v]` of a representing measure `ν`. -/
lemma representing_support_upper [Nonempty I] [Nonempty E] {M : Matrix I I ℂ}
    (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν_nn : ν (Set.Iio 0) = 0)
    (hν_mom : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν ∧ (∫ x, x ^ k ∂ν) = normalized v k) :
    0 < R v ∧
    ν (Set.Ioi (R v)) = 0 ∧
    ν (Set.Icc 0 (R v))ᶜ = 0 ∧
    ∀ ε > 0, 0 < ν (Set.Ioc (R v - ε) (R v)) := by
  have hP_pos : 0 < P M := by
    have h1 := normalized_one v hv
    have hpos := normalized_pos v hv hd (by norm_num : (0 : ℝ) ≤ 1)
    rwa [h1] at hpos
  have hR_ge_P : P M ≤ R v := by
    have h := (resolved_growth v hv hd (a := 0) (b := 1) le_rfl zero_le_one).1
    rw [sub_zero, Real.rpow_one, normalized_zero v, mul_one, normalized_one v hv] at h
    exact h
  have hR_pos : 0 < R v := lt_of_lt_of_le hP_pos hR_ge_P
  have hQ_le_R (k : ℕ) : normalized v k ≤ (R v) ^ k := by
    have h := (resolved_growth v hv hd (a := 0) (b := (k : ℝ)) le_rfl (Nat.cast_nonneg k)).1
    rw [sub_zero, Real.rpow_natCast, normalized_zero v, mul_one] at h
    exact h
  have hν_ae_nn : ∀ᵐ x ∂ν, 0 ≤ x := by
    rw [ae_iff]
    have heq : {x : ℝ | ¬0 ≤ x} = Set.Iio 0 := by ext x; simp
    rw [heq]; exact hν_nn
  have hgt_zero (c : ℝ) (hc : R v < c) : ν (Set.Ioi c) = 0 := by
    have hc_pos : 0 < c := hR_pos.trans hc
    have hbound (k : ℕ) : ν.real (Set.Ioi c) ≤ (R v / c) ^ k := by
      have h1 : c ^ k * ν.real (Set.Ioi c) ≤ ∫ x in Set.Ioi c, x ^ k ∂ν := by
        have hconst : c ^ k * ν.real (Set.Ioi c) = ∫ _ in Set.Ioi c, c ^ k ∂ν := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        rw [hconst]
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top ν _))
          (hν_mom k).1.integrableOn measurableSet_Ioi fun x hx =>
            pow_le_pow_left₀ hc_pos.le (le_of_lt hx) k
      have h2 : (∫ x in Set.Ioi c, x ^ k ∂ν) ≤ ∫ x, x ^ k ∂ν := by
        have h_ae : ∀ᵐ x ∂ν, (Set.Ioi c).indicator (fun t => t ^ k) x ≤ x ^ k := by
          filter_upwards [hν_ae_nn] with x hx
          by_cases hmem : x ∈ Set.Ioi c
          · rw [Set.indicator_of_mem hmem]
          · rw [Set.indicator_of_notMem hmem]; exact pow_nonneg hx k
        rw [← integral_indicator measurableSet_Ioi]
        exact integral_mono_ae ((hν_mom k).1.indicator measurableSet_Ioi) (hν_mom k).1 h_ae
      have h3 : c ^ k * ν.real (Set.Ioi c) ≤ (R v) ^ k :=
        (h1.trans h2).trans ((hν_mom k).2.le.trans (hQ_le_R k))
      rw [div_pow, le_div_iff₀ (pow_pos hc_pos k), mul_comm]
      exact h3
    have hlim : Tendsto (fun k : ℕ => (R v / c) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hR_pos.le hc_pos.le) ((div_lt_one hc_pos).mpr hc)
    have hle0 : ν.real (Set.Ioi c) ≤ 0 := ge_of_tendsto' hlim hbound
    have hreal0 : ν.real (Set.Ioi c) = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top ν _)
  have hIoi_R : ν (Set.Ioi (R v)) = 0 := by
    have hunion : Set.Ioi (R v) = ⋃ n : ℕ, Set.Ioi (R v + 1 / (n + 1 : ℝ)) := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_iUnion]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (x - R v))
        refine ⟨n, ?_⟩
        have hpos : 0 < x - R v := sub_pos.mpr hx
        have h1 : 1 / (n + 1 : ℝ) < x - R v := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hpos).mp hn
          nlinarith
        linarith
      · rintro ⟨n, hn⟩; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    rw [hunion]
    exact measure_iUnion_null fun n => hgt_zero _ (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
  have hcompl : ν (Set.Icc 0 (R v))ᶜ = 0 := by
    have hsub : (Set.Icc 0 (R v))ᶜ = Set.Iio 0 ∪ Set.Ioi (R v) := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_and_or, not_le]
    rw [hsub]
    exact measure_union_null hν_nn hIoi_R
  refine ⟨hR_pos, hIoi_R, hcompl, fun ε hε => ?_⟩
  by_contra hnot
  have hzero : ν (Set.Ioc (R v - ε) (R v)) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  have hIoi_zero : ν (Set.Ioi (R v - ε)) = 0 := by
    have hsub : Set.Ioi (R v - ε) = Set.Ioc (R v - ε) (R v) ∪ Set.Ioi (R v) := by
      ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx; by_cases hle : x ≤ R v; exact Or.inl ⟨hx, hle⟩; exact Or.inr (not_le.mp hle)
      · rintro (⟨hx, _⟩ | hx); exact hx; linarith
    rw [hsub]; exact measure_union_null hzero hIoi_R
  let b : ℝ := max 0 (R v - ε)
  have hb_nn : 0 ≤ b := le_max_left _ _
  have hb_lt : b < R v := max_lt hR_pos (by linarith)
  have hae_b : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 b := by
    have hnull : ν (Set.Icc 0 b)ᶜ = 0 := by
      have hsub : (Set.Icc 0 b)ᶜ ⊆ Set.Iio 0 ∪ Set.Ioi (R v - ε) := by
        intro x hx
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
        rcases hx with hlt | hgt
        · exact Or.inl hlt
        · exact Or.inr (lt_of_le_of_lt (le_max_right 0 (R v - ε)) hgt)
      exact measure_mono_null hsub (measure_union_null hν_nn hIoi_zero)
    exact ae_iff.mpr hnull
  have hQ_le_b (k : ℕ) : normalized v k ≤ b ^ k := by
    rw [← (hν_mom k).2]
    calc (∫ x, x ^ k ∂ν) ≤ ∫ _ : ℝ, b ^ k ∂ν := by
          refine integral_mono_ae (hν_mom k).1 (integrable_const _) ?_
          filter_upwards [hae_b] with x hx
          exact pow_le_pow_left₀ hx.1 hx.2 k
      _ = b ^ k := by rw [integral_const, probReal_univ, one_smul]
  have hroot_le (k : ℕ) (hk : 1 ≤ k) : Q M k ^ ((k : ℝ)⁻¹) ≤ b := by
    have hk_pos : (0 : ℝ) < k := by positivity
    rw [← normalized_nat v hv k]
    calc (normalized v k) ^ ((k : ℝ)⁻¹) ≤ (b ^ k) ^ ((k : ℝ)⁻¹) :=
          Real.rpow_le_rpow (normalized_nonneg v (Nat.cast_nonneg k)) (hQ_le_b k) (by positivity)
      _ = b := by
          rw [← Real.rpow_natCast b k, ← Real.rpow_mul hb_nn, mul_inv_cancel₀ hk_pos.ne', Real.rpow_one]
  have hlim := moment_limit v hv
  have hR_le_b : R v ≤ b := le_of_tendsto hlim (eventually_atTop.mpr ⟨1, hroot_le⟩)
  linarith

omit [DecidableEq E] in
/-- Corollary 8.1 Part 1: Any representing measure `ν` of a positive-diagonal PSD matrix satisfies
`Q_s(M) = ∫ x^s dν(x)` for ALL real `s > 0`, and has no atom at `0` (`ν {0} = 0`). -/
theorem representing_positive_real_moments [Nonempty I] [Nonempty E] {M : Matrix I I ℂ}
    (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν_nn : ν (Set.Iio 0) = 0)
    (hν_mom : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν ∧ (∫ x, x ^ k ∂ν) = normalized v k) :
    (∀ s : ℝ, 0 < s → Integrable (fun x : ℝ => x ^ s) ν ∧ (∫ x, x ^ s ∂ν) = normalized v s) ∧
    ν {0} = 0 := by
  have hsupp := representing_support_upper v hv hd hν_nn hν_mom
  have hR_pos : 0 < R v := hsupp.1
  have hν_ae : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 (R v) := ae_iff.mpr hsupp.2.2.1
  -- Realize M in ℂ^I using gram_vectors
  obtain ⟨v', hv'⟩ := gram_vectors (of_gram v hv)
  have hts_pos : 0 < tStar v (fun _ => 1) := tStar_pos v hv hd (fun _ => zero_lt_one)
  have hnorm_v' (s : ℝ) (hs : 0 ≤ s) : normalized v' s = normalized v s :=
    (normalized_eq_of_gram v hv v' hv' hd (by linarith)).symm
  -- Standard basis realization of the identity matrix 1 on I
  let e : I → I → ℂ := fun i j => if i = j then 1 else 0
  have he : ∀ i j : I, (1 : Matrix I I ℂ) i j = ∑ x, star (e i x) * e j x := by
    intro i j
    simp only [e, Matrix.one_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases h : i = j <;> simp [h, eq_comm]
  have he_diag : Diag (1 : Matrix I I ℂ) := fun i j hij => Matrix.one_apply_ne hij
  have he_pd : PositiveDiag (1 : Matrix I I ℂ) := fun i => by simp
  have hnorm_e (s : ℝ) (hs : 0 ≤ s) : normalized e s = 1 := by
    have h := orthogonal_moment e he he_diag hs
    have hP1 : P (1 : Matrix I I ℂ) = 1 := by
      unfold P; rw [Matrix.permanent_one, Complex.one_re]
    rw [h, hP1, Real.one_rpow]
  -- Normalized surface probability measure σ on Dir I
  let σ : Measure (Dir I) := ENNReal.ofReal ((area I).real Set.univ)⁻¹ • area I
  have harea_pos : 0 < (area I).real Set.univ := area_pos I
  have hσ_prob : IsProbabilityMeasure σ := by
    refine ⟨?_⟩
    simp only [σ, Measure.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_toReal (measure_ne_top (area I) Set.univ), ← ENNReal.ofReal_mul (inv_nonneg.mpr harea_pos.le)]
    change ENNReal.ofReal (((area I).real Set.univ)⁻¹ * (area I).real Set.univ) = 1
    rw [inv_mul_cancel₀ harea_pos.ne', ENNReal.ofReal_one]
  have hσ_int (g : Dir I → ℝ) :
      (∫ u, g u ∂σ) = (∫ u, g u ∂area I) / (area I).real Set.univ := by
    simp only [σ, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr harea_pos.le),
      smul_eq_mul, div_eq_inv_mul]
  -- Polar formula for normalized u s in ℂ^I
  have hpolar_norm (u : I → I → ℂ) (s : ℝ) (hs : 0 ≤ s) :
      normalized u s =
        (Real.Gamma ((Fintype.card I : ℝ) + s * (Fintype.card I : ℝ)) /
          (Real.Gamma (Fintype.card I : ℝ) * Real.Gamma (1 + s) ^ Fintype.card I)) *
        ∫ x : Dir I, (‖value u x.val.ofLp‖ ^ 2) ^ s ∂σ := by
    have hp := polar_ray_moment u (fun _ : I => (1 : ℝ)) (fun _ => zero_lt_one) hs
    dsimp only at hp
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Real.rpow_one] at hp
    have hW_eq (z : I → ℂ) : (∏ i, ‖herm (u i) z‖ ^ 2) = ‖value u z‖ ^ 2 := by
      unfold value; rw [norm_prod, Finset.prod_pow]; rfl
    simp_rw [hW_eq] at hp
    have hnorm_m : normalized u s = mixedMass u (fun _ => s) / Real.Gamma (1 + s) ^ Fintype.card I := by
      unfold normalized mixedMass productWeight value
      congr 1; congr 1; funext z; congr 1
      rw [norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]; rfl
    rw [hnorm_m, hp, ← hσ_int]
    ring
  -- Random variables fX(u) = |f_{v'}(u)|^2 and Y(x, u) = x * |f_e(u)|^2
  let fX : Dir I → ℝ := fun u => ‖value v' u.val.ofLp‖ ^ 2
  let Z : Dir I → ℝ := fun u => ‖value e u.val.ofLp‖ ^ 2
  let Y : ℝ × Dir I → ℝ := fun p => p.1 * Z p.2
  have hX_cont : Continuous fX := by
    dsimp [fX]; unfold value; fun_prop
  have hZ_cont : Continuous Z := by
    dsimp [Z]; unfold value; fun_prop
  have hY_cont : Continuous Y := continuous_fst.mul (hZ_cont.comp continuous_snd)
  have hX_bdd : ∀ u : Dir I, fX u ∈ Set.Icc 0 (U v') := fun u =>
    ⟨sq_nonneg _, le_csSup (values_bdd v' hv') ⟨u.val.ofLp, unit_radius u, rfl⟩⟩
  have hZ_bdd : ∀ u : Dir I, Z u ∈ Set.Icc 0 (U e) := fun u =>
    ⟨sq_nonneg _, le_csSup (values_bdd e he) ⟨u.val.ofLp, unit_radius u, rfl⟩⟩
  let B : ℝ := max (U v') (R v * U e) + 1
  have hB_pos : 0 < B := by
    have : 0 ≤ max (U v') (R v * U e) := le_trans (U_nonneg v') (le_max_left _ _)
    dsimp [B]; linarith
  -- Pushforward probability measures μX = σ.map fX and μY = (ν.prod σ).map Y
  let μX : Measure ℝ := σ.map fX
  let μY : Measure ℝ := (ν.prod σ).map Y
  have hμX_prob : IsProbabilityMeasure μX :=
    ⟨by rw [Measure.map_apply hX_cont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hμY_prob : IsProbabilityMeasure μY :=
    ⟨by rw [Measure.map_apply hY_cont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hμX_supp : μX (Set.Icc 0 B)ᶜ = 0 := by
    rw [Measure.map_apply hX_cont.measurable measurableSet_Icc.compl]
    refine measure_mono_null (t := ∅) (fun u hu => ?_) measure_empty
    exfalso; apply hu
    have hxu := hX_bdd u
    exact ⟨hxu.1, hxu.2.trans (by dsimp [B]; linarith [le_max_left (U v') (R v * U e)])⟩
  have hμY_supp : μY (Set.Icc 0 B)ᶜ = 0 := by
    rw [Measure.map_apply hY_cont.measurable measurableSet_Icc.compl]
    have hae_prod : ∀ᵐ p : ℝ × Dir I ∂(ν.prod σ), p.1 ∈ Set.Icc 0 (R v) := by
      have h1 : (ν.prod σ) ((Set.Icc 0 (R v))ᶜ ×ˢ Set.univ) = 0 := by
        rw [Measure.prod_prod, hsupp.2.2.1, zero_mul]
      rw [ae_iff]
      refine measure_mono_null (fun p hp => Set.mem_prod.mpr ⟨hp, Set.mem_univ _⟩) h1
    have hae_B : ∀ᵐ p : ℝ × Dir I ∂(ν.prod σ), Y p ∈ Set.Icc 0 B := by
      filter_upwards [hae_prod] with p hp
      have hzp := hZ_bdd p.2
      exact ⟨mul_nonneg hp.1 hzp.1,
        (mul_le_mul hp.2 hzp.2 hzp.1 hR_pos.le).trans (by dsimp [B]; linarith [le_max_right (U v') (R v * U e)])⟩
    exact ae_iff.mp hae_B
  -- Identical integer moments of μX and μY
  have hmom_XY (k : ℕ) : (∫ t, t ^ k ∂μX) = ∫ t, t ^ k ∂μY := by
    rw [integral_map hX_cont.measurable.aemeasurable (by fun_prop : Continuous fun t : ℝ => t ^ k).aestronglyMeasurable,
      integral_map hY_cont.measurable.aemeasurable (by fun_prop : Continuous fun t : ℝ => t ^ k).aestronglyMeasurable]
    have hY_pow : (fun p : ℝ × Dir I => (Y p) ^ k) = fun p => p.1 ^ k * (Z p.2) ^ k := by
      funext p; dsimp [Y]; rw [mul_pow]
    rw [hY_pow, integral_prod_mul (μ := ν) (ν := σ) (f := fun x : ℝ => x ^ k) (g := fun u : Dir I => (Z u) ^ k),
      (hν_mom k).2, ← hnorm_v' k (Nat.cast_nonneg k)]
    have hp1 := hpolar_norm v' k (Nat.cast_nonneg k)
    have hp2 := hpolar_norm e k (Nat.cast_nonneg k)
    rw [hnorm_e k (Nat.cast_nonneg k)] at hp2
    simp only [Real.rpow_natCast] at hp1 hp2
    have hfac_pos : 0 < Real.Gamma ((Fintype.card I : ℝ) + (k : ℝ) * (Fintype.card I : ℝ)) /
        (Real.Gamma (Fintype.card I : ℝ) * Real.Gamma (1 + (k : ℝ)) ^ Fintype.card I) := by
      have hm_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
      exact div_pos (Real.Gamma_pos_of_pos (by positivity))
        (mul_pos (Real.Gamma_pos_of_pos hm_pos) (pow_pos (Real.Gamma_pos_of_pos (by positivity)) _))
    rw [hp1]
    have hmul : (Real.Gamma ((Fintype.card I : ℝ) + (k : ℝ) * (Fintype.card I : ℝ)) /
        (Real.Gamma (Fintype.card I : ℝ) * Real.Gamma (1 + (k : ℝ)) ^ Fintype.card I)) *
        (∫ u : Dir I, Z u ^ k ∂σ) = 1 := hp2.symm
    calc (∫ u : Dir I, fX u ^ k ∂σ)
        = (∫ u : Dir I, fX u ^ k ∂σ) * 1 := (mul_one _).symm
      _ = (∫ u : Dir I, fX u ^ k ∂σ) *
          ((Real.Gamma ((Fintype.card I : ℝ) + (k : ℝ) * (Fintype.card I : ℝ)) /
            (Real.Gamma (Fintype.card I : ℝ) * Real.Gamma (1 + (k : ℝ)) ^ Fintype.card I)) *
            (∫ u : Dir I, Z u ^ k ∂σ)) := by rw [hmul]
      _ = _ := by ring
  -- Part 1: Positive real moments via φ(t) = t^s
  have hreal_mom : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ => x ^ s) ν ∧ (∫ x, x ^ s ∂ν) = normalized v s := by
    intro s hs
    have hint_s : Integrable (fun x : ℝ => x ^ s) ν := by
      refine (integrable_const ((R v) ^ s)).mono'
        (Real.continuous_rpow_const hs.le).aestronglyMeasurable ?_
      filter_upwards [hν_ae] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1 s)]
      exact Real.rpow_le_rpow hx.1 hx.2 hs.le
    refine ⟨hint_s, ?_⟩
    have hcont_s : Continuous (fun t : ℝ => t ^ s) := Real.continuous_rpow_const hs.le
    have heq_s := integral_eq_of_moments_eq hB_pos.le hμX_supp hμY_supp hmom_XY hcont_s.continuousOn
    rw [integral_map hX_cont.measurable.aemeasurable hcont_s.aestronglyMeasurable,
      integral_map hY_cont.measurable.aemeasurable hcont_s.aestronglyMeasurable] at heq_s
    have hY_rpow : ∀ᵐ p : ℝ × Dir I ∂(ν.prod σ), (Y p) ^ s = p.1 ^ s * (Z p.2) ^ s := by
      have hae_prod : ∀ᵐ p : ℝ × Dir I ∂(ν.prod σ), 0 ≤ p.1 := by
        have h1 : (ν.prod σ) (Set.Iio 0 ×ˢ Set.univ) = 0 := by rw [Measure.prod_prod, hν_nn, zero_mul]
        rw [ae_iff]; exact measure_mono_null (fun p hp => Set.mem_prod.mpr ⟨Set.mem_Iio.mpr (lt_of_not_ge (show ¬0 ≤ p.1 from hp)), Set.mem_univ _⟩) h1
      filter_upwards [hae_prod] with p hp
      exact Real.mul_rpow hp (sq_nonneg _)
    rw [integral_congr_ae hY_rpow,
      integral_prod_mul (μ := ν) (ν := σ) (f := fun x : ℝ => x ^ s) (g := fun u : Dir I => (Z u) ^ s)] at heq_s
    have hp1 := hpolar_norm v' s hs.le
    have hp2 := hpolar_norm e s hs.le
    rw [hnorm_e s hs.le] at hp2
    rw [← hnorm_v' s hs.le, hp1, heq_s]
    have hmul : (Real.Gamma ((Fintype.card I : ℝ) + s * (Fintype.card I : ℝ)) /
        (Real.Gamma (Fintype.card I : ℝ) * Real.Gamma (1 + s) ^ Fintype.card I)) *
        (∫ u : Dir I, Z u ^ s ∂σ) = 1 := hp2.symm
    calc (∫ x, x ^ s ∂ν) = (∫ x, x ^ s ∂ν) * 1 := (mul_one _).symm
      _ = (∫ x, x ^ s ∂ν) * ((Real.Gamma ((Fintype.card I : ℝ) + s * (Fintype.card I : ℝ)) /
            (Real.Gamma (Fintype.card I : ℝ) * Real.Gamma (1 + s) ^ Fintype.card I)) *
            (∫ u : Dir I, Z u ^ s ∂σ)) := by rw [hmul]
      _ = _ := by ring
  refine ⟨hreal_mom, ?_⟩
  -- Part 2: ν {0} = 0 by taking s = 1 / (n + 1) ↓ 0⁺
  have hlim_lhs : Tendsto (fun n : ℕ => ∫ x, x ^ (1 / (n + 1 : ℝ)) ∂ν) atTop
      (𝓝 (ν.real (Set.Ioi 0))) := by
    have hdom : Integrable (fun _ : ℝ => max 1 (R v)) ν := integrable_const _
    have hlim := tendsto_integral_of_dominated_convergence (f := (Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ))
      (fun _ : ℝ => max 1 (R v))
      (fun n => (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / (n + 1 : ℝ))).aestronglyMeasurable)
      hdom (fun n => ?_) ?_
    · rwa [integral_indicator_one measurableSet_Ioi] at hlim
    · filter_upwards [hν_ae] with x hx
      have hs_pos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      have hs_le1 : 1 / (n + 1 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1 _)]
      by_cases hx1 : x ≤ 1
      · calc x ^ (1 / (n + 1 : ℝ)) ≤ 1 ^ (1 / (n + 1 : ℝ)) :=
              Real.rpow_le_rpow hx.1 hx1 hs_pos.le
          _ = 1 := Real.one_rpow _
          _ ≤ max 1 (R v) := le_max_left _ _
      · push Not at hx1
        calc x ^ (1 / (n + 1 : ℝ)) ≤ x ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx1.le hs_le1
          _ = x := Real.rpow_one x
          _ ≤ R v := hx.2
          _ ≤ max 1 (R v) := le_max_right _ _
    · filter_upwards [hν_ae] with x hx
      by_cases hx0 : x = 0
      · subst hx0
        rw [Set.indicator_of_notMem (by simp)]
        have hconst (n : ℕ) : (0 : ℝ) ^ (1 / (n + 1 : ℝ)) = 0 :=
          Real.zero_rpow (by positivity)
        simp_rw [hconst]; exact tendsto_const_nhds
      · have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hxp)]
        dsimp only [Pi.one_apply]
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) := by
          have h := tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
          exact h.congr fun n => by dsimp [Function.comp_def]; rw [one_div]
        have hc : ContinuousAt (fun t : ℝ => x ^ t) 0 :=
          (Real.continuous_const_rpow hxp.ne').continuousAt
        simpa [Function.comp_def, Real.rpow_zero] using hc.tendsto.comp h0
  have hlim_rhs : Tendsto (fun n : ℕ => normalized v (1 / (n + 1 : ℝ))) atTop (𝓝 1) := by
    have hcont : ContinuousOn (logMoment v) (Set.Ici 0) := (unified_curvature_theorem v hv hd).1
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝[Set.Ici 0] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => by simp only [Set.mem_Ici]; positivity⟩
      have h := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      exact h.congr fun n => by dsimp [Function.comp_def]; rw [one_div]
    have hlog := (hcont 0 (Set.mem_Ici.mpr le_rfl)).tendsto.comp h0
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog
    have hlog0 : logMoment v 0 = 0 := by unfold logMoment; rw [normalized_zero v, Real.log_one]
    rw [hlog0, Real.exp_zero] at hexp
    refine hexp.congr fun n => ?_
    dsimp [Function.comp_def, logMoment]
    exact Real.exp_log (normalized_pos v hv hd (by positivity))
  have hcongr (n : ℕ) : (∫ x, x ^ (1 / (n + 1 : ℝ)) ∂ν) = normalized v (1 / (n + 1 : ℝ)) :=
    (hreal_mom (1 / (n + 1 : ℝ)) (by positivity)).2
  simp_rw [hcongr] at hlim_lhs
  have hIoi_one : ν.real (Set.Ioi 0) = 1 := tendsto_nhds_unique hlim_lhs hlim_rhs
  have hunion : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 := by
    ext x; simp [le_iff_eq_or_lt, eq_comm]
  have hdisj : Disjoint ({0} : Set ℝ) (Set.Ioi 0) :=
    Set.disjoint_singleton_left.mpr (by simp)
  have hIci_one : ν (Set.Ici 0) = 1 := by
    have hcomp : (Set.Ici (0 : ℝ))ᶜ = Set.Iio 0 := Set.compl_Ici
    have h1 := measure_compl (s := Set.Ici (0 : ℝ)) measurableSet_Ici (measure_ne_top ν _)
    rw [hcomp, hν_nn, measure_univ] at h1
    have hle : ν (Set.Ici 0) ≤ 1 := by rw [← measure_univ (μ := ν)]; exact measure_mono (Set.subset_univ _)
    exact le_antisymm hle (tsub_eq_zero_iff_le.mp h1.symm)
  have hIoi_enn : ν (Set.Ioi 0) = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν (Set.Ioi 0))]
    change ENNReal.ofReal (ν.real (Set.Ioi 0)) = 1
    rw [hIoi_one, ENNReal.ofReal_one]
  rw [hunion, measure_union hdisj measurableSet_Ioi, hIoi_enn] at hIci_one
  exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using hIci_one)

omit [DecidableEq E] in
/-- Corollary 8.1 Part 1 (unrestricted general PSD, without assuming `M.PosDef` or `PositiveDiag M`):
any representing probability measure `ν` on `Set.Ici 0` matching all integer moments `Q_k(M)` matches
`Q_s(M)` for every real `s > 0` and is unique; when `PositiveDiag M`, it also has no atom at `0`
and exact upper support endpoint `R v`. -/
theorem representing_general_psd [Nonempty I] [Nonempty E] {M : Matrix I I ℂ}
    (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν_nn : ν (Set.Iio 0) = 0)
    (hν_mom : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν ∧ (∫ x, x ^ k ∂ν) = normalized v k) :
    (∀ s : ℝ, 0 < s → Integrable (fun x : ℝ => x ^ s) ν ∧ (∫ x, x ^ s ∂ν) = normalized v s) ∧
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      μ (Set.Iio 0) = 0 →
      (∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ ∧ (∫ x, x ^ k ∂μ) = normalized v k) →
      μ = ν) ∧
    (PositiveDiag M →
      ν {0} = 0 ∧ ν (Set.Ioi (R v)) = 0 ∧ ∀ ε > 0, 0 < ν (Set.Ioc (R v - ε) (R v))) := by
  by_cases hd : PositiveDiag M
  · have hpos := representing_positive_real_moments v hv hd hν_nn hν_mom
    have hsupp := representing_support_upper v hv hd hν_nn hν_mom
    refine ⟨hpos.1, fun μ _ hμ_nn hμ_mom => ?_, fun _ => ⟨hpos.2, hsupp.2.1, hsupp.2.2.2⟩⟩
    have hsupp_μ := representing_support_upper v hv hd hμ_nn hμ_mom
    exact measure_eq_of_moments_eq hsupp.1.le hsupp_μ.2.2.1 hsupp.2.2.1
      (fun k => (hμ_mom k).2.trans (hν_mom k).2.symm)
  · have hex : ∃ i : I, v i = 0 := by
      unfold PositiveDiag at hd
      push Not at hd
      obtain ⟨i, hi⟩ := hd
      refine ⟨i, funext fun x => ?_⟩
      have hsum : (M i i).re = ∑ y : E, ‖v i y‖ ^ 2 := by
        rw [hv i i, Complex.re_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have h0 : ∑ y : E, ‖v i y‖ ^ 2 = 0 :=
        le_antisymm (hsum ▸ hi) (Finset.sum_nonneg fun y _ => sq_nonneg _)
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (‖v i y‖))).mp h0 x (Finset.mem_univ x)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hterm)
    obtain ⟨i₀, hi₀⟩ := hex
    have hval0 (z : E → ℂ) : value v z = 0 := by
      unfold value
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [hi₀]
    have hnorm0 (s : ℝ) (hs : 0 < s) : normalized v s = 0 := by
      unfold normalized
      have hzero : (fun z : E → ℂ => gauss z * ‖value v z‖ ^ (2 * s)) = fun _ => 0 := by
        funext z; rw [hval0 z, norm_zero, Real.zero_rpow (by linarith), mul_zero]
      rw [hzero, integral_zero, zero_div]
    have hae_zero (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ_nn : ρ (Set.Iio 0) = 0)
        (hρ_mom : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ρ ∧ (∫ x, x ^ k ∂ρ) = normalized v k) :
        ρ (Set.Icc (0 : ℝ) 0)ᶜ = 0 := by
      have hρ_ae_nn : ∀ᵐ x ∂ρ, 0 ≤ x := by
        rw [ae_iff]; have heq : {x : ℝ | ¬0 ≤ x} = Set.Iio 0 := by ext x; simp
        rw [heq]; exact hρ_nn
      have hint1 : Integrable (fun x : ℝ => x) ρ := by
        simpa only [pow_one] using (hρ_mom 1).1
      have hval1 : (∫ x : ℝ, x ∂ρ) = 0 := by
        have h := (hρ_mom 1).2
        simp only [pow_one, Nat.cast_one] at h
        rw [h, hnorm0 1 zero_lt_one]
      have hae0 : (fun x : ℝ => x) =ᵐ[ρ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hρ_ae_nn hint1).mp hval1
      have hnull : ρ ({0} : Set ℝ)ᶜ = 0 := ae_iff.mp hae0
      rwa [Set.Icc_self (0 : ℝ)]
    have hν_Icc := hae_zero ν hν_nn hν_mom
    have hν_ae0 : ∀ᵐ x ∂ν, x = 0 := by
      have h := ae_iff.mpr hν_Icc
      exact h.mono fun x hx => le_antisymm hx.2 hx.1
    refine ⟨fun s hs => ?_, fun μ _ hμ_nn hμ_mom => ?_, fun h => (hd h).elim⟩
    · have hae_rpow : (fun x : ℝ => (0 : ℝ)) =ᵐ[ν] (fun x : ℝ => x ^ s) :=
        hν_ae0.mono fun x hx => by dsimp only; rw [hx, Real.zero_rpow hs.ne']
      refine ⟨(integrable_zero ℝ ℝ ν).congr hae_rpow, ?_⟩
      rw [← integral_congr_ae hae_rpow, integral_zero, hnorm0 s hs]
    · exact measure_eq_of_moments_eq le_rfl (hae_zero μ hμ_nn hμ_mom) hν_Icc
        (fun k => (hμ_mom k).2.trans (hν_mom k).2.symm)

omit [DecidableEq E] [DecidableEq F] in
/-- Negative real moments of a representing measure `ν` when `M > 0`, via the entire Laplace transform
`G(z) = R(M)^{-z} F_M(z)` and Monotone Convergence / Tonelli. -/
lemma representing_negative_real_moments [Nonempty I] [Nonempty E] [Nonempty F] {M : Matrix I I ℂ}
    (hM : M.PosDef)
    (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (w : I → F → ℂ) (hw : ∀ i j, M⁻¹ i j = ∑ x, star (w i x) * w j x)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν_nn : ν (Set.Iio 0) = 0)
    (hν_mom : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν ∧ (∫ x, x ^ k ∂ν) = normalized v k)
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ => x ^ (-r)) ν ∧
    (∫ x, x ^ (-r) ∂ν) = (entireQ v w M ((-r : ℝ) : ℂ)).re := by
  have hdM : PositiveDiag M := posDef_positiveDiag hM
  have hsupp := representing_support_upper v hv hdM hν_nn hν_mom
  have hR_pos : 0 < R v := hsupp.1
  have hpos_mom := representing_positive_real_moments v hv hdM hν_nn hν_mom
  have hν_Ioc : ∀ᵐ x ∂ν, x ∈ Set.Ioc 0 (R v) := by
    have hnull : ν (Set.Ioc 0 (R v))ᶜ = 0 := by
      have hsub : (Set.Ioc 0 (R v))ᶜ = Set.Iio 0 ∪ {0} ∪ Set.Ioi (R v) := by
        ext x; simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iio,
          Set.mem_singleton_iff, Set.mem_Ioi, not_and_or, not_lt, not_le]
        constructor
        · rintro (h | h)
          · rcases lt_or_eq_of_le h with h1 | h2
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr h2)
          · exact Or.inr h
        · rintro ((h | rfl) | h)
          · exact Or.inl h.le
          · exact Or.inl le_rfl
          · exact Or.inr h
      rw [hsub]
      exact measure_union_null (measure_union_null hν_nn hpos_mom.2) hsupp.2.1
    exact ae_iff.mpr hnull
  have hent := entire_reciprocity_theorem hM v hv w hw
  -- Entire function G(z) = exp(-z * log R) * entireQ(z)
  let G : ℂ → ℂ := fun z => Complex.exp (-z * (Real.log (R v) : ℂ)) * entireQ v w M z
  have hG_entire : Differentiable ℂ G :=
    (Complex.differentiable_exp.comp (differentiable_id.neg.mul_const _)).mul hent.1
  let g : ℝ → ℝ := fun s => (G (s : ℂ)).re
  let V : ℝ → ℝ := fun x => Real.log (R v / x)
  have hV_nn : ∀ᵐ x ∂ν, 0 ≤ V x := by
    filter_upwards [hν_Ioc] with x hx
    exact Real.log_nonneg ((one_le_div hx.1).mpr hx.2)
  have hV_meas : Measurable V :=
    Real.measurable_log.comp (measurable_const.div measurable_id)
  -- For s > 0, g s = ∫ exp(-s * V x) dν
  have hg_pos (s : ℝ) (hs : 0 < s) : g s = ∫ x, Real.exp (-s * V x) ∂ν := by
    have hG_s : G (s : ℂ) = (((R v) ^ (-s) * normalized v s : ℝ) : ℂ) := by
      dsimp [G]
      rw [hent.2.2.1 s (by linarith)]
      rw [show -(s : ℂ) * (Real.log (R v) : ℂ) = ((Real.log (R v) * (-s) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hR_pos, Complex.ofReal_mul]
    have hg_val : g s = (R v) ^ (-s) * normalized v s := by
      dsimp [g]; rw [hG_s, Complex.ofReal_re]
    rw [hg_val, ← (hpos_mom.1 s hs).2, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hν_Ioc] with x hx
    dsimp [V]
    rw [mul_comm (-s), ← Real.rpow_def_of_pos (div_pos hR_pos hx.1),
      Real.div_rpow hR_pos.le hx.1.le, Real.rpow_neg hx.1.le, div_inv_eq_mul]
  -- Derivative formula on (0, ∞): iteratedDeriv k g s = (-1)^k ∫ V^k e^{-s V} dν
  have hVk_exp_bound (k : ℕ) {c : ℝ} (hc : 0 < c) :
      ∃ C > 0, ∀ u : ℝ, 0 ≤ u → u ^ k * Real.exp (-c * u) ≤ C := by
    obtain ⟨K, hKpos, hK⟩ := abs_pow_mul_exp_neg_bound hc k
    refine ⟨K, hKpos, fun u hu => ?_⟩
    have h1 := hK u
    rw [abs_of_nonneg hu] at h1
    have h2 : Real.exp (-(c / 2) * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact h1.trans (by nlinarith)
  have hderiv_pos : ∀ k : ℕ, ∀ s : ℝ, 0 < s →
      Integrable (fun x : ℝ => (V x) ^ k * Real.exp (-s * V x)) ν ∧
      iteratedDeriv k g s = (-1 : ℝ) ^ k * ∫ x, (V x) ^ k * Real.exp (-s * V x) ∂ν := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have hint : Integrable (fun x : ℝ => (V x) ^ 0 * Real.exp (-s * V x)) ν := by
        refine (integrable_const (1 : ℝ)).mono'
          ((hV_meas.pow_const 0).mul (Real.measurable_exp.comp (measurable_const.mul hV_meas))).aestronglyMeasurable ?_
        filter_upwards [hV_nn] with x hx
        rw [pow_zero, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      refine ⟨hint, ?_⟩
      simp only [iteratedDeriv_zero, pow_zero, one_mul]
      exact hg_pos s hs
    | succ k ih =>
      intro s hs
      have hint_succ : Integrable (fun x : ℝ => (V x) ^ (k + 1) * Real.exp (-s * V x)) ν := by
        obtain ⟨C, _, hC⟩ := hVk_exp_bound (k + 1) hs
        refine (integrable_const C).mono'
          ((hV_meas.pow_const (k + 1)).mul (Real.measurable_exp.comp (measurable_const.mul hV_meas))).aestronglyMeasurable ?_
        filter_upwards [hV_nn] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx _) (Real.exp_pos _).le)]
        exact hC (V x) hx
      refine ⟨hint_succ, ?_⟩
      let δ : ℝ := s / 2
      have hδ : 0 < δ := half_pos hs
      obtain ⟨C, _, hC⟩ := hVk_exp_bound (k + 1) hδ
      have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun t x => (V x) ^ k * Real.exp (-t * V x))
        (F' := fun t x => -((V x) ^ (k + 1) * Real.exp (-t * V x)))
        (Metric.ball_mem_nhds s hδ)
        (Eventually.of_forall fun t =>
          ((hV_meas.pow_const k).mul (Real.measurable_exp.comp (measurable_const.mul hV_meas))).aestronglyMeasurable)
        (ih s hs).1
        (((hV_meas.pow_const (k + 1)).mul (Real.measurable_exp.comp (measurable_const.mul hV_meas))).neg).aestronglyMeasurable
        (by
          filter_upwards [hV_nn] with x hx t ht
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
          have ht_ge : δ ≤ t := by dsimp [δ] at *; linarith
          rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx _) (Real.exp_pos _).le)]
          calc (V x) ^ (k + 1) * Real.exp (-t * V x)
              ≤ (V x) ^ (k + 1) * Real.exp (-δ * V x) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (pow_nonneg hx _)
            _ ≤ C := hC (V x) hx)
        (integrable_const C)
        (by
          filter_upwards [hV_nn] with x _ t _
          have hlin : HasDerivAt (fun u : ℝ => -u * V x) (-V x) t := by
            simpa using (hasDerivAt_id' t).fun_neg.mul_const (V x)
          have hexp := (Real.hasDerivAt_exp (-t * V x)).comp t hlin
          dsimp only [Function.comp_def] at hexp
          have hmul := hexp.const_mul ((V x) ^ k)
          convert hmul using 1; rw [pow_succ]; ring)).2
      have hnear : iteratedDeriv k g =ᶠ[𝓝 s] fun t => (-1 : ℝ) ^ k * ∫ x, (V x) ^ k * Real.exp (-t * V x) ∂ν := by
        filter_upwards [Ioi_mem_nhds hs] with t ht
        exact (ih t ht).2
      have hhd := (hd_int.const_mul ((-1 : ℝ) ^ k)).congr_of_eventuallyEq hnear
      rw [iteratedDeriv_succ, hhd.deriv, integral_neg, pow_succ]
      ring
  -- Let s = 1/(n+1) ↓ 0⁺ and use Monotone Convergence to identify ∫ V^k dν = (-1)^k iteratedDeriv k g 0
  have hVk_mom : ∀ k : ℕ, Integrable (fun x : ℝ => (V x) ^ k) ν ∧
      (∫ x, (V x) ^ k ∂ν) = (-1 : ℝ) ^ k * iteratedDeriv k g 0 := by
    intro k
    let sn (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
    have hsn_pos (n : ℕ) : 0 < sn n := by dsimp [sn]; positivity
    have hsn_lim : Tendsto sn atTop (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      exact h.congr fun n => by dsimp [sn, Function.comp_def]; rw [one_div]
    -- Continuity of iteratedDeriv k g at 0
    have hg_cont : Continuous (iteratedDeriv k g) := by
      have hrew : iteratedDeriv k g = fun t : ℝ => (iteratedDeriv k G (t : ℂ)).re :=
        funext fun t => iteratedDeriv_re_entire hG_entire k t
      rw [hrew]
      have hG_smooth : ContDiff ℂ ⊤ G :=
        contDiffOn_univ.mp ((hG_entire.differentiableOn.analyticOnNhd isOpen_univ).contDiffOn uniqueDiffOn_univ)
      exact Complex.continuous_re.comp ((hG_smooth.continuous_iteratedDeriv k (by simp)).comp Complex.continuous_ofReal)
    have hlim_val : Tendsto (fun n : ℕ => ∫ x, (V x) ^ k * Real.exp (-sn n * V x) ∂ν) atTop
        (𝓝 ((-1 : ℝ) ^ k * iteratedDeriv k g 0)) := by
      have h1 : Tendsto (fun n : ℕ => (-1 : ℝ) ^ k * iteratedDeriv k g (sn n)) atTop
          (𝓝 ((-1 : ℝ) ^ k * iteratedDeriv k g 0)) :=
        (hg_cont.continuousAt.tendsto.comp hsn_lim).const_mul _
      refine h1.congr fun n => ?_
      rw [(hderiv_pos k (sn n) (hsn_pos n)).2, ← mul_assoc, ← mul_pow]
      norm_num
    -- Monotone convergence for lintegral on V ≥ 0
    let F_n (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
      if 0 ≤ V x then ENNReal.ofReal ((V x) ^ k * Real.exp (-sn n * V x)) else 0
    let F_lim (x : ℝ) : ℝ≥0∞ :=
      if 0 ≤ V x then ENNReal.ofReal ((V x) ^ k) else 0
    have hF_meas (n : ℕ) : Measurable (F_n n) :=
      Measurable.ite (measurableSet_le measurable_const hV_meas)
        (((hV_meas.pow_const k).mul (Real.measurable_exp.comp (measurable_const.mul hV_meas))).ennreal_ofReal)
        measurable_const
    have hF_mono : ∀ x : ℝ, Monotone (fun n => F_n n x) := by
      intro x m n hmn
      dsimp [F_n]
      split_ifs with hx
      · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hx k))
        have hsn_le : sn n ≤ sn m :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        nlinarith
      · exact le_rfl
    have hF_tend : ∀ x : ℝ, Tendsto (fun n => F_n n x) atTop (𝓝 (F_lim x)) := by
      intro x
      dsimp [F_n, F_lim]
      split_ifs with hx
      · have hexp : Tendsto (fun n => (V x) ^ k * Real.exp (-sn n * V x)) atTop (𝓝 ((V x) ^ k)) := by
          have h := (Real.continuous_exp.continuousAt.tendsto.comp ((hsn_lim.neg).mul_const (V x))).const_mul ((V x) ^ k)
          simpa using h
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hexp
      · exact tendsto_const_nhds
    have hmct := lintegral_tendsto_of_tendsto_of_monotone (μ := ν) (f := F_n) (F := F_lim)
      (fun n => (hF_meas n).aemeasurable)
      (Eventually.of_forall hF_mono) (Eventually.of_forall hF_tend)
    have hl_eq (n : ℕ) : (∫⁻ x, F_n n x ∂ν) = ENNReal.ofReal (∫ x, (V x) ^ k * Real.exp (-sn n * V x) ∂ν) := by
      have hae : ∀ᵐ x ∂ν, F_n n x = ENNReal.ofReal ((V x) ^ k * Real.exp (-sn n * V x)) := by
        filter_upwards [hV_nn] with x hx; simp only [F_n, hx, ↓reduceIte]
      rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal (hderiv_pos k (sn n) (hsn_pos n)).1]
      filter_upwards [hV_nn] with x hx; exact mul_nonneg (pow_nonneg hx k) (Real.exp_pos _).le
    have hlim_enn : Tendsto (fun n => ∫⁻ x, F_n n x ∂ν) atTop
        (𝓝 (ENNReal.ofReal ((-1 : ℝ) ^ k * iteratedDeriv k g 0))) := by
      simp_rw [hl_eq]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_val
    have hl_lim : (∫⁻ x, F_lim x ∂ν) = ENNReal.ofReal ((-1 : ℝ) ^ k * iteratedDeriv k g 0) :=
      tendsto_nhds_unique hmct hlim_enn
    have hnn_val : 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k g 0 :=
      ge_of_tendsto' hlim_val fun n => integral_nonneg_of_ae (hV_nn.mono fun x hx =>
        mul_nonneg (pow_nonneg hx k) (Real.exp_pos _).le)
    have hint_Vk : Integrable (fun x : ℝ => (V x) ^ k) ν := by
      refine ⟨(hV_meas.pow_const k).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (hV_nn.mono fun x hx => pow_nonneg hx k)]
      have hae : ∀ᵐ x ∂ν, ENNReal.ofReal ((V x) ^ k) = F_lim x := by
        filter_upwards [hV_nn] with x hx; simp only [F_lim, hx, ↓reduceIte]
      rw [lintegral_congr_ae hae, hl_lim]
      exact ENNReal.ofReal_lt_top
    refine ⟨hint_Vk, ?_⟩
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_Vk (hV_nn.mono fun x hx => pow_nonneg hx k)
    have hae : ∀ᵐ x ∂ν, ENNReal.ofReal ((V x) ^ k) = F_lim x := by
      filter_upwards [hV_nn] with x hx; simp only [F_lim, hx, ↓reduceIte]
    rw [lintegral_congr_ae hae, hl_lim] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae (hV_nn.mono fun x hx => pow_nonneg hx k)) hnn_val).mp h1
  -- Taylor series of G at -r gives HasSum (fun k => ∫ (r * V)^k / k! dν) (g (-r))
  have htaylor_C := entire_taylor_hasSum hG_entire ((-r : ℝ) : ℂ)
  have htaylor_R : HasSum (fun k : ℕ => ∫ x, (r * V x) ^ k / (k.factorial : ℝ) ∂ν) (g (-r)) := by
    have hre := Complex.reCLM.hasSum htaylor_C
    refine hre.congr_fun fun k => ?_
    symm
    change (((-r : ℝ) : ℂ) ^ k / (k.factorial : ℂ) * iteratedDeriv k G 0).re = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← Complex.ofReal_zero, ← iteratedDeriv_re_entire hG_entire k 0]
    have hrew : (fun x : ℝ => (r * V x) ^ k / (k.factorial : ℝ)) =
        fun x => (r ^ k / (k.factorial : ℝ)) * (V x) ^ k := by
      funext x; rw [mul_pow]; ring
    rw [hrew, integral_const_mul, (hVk_mom k).2]
    have hneg : (-r) ^ k = (-1 : ℝ) ^ k * r ^ k := by rw [← mul_pow]; ring
    rw [hneg]; ring
  -- Tonelli for exp(r * V) = ∑' (r * V)^k / k!
  have hlint_exp : (∫⁻ x, ENNReal.ofReal (Real.exp (r * V x)) ∂ν) = ENNReal.ofReal (g (-r)) := by
    have hfun_ae : ∀ᵐ x ∂ν, ENNReal.ofReal (Real.exp (r * V x)) =
        ∑' k : ℕ, ENNReal.ofReal ((r * V x) ^ k / (k.factorial : ℝ)) := by
      filter_upwards [hV_nn] with x hx
      have hsumm : Summable (fun k : ℕ => (r * V x) ^ k / (k.factorial : ℝ)) :=
        Real.summable_pow_div_factorial (r * V x)
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div,
        ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (pow_nonneg (mul_nonneg hr.le hx) k) (by positivity)) hsumm]
    have hmeas_term (k : ℕ) :
        AEMeasurable (fun x : ℝ => ENNReal.ofReal ((r * V x) ^ k / (k.factorial : ℝ))) ν :=
      (((measurable_const.mul hV_meas).pow_const k).div_const _).ennreal_ofReal.aemeasurable
    rw [lintegral_congr_ae hfun_ae, lintegral_tsum hmeas_term]
    have hterm_eq (k : ℕ) : (∫⁻ x, ENNReal.ofReal ((r * V x) ^ k / (k.factorial : ℝ)) ∂ν) =
        ENNReal.ofReal (∫ x, (r * V x) ^ k / (k.factorial : ℝ) ∂ν) := by
      have hint_k : Integrable (fun x : ℝ => (r * V x) ^ k / (k.factorial : ℝ)) ν := by
        have hrew : (fun x : ℝ => (r * V x) ^ k / (k.factorial : ℝ)) =
            fun x => (r ^ k / (k.factorial : ℝ)) * (V x) ^ k := by funext x; rw [mul_pow]; ring
        rw [hrew]; exact (hVk_mom k).1.const_mul _
      exact (ofReal_integral_eq_lintegral_ofReal hint_k
        (hV_nn.mono fun x hx => div_nonneg (pow_nonneg (mul_nonneg hr.le hx) k) (by positivity))).symm
    simp_rw [hterm_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k => integral_nonneg_of_ae (hV_nn.mono fun x hx => div_nonneg (pow_nonneg (mul_nonneg hr.le hx) k) (by positivity)))
      htaylor_R.summable, htaylor_R.tsum_eq]
  have hint_exp : Integrable (fun x : ℝ => Real.exp (r * V x)) ν := by
    refine ⟨(Real.measurable_exp.comp (measurable_const.mul hV_meas)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le), hlint_exp]
    exact ENNReal.ofReal_lt_top
  have hval_exp : (∫ x, Real.exp (r * V x) ∂ν) = g (-r) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_exp (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    rw [hlint_exp] at h1
    have hg_nn : 0 ≤ g (-r) := htaylor_R.nonneg fun k =>
      integral_nonneg_of_ae (hV_nn.mono fun x hx => div_nonneg (pow_nonneg (mul_nonneg hr.le hx) k) (by positivity))
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => (Real.exp_pos _).le) hg_nn).mp h1
  -- Cancel (R v)^r > 0
  have hae_rel : ∀ᵐ x ∂ν, Real.exp (r * V x) = (R v) ^ r * x ^ (-r) := by
    filter_upwards [hν_Ioc] with x hx
    dsimp [V]
    rw [mul_comm r, ← Real.rpow_def_of_pos (div_pos hR_pos hx.1),
      Real.div_rpow hR_pos.le hx.1.le, Real.rpow_neg hx.1.le, div_eq_mul_inv]
  have hg_rel : g (-r) = (R v) ^ r * (entireQ v w M ((-r : ℝ) : ℂ)).re := by
    dsimp [g, G]
    rw [show -((-r : ℝ) : ℂ) * (Real.log (R v) : ℂ) = ((Real.log (R v) * r : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hR_pos,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hint_neg : Integrable (fun x : ℝ => x ^ (-r)) ν := by
    have h1 : Integrable (fun x : ℝ => ((R v) ^ r)⁻¹ * Real.exp (r * V x)) ν :=
      hint_exp.const_mul _
    refine h1.congr ?_
    filter_upwards [hae_rel] with x hx
    rw [hx, ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hR_pos r).ne', one_mul]
  refine ⟨hint_neg, ?_⟩
  rw [integral_congr_ae hae_rel, integral_const_mul, hg_rel] at hval_exp
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos hR_pos r).ne' hval_exp

/-- Corollary 8.1 (`cor:reciprocal`): For `M > 0`, a representing probability measure exists for `M`
iff one exists for `M⁻¹`; in that case they are unique, satisfy the exact reciprocal identity
`∫ φ(y) dν_{M⁻¹}(y) = (det M) ∫ φ(1/x) x⁻¹ dν_M(x)` for every bounded measurable `φ`, all positive
and negative real moments match `F_M`, and the exact support endpoints of `ν_M` are `1 / R(M⁻¹)` and `R(M)`. -/
theorem reciprocal_representation_theorem [Nonempty I] [Nonempty E] [Nonempty F] {M : Matrix I I ℂ}
    (hM : M.PosDef)
    (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (w : I → F → ℂ) (hw : ∀ i j, M⁻¹ i j = ∑ x, star (w i x) * w j x) :
    -- 1. Forward direction + exact formula + endpoints + uniqueness
    (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ν (Set.Iio 0) = 0 →
      (∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν ∧ (∫ x, x ^ k ∂ν) = normalized v k) →
      (∀ s : ℝ, 0 < s → Integrable (fun x : ℝ => x ^ s) ν ∧ (∫ x, x ^ s ∂ν) = normalized v s) ∧
      (∀ r : ℝ, 0 < r → Integrable (fun x : ℝ => x ^ (-r)) ν ∧ (∫ x, x ^ (-r) ∂ν) = (entireQ v w M ((-r : ℝ) : ℂ)).re) ∧
      (∃! ν_inv : Measure ℝ,
        IsProbabilityMeasure ν_inv ∧
        ν_inv (Set.Iio 0) = 0 ∧
        (∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) ν_inv ∧ (∫ y, y ^ k ∂ν_inv) = normalized w k) ∧
        (∀ (φ : ℝ → ℝ) (C : ℝ), Measurable φ → (∀ y, ‖φ y‖ ≤ C) →
          (∫ y, φ y ∂ν_inv) = (M.det).re * ∫ x, φ x⁻¹ * x⁻¹ ∂ν)) ∧
      (0 < R v ∧ 0 < R w ∧
       ν (Set.Iio (1 / R w)) = 0 ∧
       (∀ ε > 0, 0 < ν (Set.Ico (1 / R w) (1 / R w + ε))) ∧
       ν (Set.Ioi (R v)) = 0 ∧
       (∀ ε > 0, 0 < ν (Set.Ioc (R v - ε) (R v))))) ∧
    -- 2. Equivalence of existence between M and M⁻¹
    ((∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Set.Iio 0) = 0 ∧
        ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν ∧ (∫ x, x ^ k ∂ν) = normalized v k) ↔
     (∃ ν_inv : Measure ℝ, IsProbabilityMeasure ν_inv ∧ ν_inv (Set.Iio 0) = 0 ∧
        ∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) ν_inv ∧ (∫ y, y ^ k ∂ν_inv) = normalized w k)) := by
  have hfwd : ∀ {E₁ F₁ : Type} [Fintype E₁] [Fintype F₁] [DecidableEq E₁] [DecidableEq F₁]
      [Nonempty E₁] [Nonempty F₁] {A : Matrix I I ℂ} (hA : A.PosDef)
      (v₁ : I → E₁ → ℂ) (hv₁ : ∀ i j, A i j = ∑ x, star (v₁ i x) * v₁ j x)
      (w₁ : I → F₁ → ℂ) (hw₁ : ∀ i j, A⁻¹ i j = ∑ x, star (w₁ i x) * w₁ j x)
      (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ν (Set.Iio 0) = 0 →
      (∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν ∧ (∫ x, x ^ k ∂ν) = normalized v₁ k) →
      (∀ s : ℝ, 0 < s → Integrable (fun x : ℝ => x ^ s) ν ∧ (∫ x, x ^ s ∂ν) = normalized v₁ s) ∧
      (∀ r : ℝ, 0 < r → Integrable (fun x : ℝ => x ^ (-r)) ν ∧ (∫ x, x ^ (-r) ∂ν) = (entireQ v₁ w₁ A ((-r : ℝ) : ℂ)).re) ∧
      (∃! ν_inv : Measure ℝ,
        IsProbabilityMeasure ν_inv ∧
        ν_inv (Set.Iio 0) = 0 ∧
        (∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) ν_inv ∧ (∫ y, y ^ k ∂ν_inv) = normalized w₁ k) ∧
        (∀ (φ : ℝ → ℝ) (C : ℝ), Measurable φ → (∀ y, ‖φ y‖ ≤ C) →
          (∫ y, φ y ∂ν_inv) = (A.det).re * ∫ x, φ x⁻¹ * x⁻¹ ∂ν)) ∧
      (0 < R v₁ ∧ 0 < R w₁ ∧
       ν (Set.Iio (1 / R w₁)) = 0 ∧
       (∀ ε > 0, 0 < ν (Set.Ico (1 / R w₁) (1 / R w₁ + ε))) ∧
       ν (Set.Ioi (R v₁)) = 0 ∧
       (∀ ε > 0, 0 < ν (Set.Ioc (R v₁ - ε) (R v₁)))) := by
    intro E₁ F₁ _ _ _ _ _ _ A hA v₁ hv₁ w₁ hw₁ ν _ hν_nn hν_mom
    have hdA : PositiveDiag A := posDef_positiveDiag hA
    have hdAinv : PositiveDiag A⁻¹ := posDef_positiveDiag hA.inv
    have hdet_pos : 0 < (A.det).re := (posDef_det_real_pos hA).1
    have hsupp := representing_support_upper v₁ hv₁ hdA hν_nn hν_mom
    have hpos := representing_positive_real_moments v₁ hv₁ hdA hν_nn hν_mom
    have hneg : ∀ r : ℝ, 0 < r → Integrable (fun x : ℝ => x ^ (-r)) ν ∧
        (∫ x, x ^ (-r) ∂ν) = (entireQ v₁ w₁ A ((-r : ℝ) : ℂ)).re :=
      fun _ hr => representing_negative_real_moments hA v₁ hv₁ w₁ hw₁ hν_nn hν_mom hr
    have hent := entire_reciprocity_theorem hA v₁ hv₁ w₁ hw₁
    have hA_unit : IsUnit A.det :=
      isUnit_iff_ne_zero.mpr (fun h0 => hdet_pos.ne' (by simp [h0]))
    have hA_inv_inv : (A⁻¹)⁻¹ = A := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul A hA_unit)
    have hv₁' : ∀ i j, (A⁻¹)⁻¹ i j = ∑ x, star (v₁ i x) * v₁ j x := by rw [hA_inv_inv]; exact hv₁
    have hent_inv := entire_reciprocity_theorem hA.inv w₁ hw₁ v₁ hv₁'
    -- Positive a.e. for ν
    have hν_pos_ae : ∀ᵐ x ∂ν, 0 < x := by
      have hnull : ν (Set.Iic 0) = 0 := by
        have hsub : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := Set.Iio_union_right.symm
        rw [hsub]; exact measure_union_null hν_nn hpos.2
      rw [ae_iff]
      have heq : {x : ℝ | ¬0 < x} = Set.Iic 0 := by ext x; simp
      rw [heq]; exact hnull
    -- Construct reciprocal measure ν_inv = (ν.withDensity (det A * x⁻¹)).map (x⁻¹)
    let dens (x : ℝ) : ℝ := (A.det).re * x⁻¹
    have hdens_meas : Measurable dens := measurable_const.mul measurable_inv
    have hdens_nn : ∀ᵐ x ∂ν, 0 ≤ dens x := hν_pos_ae.mono fun x hx => mul_nonneg hdet_pos.le (inv_pos.mpr hx).le
    have hdens_int : Integrable dens ν := by
      have h1 := (hneg 1 zero_lt_one).1.const_mul (A.det).re
      refine h1.congr (Eventually.of_forall fun x => ?_)
      dsimp [dens]; rw [Real.rpow_neg_one]
    have hdens_val : (∫ x, dens x ∂ν) = 1 := by
      have hrew : (fun x : ℝ => dens x) = fun x => (A.det).re * x ^ (-1 : ℝ) := by
        funext x; dsimp [dens]; rw [Real.rpow_neg_one]
      rw [hrew, integral_const_mul, (hneg 1 zero_lt_one).2, hent.2.2.2.2.1 (-1)]
      have h0 : (-1 - (-1 : ℝ)) = 0 := by ring
      rw [h0, hent_inv.2.2.1 0 (by norm_num), Complex.ofReal_re, normalized_zero w₁,
        mul_one, mul_inv_cancel₀ hdet_pos.ne']
    let ν_dens : Measure ℝ := ν.withDensity (fun x => ENNReal.ofReal (dens x))
    let ν_inv : Measure ℝ := ν_dens.map Inv.inv
    have hν_dens_prob : IsProbabilityMeasure ν_dens := by
      refine ⟨?_⟩
      simp only [ν_dens, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [← ofReal_integral_eq_lintegral_ofReal hdens_int hdens_nn, hdens_val, ENNReal.ofReal_one]
    have hν_inv_prob : IsProbabilityMeasure ν_inv :=
      ⟨by rw [Measure.map_apply measurable_inv MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hν_inv_nn : ν_inv (Set.Iio 0) = 0 := by
      rw [Measure.map_apply measurable_inv measurableSet_Iio]
      have hpre : Inv.inv ⁻¹' Set.Iio (0 : ℝ) = Set.Iio 0 := by
        ext x; simp
      rw [hpre, withDensity_apply _ measurableSet_Iio]
      exact setLIntegral_measure_zero (Set.Iio 0) _ hν_nn
    have hν_inv_mom : ∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) ν_inv ∧ (∫ y, y ^ k ∂ν_inv) = normalized w₁ k := by
      intro k
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hneg_k := hneg ((k : ℝ) + 1) hk1
      have hint_dens : Integrable (fun x : ℝ => (x⁻¹) ^ k * dens x) ν := by
        have h1 := hneg_k.1.const_mul (A.det).re
        refine h1.congr ?_
        filter_upwards [hν_pos_ae] with x hx
        dsimp [dens]
        rw [Real.rpow_neg hx.le, Real.rpow_add hx, Real.rpow_natCast, Real.rpow_one, mul_inv, inv_pow]
        ring
      have hint_wd : Integrable (fun x : ℝ => (x⁻¹) ^ k) ν_dens := by
        rw [integrable_withDensity_iff_integrable_smul₀' hdens_meas.ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine hint_dens.congr ?_
        filter_upwards [hν_pos_ae] with x hx
        rw [ENNReal.toReal_ofReal (mul_nonneg hdet_pos.le (inv_pos.mpr hx).le), smul_eq_mul, mul_comm]
      have hint_k : Integrable (fun y : ℝ => y ^ k) ν_inv :=
        (integrable_map_measure (by fun_prop : Continuous fun y : ℝ => y ^ k).aestronglyMeasurable
          measurable_inv.aemeasurable).mpr hint_wd
      refine ⟨hint_k, ?_⟩
      rw [integral_map measurable_inv.aemeasurable (by fun_prop : Continuous fun y : ℝ => y ^ k).aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hdens_meas.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hae_eq : ∀ᵐ x ∂ν, (ENNReal.ofReal (dens x)).toReal • (x⁻¹) ^ k = (A.det).re * x ^ (-((k : ℝ) + 1)) := by
        filter_upwards [hν_pos_ae] with x hx
        rw [ENNReal.toReal_ofReal (mul_nonneg hdet_pos.le (inv_pos.mpr hx).le), smul_eq_mul]
        rw [Real.rpow_neg hx.le, Real.rpow_add hx, Real.rpow_natCast, Real.rpow_one, mul_inv, inv_pow]
        ring
      rw [integral_congr_ae hae_eq, integral_const_mul, hneg_k.2, hent.2.2.2.2.1 (-((k : ℝ) + 1))]
      have harg : -1 - -((k : ℝ) + 1) = (k : ℝ) := by ring
      rw [harg, hent_inv.2.2.1 (k : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) k]), Complex.ofReal_re,
        ← mul_assoc, mul_inv_cancel₀ hdet_pos.ne', one_mul]
    have hformula : ∀ (φ : ℝ → ℝ) (C : ℝ), Measurable φ → (∀ y, ‖φ y‖ ≤ C) →
        (∫ y, φ y ∂ν_inv) = (A.det).re * ∫ x, φ x⁻¹ * x⁻¹ ∂ν := by
      intro φ C hφ hC
      rw [integral_map measurable_inv.aemeasurable hφ.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hdens_meas.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
        ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hν_pos_ae] with x hx
      rw [ENNReal.toReal_ofReal (mul_nonneg hdet_pos.le (inv_pos.mpr hx).le), smul_eq_mul]
      ring
    -- Support of ν_inv gives lower endpoint 1 / R w₁ of ν
    have hsupp_inv := representing_support_upper w₁ hw₁ hdAinv hν_inv_nn hν_inv_mom
    have hRw_pos : 0 < R w₁ := hsupp_inv.1
    have hlow_zero : ν (Set.Iio (1 / R w₁)) = 0 := by
      have hIoo_zero : ν (Set.Ioo 0 (1 / R w₁)) = 0 := by
        have hpre : Inv.inv ⁻¹' Set.Ioi (R w₁) = Set.Ioo 0 (1 / R w₁) := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioo, one_div]
          constructor
          · intro hx
            have hxp : 0 < x := inv_pos.mp (hRw_pos.trans hx)
            exact ⟨hxp, (lt_inv_comm₀ hRw_pos hxp).mp hx⟩
          · rintro ⟨hxp, hlt⟩
            exact (lt_inv_comm₀ hRw_pos hxp).mpr hlt
        have h0 := hsupp_inv.2.1
        rw [Measure.map_apply measurable_inv measurableSet_Ioi, hpre,
          withDensity_apply _ measurableSet_Ioo] at h0
        have hae0 := (lintegral_eq_zero_iff hdens_meas.ennreal_ofReal).mp h0
        have hae_empty : ∀ᵐ x ∂(ν.restrict (Set.Ioo 0 (1 / R w₁))), False := by
          filter_upwards [hae0, ae_restrict_mem measurableSet_Ioo] with x hx hmem
          have hpos_d : 0 < dens x := mul_pos hdet_pos (inv_pos.mpr hmem.1)
          exact (ENNReal.ofReal_pos.mpr hpos_d).ne' hx
        rw [ae_iff] at hae_empty
        simpa [Measure.restrict_apply_univ] using hae_empty
      have hunion : Set.Iio (1 / R w₁) = Set.Iio 0 ∪ {0} ∪ Set.Ioo 0 (1 / R w₁) := by
        ext x; simp only [Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo]
        constructor
        · intro hx
          rcases lt_trichotomy x 0 with h1 | rfl | h2
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨h2, hx⟩
        · rintro ((h1 | rfl) | ⟨_, h2⟩)
          · exact h1.trans (by positivity)
          · positivity
          · exact h2
      rw [hunion]
      exact measure_union_null (measure_union_null hν_nn hpos.2) hIoo_zero
    have hlow_pos : ∀ ε > 0, 0 < ν (Set.Ico (1 / R w₁) (1 / R w₁ + ε)) := by
      intro ε hε
      let δ : ℝ := R w₁ - (1 / R w₁ + ε)⁻¹
      have hδ_pos : 0 < δ := by
        dsimp [δ]
        have h1 : 1 / R w₁ < 1 / R w₁ + ε := by linarith
        have h2 : (1 / R w₁ + ε)⁻¹ < (1 / R w₁)⁻¹ := inv_strictAnti₀ (by positivity) h1
        rw [show (1 / R w₁)⁻¹ = R w₁ by rw [one_div, inv_inv]] at h2
        linarith
      have hpos_inv := hsupp_inv.2.2.2 δ hδ_pos
      rw [Measure.map_apply measurable_inv measurableSet_Ioc, withDensity_apply _ (measurable_inv measurableSet_Ioc)] at hpos_inv
      have hsub : Inv.inv ⁻¹' Set.Ioc (R w₁ - δ) (R w₁) ⊆ Set.Ico (1 / R w₁) (1 / R w₁ + ε) := by
        intro x hx
        simp only [Set.mem_preimage, Set.mem_Ioc] at hx
        have hRw_sub : R w₁ - δ = (1 / R w₁ + ε)⁻¹ := by dsimp [δ]; ring
        rw [hRw_sub] at hx
        have hinv_pos : 0 < (1 / R w₁ + ε)⁻¹ := by positivity
        have hxp : 0 < x := inv_pos.mp (hinv_pos.trans hx.1)
        refine ⟨?_, ?_⟩
        · rw [one_div]; exact (inv_le_comm₀ hRw_pos hxp).mpr hx.2
        · have h1 := (lt_inv_comm₀ hinv_pos hxp).mp hx.1
          rwa [inv_inv] at h1
      by_contra hnot
      have hzero : ν (Set.Ico (1 / R w₁) (1 / R w₁ + ε)) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
      have hnull : ν (Inv.inv ⁻¹' Set.Ioc (R w₁ - δ) (R w₁)) = 0 := measure_mono_null hsub hzero
      rw [setLIntegral_measure_zero _ _ hnull] at hpos_inv
      exact lt_irrefl 0 hpos_inv
    -- Uniqueness of ν_inv
    have huniq : ∃! μ : Measure ℝ,
        IsProbabilityMeasure μ ∧
        μ (Set.Iio 0) = 0 ∧
        (∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) μ ∧ (∫ y, y ^ k ∂μ) = normalized w₁ k) ∧
        (∀ (φ : ℝ → ℝ) (C : ℝ), Measurable φ → (∀ y, ‖φ y‖ ≤ C) →
          (∫ y, φ y ∂μ) = (A.det).re * ∫ x, φ x⁻¹ * x⁻¹ ∂ν) := by
      refine ⟨ν_inv, ⟨hν_inv_prob, hν_inv_nn, hν_inv_mom, hformula⟩, fun μ ⟨hμ_prob, hμ_nn, hμ_mom, _⟩ => ?_⟩
      have hsupp_μ := representing_support_upper w₁ hw₁ hdAinv hμ_nn hμ_mom
      exact measure_eq_of_moments_eq hRw_pos.le hsupp_μ.2.2.1 hsupp_inv.2.2.1
        (fun k => (hμ_mom k).2.trans (hν_inv_mom k).2.symm)
    exact ⟨hpos.1, hneg, huniq, ⟨hsupp.1, hRw_pos, hlow_zero, hlow_pos, hsupp.2.1, hsupp.2.2.2⟩⟩
  refine ⟨fun ν _ hnn hmom => hfwd hM v hv w hw ν hnn hmom, ?_⟩
  constructor
  · rintro ⟨ν, hprob, hnn, hmom⟩
    obtain ⟨ν_inv, ⟨h1, h2, h3, _⟩, _⟩ := (hfwd hM v hv w hw ν hnn hmom).2.2.1
    exact ⟨ν_inv, h1, h2, h3⟩
  · rintro ⟨ν_inv, hprob, hnn, hmom⟩
    have hM_unit : IsUnit M.det :=
      isUnit_iff_ne_zero.mpr (fun h0 => (posDef_det_real_pos hM).1.ne' (by simp [h0]))
    have hinv_inv : (M⁻¹)⁻¹ = M := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul M hM_unit)
    have hv' : ∀ i j, (M⁻¹)⁻¹ i j = ∑ x, star (v i x) * v j x := by rw [hinv_inv]; exact hv
    obtain ⟨ν, ⟨h1, h2, h3, _⟩, _⟩ := (hfwd hM.inv w hw v hv' ν_inv hnn hmom).2.2.1
    exact ⟨ν, h1, h2, h3⟩

end ReciprocalRepresentation

/-! ### Corollary 8.2 (`cor:decay`): Decay at the Sphere Maximum and Zero Atoms -/

section SphereMaximumDecay

variable {I E F : Type} [Fintype I] [Fintype E] [Fintype F]
    [DecidableEq I] [DecidableEq E] [DecidableEq F]

omit [Fintype E] [Fintype F] [DecidableEq I] [DecidableEq E] [DecidableEq F] in
/-- Elementary clipping inequality: for `x : I → ℝ` with `x_i ≥ 0`,
`1 - ∏ x_i - ∑ (x_i - 1)_+ ≤ ∑ (1 - x_i)`. -/
private lemma clipping_inequality (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    1 - (∏ i, x i) - ∑ i, max (x i - 1) 0 ≤ ∑ i, (1 - x i) := by
  let y (i : I) : ℝ := min (x i) 1
  have hy_nn (i : I) : 0 ≤ y i := le_min (hx i) zero_le_one
  have hy_le1 (i : I) : y i ≤ 1 := min_le_right _ _
  have hprod_le : ∏ i, y i ≤ ∏ i, x i := by
    have haux (S : Finset I) : ∏ i ∈ S, y i ≤ ∏ i ∈ S, x i := by
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        exact mul_le_mul (min_le_left _ _) ih (Finset.prod_nonneg fun i _ => hy_nn i) (hx a)
    exact haux Finset.univ
  have hprod_le1 (S : Finset I) : ∏ i ∈ S, y i ≤ 1 := by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.prod_cons]
      have hp_nn : 0 ≤ ∏ i ∈ s, y i := Finset.prod_nonneg fun i _ => hy_nn i
      nlinarith [hy_nn a, hy_le1 a]
  have hbern (S : Finset I) : 1 - ∏ i ∈ S, y i ≤ ∑ i ∈ S, (1 - y i) := by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons]
      have hp_nn : 0 ≤ ∏ i ∈ s, y i := Finset.prod_nonneg fun i _ => hy_nn i
      have hp_le1 : ∏ i ∈ s, y i ≤ 1 := hprod_le1 s
      nlinarith [hy_nn a, hy_le1 a]
  have hterm (i : I) : 1 - y i = (1 - x i) + max (x i - 1) 0 := by
    dsimp [y]
    by_cases h : x i ≤ 1
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · push Not at h
      rw [min_eq_right h.le, max_eq_left (by linarith)]; ring
  have hsum : ∑ i, (1 - y i) = (∑ i, (1 - x i)) + ∑ i, max (x i - 1) 0 := by
    simp_rw [hterm, Finset.sum_add_distrib]
  linarith [hbern Finset.univ]

omit [Fintype I] [Fintype E] [Fintype F] [DecidableEq I] [DecidableEq E] [DecidableEq F] in
/-- Gamma-marginal second-moment bound `E_0[(s / U - 1)_+] ≤ 1 / √(s - 1)` for `s > 1`. -/
private lemma stoch_average_pos_part_le {s : ℝ} (hs : 1 < s) :
    Stoch.average s (fun x => max (s / x - 1) 0) ≤ 1 / Real.sqrt (s - 1) := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have hsm1 : 0 < s - 1 := sub_pos.mpr hs
  have hG_pos : 0 < Real.Gamma (1 + s) := Real.Gamma_pos_of_pos (by linarith)
  have hint_pow (t : ℝ) (ht : -1 < t) :
      IntegrableOn (fun x : ℝ => x ^ t * Real.exp (-x)) (Set.Ioi 0) ∧
      (∫ x in Set.Ioi (0 : ℝ), x ^ t * Real.exp (-x)) = Real.Gamma (1 + t) := by
    have hpos : 0 < 1 + t := by linarith
    have hconv : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((1 + t) - 1)) (Set.Ioi 0) :=
      Real.GammaIntegral_convergent hpos
    have hgam : Real.Gamma (1 + t) = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((1 + t) - 1) :=
      Real.Gamma_eq_integral hpos
    have hfun : (fun x : ℝ => Real.exp (-x) * x ^ ((1 + t) - 1)) = (fun x : ℝ => x ^ t * Real.exp (-x)) := by
      funext x; rw [add_sub_cancel_left, mul_comm]
    rw [hfun] at hconv hgam
    exact ⟨hconv, hgam.symm⟩
  have hw_meas : Measurable (Stoch.w s) :=
    (measurable_id.pow_const s).mul (Real.measurable_exp.comp measurable_neg)
  have hi0 := hint_pow s (by linarith)
  have hi1 := hint_pow (s - 1) (by linarith)
  have hi2 := hint_pow (s - 2) (by linarith)
  let c : ℝ := 1 / Real.sqrt (s - 1)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hint_sq : IntegrableOn (fun x : ℝ => Stoch.w s x * (s / x - 1) ^ 2) (Set.Ioi 0) := by
    have heq : Set.EqOn (fun x : ℝ => Stoch.w s x * (s / x - 1) ^ 2)
        (fun x => (s ^ 2 * (x ^ (s - 2) * Real.exp (-x)) -
          (2 * s) * (x ^ (s - 1) * Real.exp (-x))) + (x ^ s * Real.exp (-x))) (Set.Ioi 0) := by
      intro x hx
      have hxp : 0 < x := hx
      unfold Stoch.w
      have h1 : x ^ s * (x⁻¹) ^ 2 = x ^ (s - 2) := by
        rw [inv_pow, ← Real.rpow_natCast x 2, ← Real.rpow_neg hxp.le, ← Real.rpow_add hxp, Nat.cast_ofNat]; ring_nf
      have h2 : x ^ s * x⁻¹ = x ^ (s - 1) := by
        rw [← Real.rpow_neg_one x, ← Real.rpow_add hxp]; ring_nf
      calc x ^ s * Real.exp (-x) * (s / x - 1) ^ 2
          = s ^ 2 * ((x ^ s * (x⁻¹) ^ 2) * Real.exp (-x)) -
            2 * s * ((x ^ s * x⁻¹) * Real.exp (-x)) + x ^ s * Real.exp (-x) := by
            rw [div_eq_mul_inv]; ring
        _ = _ := by rw [h1, h2]
    have hsum_int : IntegrableOn (fun x : ℝ => (s ^ 2 * (x ^ (s - 2) * Real.exp (-x)) -
        (2 * s) * (x ^ (s - 1) * Real.exp (-x))) + (x ^ s * Real.exp (-x))) (Set.Ioi 0) :=
      ((hi2.1.const_mul (s ^ 2)).sub (hi1.1.const_mul (2 * s))).add hi0.1
    exact hsum_int.congr (ae_restrict_mem measurableSet_Ioi |>.mono fun x hx => (heq hx).symm)
  have hval_sq : Stoch.average s (fun x => (s / x - 1) ^ 2) = 1 / (s - 1) := by
    unfold Stoch.average
    have heq : Set.EqOn (fun x : ℝ => Stoch.w s x * (s / x - 1) ^ 2)
        (fun x => (s ^ 2 * (x ^ (s - 2) * Real.exp (-x)) -
          (2 * s) * (x ^ (s - 1) * Real.exp (-x))) + (x ^ s * Real.exp (-x))) (Set.Ioi 0) := by
      intro x hx
      have hxp : 0 < x := hx
      unfold Stoch.w
      have h1 : x ^ s * (x⁻¹) ^ 2 = x ^ (s - 2) := by
        rw [inv_pow, ← Real.rpow_natCast x 2, ← Real.rpow_neg hxp.le, ← Real.rpow_add hxp, Nat.cast_ofNat]; ring_nf
      have h2 : x ^ s * x⁻¹ = x ^ (s - 1) := by
        rw [← Real.rpow_neg_one x, ← Real.rpow_add hxp]; ring_nf
      calc x ^ s * Real.exp (-x) * (s / x - 1) ^ 2
          = s ^ 2 * ((x ^ s * (x⁻¹) ^ 2) * Real.exp (-x)) -
            2 * s * ((x ^ s * x⁻¹) * Real.exp (-x)) + x ^ s * Real.exp (-x) := by
            rw [div_eq_mul_inv]; ring
        _ = _ := by rw [h1, h2]
    have hsub_int : IntegrableOn (fun x : ℝ => s ^ 2 * (x ^ (s - 2) * Real.exp (-x)) -
        (2 * s) * (x ^ (s - 1) * Real.exp (-x))) (Set.Ioi 0) :=
      (hi2.1.const_mul (s ^ 2)).sub (hi1.1.const_mul (2 * s))
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      integral_add hsub_int hi0.1,
      integral_sub (hi2.1.const_mul (s ^ 2)) (hi1.1.const_mul (2 * s)),
      integral_const_mul, integral_const_mul, hi2.2, hi1.2, hi0.2]
    have hG1 : Real.Gamma (1 + s) = s * Real.Gamma s := by
      rw [add_comm, Real.Gamma_add_one hs0.ne']
    have hG2 : Real.Gamma s = (s - 1) * Real.Gamma (s - 1) := by
      have h := Real.Gamma_add_one hsm1.ne'
      rwa [show s - 1 + 1 = s by ring] at h
    have hGsm1_ne : Real.Gamma (s - 1) ≠ 0 := (Real.Gamma_pos_of_pos hsm1).ne'
    rw [show 1 + (s - 2) = s - 1 by ring, show 1 + (s - 1) = s by ring, hG1, hG2]
    field_simp [hs0.ne', hsm1.ne', hGsm1_ne]
    ring
  have hint_pos_part : IntegrableOn (fun x : ℝ => Stoch.w s x * max (s / x - 1) 0) (Set.Ioi 0) := by
    refine ((hint_sq.const_mul (1 / (2 * c))).add (hi0.1.const_mul (c / 2))).mono'
      (hw_meas.mul (((measurable_const.div measurable_id).sub measurable_const).max measurable_const)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hwx : 0 ≤ Stoch.w s x := (Stoch.w_pos hx s).le
    rw [Real.norm_of_nonneg (mul_nonneg hwx (le_max_right _ _))]
    have ham : max (s / x - 1) 0 ≤ (1 / (2 * c)) * (s / x - 1) ^ 2 + c / 2 := by
      have h1 : (max (s / x - 1) 0) ^ 2 ≤ (s / x - 1) ^ 2 := by
        by_cases h : 0 ≤ s / x - 1
        · rw [max_eq_left h]
        · push Not at h; rw [max_eq_right h.le, zero_pow two_ne_zero]; exact sq_nonneg _
      have h2 : 0 ≤ (max (s / x - 1) 0 - c) ^ 2 := sq_nonneg _
      have h3 : max (s / x - 1) 0 ≤ ((max (s / x - 1) 0) ^ 2 + c ^ 2) / (2 * c) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      calc max (s / x - 1) 0 ≤ ((max (s / x - 1) 0) ^ 2 + c ^ 2) / (2 * c) := h3
        _ ≤ ((s / x - 1) ^ 2 + c ^ 2) / (2 * c) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = (1 / (2 * c)) * (s / x - 1) ^ 2 + c / 2 := by field_simp [hc_pos.ne']
    dsimp only [Pi.add_apply]; unfold Stoch.w at *
    nlinarith
  have hle : Stoch.average s (fun x => max (s / x - 1) 0) ≤
      (1 / (2 * c)) * Stoch.average s (fun x => (s / x - 1) ^ 2) + c / 2 := by
    unfold Stoch.average
    have h1 : (∫ x in Set.Ioi (0 : ℝ), Stoch.w s x * max (s / x - 1) 0) ≤
        ∫ x in Set.Ioi (0 : ℝ), ((1 / (2 * c)) * (Stoch.w s x * (s / x - 1) ^ 2) + (c / 2) * (x ^ s * Real.exp (-x))) := by
      refine setIntegral_mono_on hint_pos_part ((hint_sq.const_mul _).add (hi0.1.const_mul _)) measurableSet_Ioi fun x hx => ?_
      have hwx : 0 ≤ Stoch.w s x := (Stoch.w_pos hx s).le
      have ham : max (s / x - 1) 0 ≤ (1 / (2 * c)) * (s / x - 1) ^ 2 + c / 2 := by
        have h1 : (max (s / x - 1) 0) ^ 2 ≤ (s / x - 1) ^ 2 := by
          by_cases h : 0 ≤ s / x - 1
          · rw [max_eq_left h]
          · push Not at h; rw [max_eq_right h.le, zero_pow two_ne_zero]; exact sq_nonneg _
        have h2 : 0 ≤ (max (s / x - 1) 0 - c) ^ 2 := sq_nonneg _
        have h3 : max (s / x - 1) 0 ≤ ((max (s / x - 1) 0) ^ 2 + c ^ 2) / (2 * c) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
        calc max (s / x - 1) 0 ≤ ((max (s / x - 1) 0) ^ 2 + c ^ 2) / (2 * c) := h3
          _ ≤ ((s / x - 1) ^ 2 + c ^ 2) / (2 * c) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = (1 / (2 * c)) * (s / x - 1) ^ 2 + c / 2 := by field_simp [hc_pos.ne']
      unfold Stoch.w at *; nlinarith
    rw [integral_add (hint_sq.const_mul _) (hi0.1.const_mul _),
      integral_const_mul, integral_const_mul, hi0.2] at h1
    rw [div_le_iff₀ hG_pos]
    have h2 : ((1 / (2 * c)) * ((∫ x in Set.Ioi (0 : ℝ), Stoch.w s x * (s / x - 1) ^ 2) / Real.Gamma (1 + s)) +
        c / 2) * Real.Gamma (1 + s) =
        (1 / (2 * c)) * (∫ x in Set.Ioi (0 : ℝ), Stoch.w s x * (s / x - 1) ^ 2) + (c / 2) * Real.Gamma (1 + s) := by
      field_simp [hG_pos.ne']
    linarith
  rw [hval_sq] at hle
  refine hle.trans_eq ?_
  dsimp [c]
  have hsq : Real.sqrt (s - 1) ^ 2 = s - 1 := Real.sq_sqrt hsm1.le
  have hne : Real.sqrt (s - 1) ≠ 0 := (Real.sqrt_pos.mpr hsm1).ne'
  field_simp [hsm1.ne', hne]
  nlinarith

/-- Corollary 8.2 (`cor:decay`): Quantitative curvature liminf, polynomial decay `O(s^{-c_M})`
at the sphere maximum, and absence of atoms at the support endpoints for nondiagonal `M`. -/
theorem sphere_maximum_decay_theorem [Nonempty I] [Nonempty E] {M : Matrix I I ℂ}
    (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M) :
    let D₀ := ∏ i, (M i i).re
    let cM := (7 / 24 : ℝ) * (1 - D₀ / R v)
    0 ≤ cM ∧
    (¬Diag M → 0 < cM) ∧
    (cM : EReal) ≤ Filter.liminf (fun s : ℝ => (s ^ 2 * iteratedDeriv 2 (logMoment v) s : EReal)) atTop ∧
    (∀ ε > 0, ∀ᶠ s : ℝ in atTop, cM - ε ≤ s ^ 2 * iteratedDeriv 2 (logMoment v) s) ∧
    (∃ C > 0, ∀ s : ℝ, 2 ≤ s → normalized v s / (R v) ^ s ≤ C * s ^ (-cM)) ∧
    ((fun s : ℝ => normalized v s / (R v) ^ s) =O[atTop] (fun s : ℝ => s ^ (-cM))) ∧
    (¬Diag M → ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ν (Set.Iio 0) = 0 →
      (∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν ∧ (∫ x, x ^ k ∂ν) = normalized v k) →
      ν {R v} = 0) := by
  intro D₀ cM
  have hD₀_pos : 0 < D₀ := Finset.prod_pos fun i _ => hd i
  have hP_pos : 0 < P M := by
    have h1 := normalized_one v hv
    have hpos := normalized_pos v hv hd (by norm_num : (0 : ℝ) ≤ 1)
    rwa [h1] at hpos
  have hR_ge_P : P M ≤ R v := by
    have h := (resolved_growth v hv hd (a := 0) (b := 1) le_rfl zero_le_one).1
    rw [sub_zero, Real.rpow_one, normalized_zero v, mul_one, normalized_one v hv] at h
    exact h
  have hR_pos : 0 < R v := lt_of_lt_of_le hP_pos hR_ge_P
  -- Show log D₀ ≤ L(1) ≤ log R, with strict inequality when ¬Diag M
  have hray_neg := ray_negative_theorem v hv hd (α := fun _ => 1) (fun _ => zero_lt_one)
  have horig := origin_curvature v hv hd (α := fun _ => 1) (fun _ => zero_lt_one)
  have hts_pos : 0 < tStar v (fun _ => 1) := tStar_pos v hv hd (fun _ => zero_lt_one)
  have hL_eq : ∀ s : ℝ, 0 ≤ s → rayLog v (fun _ => 1) s = logMoment v s := fun s _ => by
    rw [ray_constant]
  have hlogD₀_eq : deriv (rayLog v (fun _ => 1)) 0 = Real.log D₀ := by
    rw [horig.1]
    simp only [one_mul]
    exact (Real.log_prod fun i _ => (hd i).ne').symm
  have hL_diff : DifferentiableOn ℝ (rayLog v (fun _ => 1)) (Set.Ioi (-tStar v (fun _ => 1))) :=
    hray_neg.2.1.differentiableOn
  have hL'_diff : DifferentiableOn ℝ (deriv (rayLog v (fun _ => 1))) (Set.Ioi (-tStar v (fun _ => 1))) :=
    hray_neg.2.1.deriv.differentiableOn
  have hL'_mono : MonotoneOn (deriv (rayLog v (fun _ => 1))) (Set.Ioi (-tStar v (fun _ => 1))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _) hL'_diff.continuousOn
      (by rw [interior_Ioi]; exact hL'_diff) fun t ht => ?_
    rw [interior_Ioi] at ht
    have h2 := (hray_neg.2.2.2.1 t ht).1
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2
  have hL1_ge : Real.log D₀ ≤ logMoment v 1 := by
    have hcont : ContinuousOn (rayLog v (fun _ => 1)) (Set.Icc 0 1) :=
      hL_diff.continuousOn.mono fun x hx => by simp only [Set.mem_Ioi]; linarith [hx.1]
    have hdiff : DifferentiableOn ℝ (rayLog v (fun _ => 1)) (Set.Ioo 0 1) :=
      hL_diff.mono fun x hx => by simp only [Set.mem_Ioi]; linarith [hx.1]
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (rayLog v (fun _ => 1)) zero_lt_one hcont hdiff
    have hL0 : rayLog v (fun _ => 1) 0 = 0 := by
      rw [hL_eq 0 le_rfl]; unfold logMoment; rw [normalized_zero v, Real.log_one]
    rw [hL0, sub_zero, sub_zero, div_one, hL_eq 1 zero_le_one] at hslope
    have hmono := hL'_mono (by simp only [Set.mem_Ioi]; linarith) (by simp only [Set.mem_Ioi]; linarith [hc.1]) hc.1.le
    rw [hlogD₀_eq, hslope] at hmono
    exact hmono
  have hL1_le_R : logMoment v 1 ≤ Real.log (R v) := by
    unfold logMoment
    have h1 := (resolved_growth v hv hd (a := 0) (b := 1) le_rfl zero_le_one).1
    rw [sub_zero, Real.rpow_one, normalized_zero v, mul_one] at h1
    exact Real.log_le_log (normalized_pos v hv hd zero_le_one) h1
  have hD₀_le_R : D₀ ≤ R v := (Real.log_le_log_iff hD₀_pos hR_pos).mp (hL1_ge.trans hL1_le_R)
  have hcM_nn : 0 ≤ cM := by
    dsimp [cM]
    have : D₀ / R v ≤ 1 := (div_le_one hR_pos).mpr hD₀_le_R
    linarith
  have hcM_pos : ¬Diag M → 0 < cM := by
    intro hnd
    have hL'_strict : StrictMonoOn (deriv (rayLog v (fun _ => 1))) (Set.Ioi (-tStar v (fun _ => 1))) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi _) hL'_diff.continuousOn fun t ht => ?_
      rw [interior_Ioi] at ht
      have h2 := (hray_neg.2.2.2.1 t ht).2 hnd
      rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2
    have hcont : ContinuousOn (rayLog v (fun _ => 1)) (Set.Icc 0 1) :=
      hL_diff.continuousOn.mono fun x hx => by simp only [Set.mem_Ioi]; linarith [hx.1]
    have hdiff : DifferentiableOn ℝ (rayLog v (fun _ => 1)) (Set.Ioo 0 1) :=
      hL_diff.mono fun x hx => by simp only [Set.mem_Ioi]; linarith [hx.1]
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (rayLog v (fun _ => 1)) zero_lt_one hcont hdiff
    have hL0 : rayLog v (fun _ => 1) 0 = 0 := by
      rw [hL_eq 0 le_rfl]; unfold logMoment; rw [normalized_zero v, Real.log_one]
    rw [hL0, sub_zero, sub_zero, div_one, hL_eq 1 zero_le_one] at hslope
    have hlt := hL'_strict (by simp only [Set.mem_Ioi]; linarith) (by simp only [Set.mem_Ioi]; linarith [hc.1]) hc.1
    rw [hlogD₀_eq, hslope] at hlt
    have hD₀_lt_R : D₀ < R v := (Real.log_lt_log_iff hD₀_pos hR_pos).mp (hlt.trans_le hL1_le_R)
    dsimp [cM]
    have : D₀ / R v < 1 := (div_lt_one hR_pos).mpr hD₀_lt_R
    linarith
  -- Define H(s) = s * log R - logMoment v s
  let H (s : ℝ) : ℝ := s * Real.log (R v) - logMoment v s
  have hH0 : H 0 = 0 := by
    dsimp [H, logMoment]; rw [zero_mul, normalized_zero v, Real.log_one, sub_zero]
  have hH_nn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ H s := by
    dsimp [H, logMoment]
    have h1 := (resolved_growth v hv hd (a := 0) (b := s) le_rfl hs).1
    rw [sub_zero, normalized_zero v, mul_one] at h1
    have h2 := Real.log_le_log (normalized_pos v hv hd hs) h1
    rw [Real.log_rpow hR_pos] at h2
    linarith
  -- H is concave (i.e. -H is convex) on [0, ∞) and H' ≥ 0 on (0, ∞)
  have hH_step_le (s : ℝ) (hs : 1 < s) : H s - H (s - 1) ≤ H s / s := by
    have hconv : ConvexOn ℝ (Set.Ici 0) (logMoment v) := (unified_curvature_theorem v hv hd).2.1
    have hs0 : 0 < s := by linarith
    have ht0 : 0 ≤ (s - 1) / s := div_nonneg (by linarith) hs0.le
    have ht1 : 0 ≤ 1 / s := div_nonneg zero_le_one hs0.le
    have htsum : (s - 1) / s + 1 / s = 1 := by field_simp [hs0.ne']; ring
    have hcomb : ((s - 1) / s) • s + (1 / s) • (0 : ℝ) = s - 1 := by
      simp only [smul_eq_mul, mul_zero, add_zero]; field_simp [hs0.ne']
    have hineq := hconv.2 (Set.mem_Ici.mpr hs0.le) (Set.mem_Ici.mpr le_rfl) ht0 ht1 htsum
    rw [hcomb] at hineq
    simp only [smul_eq_mul] at hineq
    have hL0 : logMoment v 0 = 0 := by unfold logMoment; rw [normalized_zero v, Real.log_one]
    rw [hL0, mul_zero, add_zero] at hineq
    dsimp [H]
    have hdiv : (s * Real.log (R v) - logMoment v s) / s = Real.log (R v) - logMoment v s / s := by
      field_simp [hs0.ne']
    rw [hdiv]
    have hmul : (s - 1) / s * logMoment v s = logMoment v s - logMoment v s / s := by
      field_simp [hs0.ne']
    linarith
  -- Logarithmic upper bound H(s) ≤ C₀ * log s for s ≥ 2
  obtain ⟨C_gam, hC_gam⟩ := PateAllOrders.GammaAsymp.gamma_ratio_log_bound (m := Fintype.card I) Fintype.card_pos
  let C₀ : ℝ := max C_gam 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hH_log_bound (s : ℝ) (hs : 2 ≤ s) : H s ≤ C₀ * Real.log s := by
    have hs0 : 0 < s := by linarith
    have hm_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
    have hlow := equal_weight_sphere_lower v hv hd hs0
    dsimp only at hlow
    set m := Fintype.card I
    have hGms : 0 < Real.Gamma (1 + (m : ℝ) * s) := Real.Gamma_pos_of_pos (by positivity)
    have hGs : 0 < Real.Gamma (1 + s) ^ m := pow_pos (Real.Gamma_pos_of_pos (by linarith)) m
    have hmms : 0 < (m : ℝ) ^ ((m : ℝ) * s) := Real.rpow_pos_of_pos hm_pos _
    have hlog := Real.log_le_log (mul_pos (div_pos hGms (mul_pos hmms hGs)) (Real.rpow_pos_of_pos hR_pos s)) hlow
    rw [Real.log_mul (div_pos hGms (mul_pos hmms hGs)).ne' (Real.rpow_pos_of_pos hR_pos s).ne',
      Real.log_rpow hR_pos, Real.log_div hGms.ne' (mul_pos hmms hGs).ne'] at hlog
    have hflip : Real.log ((m : ℝ) ^ ((m : ℝ) * s) * Real.Gamma (1 + s) ^ m / Real.Gamma (1 + (m : ℝ) * s)) =
        Real.log ((m : ℝ) ^ ((m : ℝ) * s) * Real.Gamma (1 + s) ^ m) - Real.log (Real.Gamma (1 + (m : ℝ) * s)) :=
      Real.log_div (mul_pos hmms hGs).ne' hGms.ne'
    have hCbd := hC_gam s hs
    have hlogs_nn : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
    dsimp [H, logMoment]
    calc s * Real.log (R v) - Real.log (normalized v s)
        ≤ Real.log ((m : ℝ) ^ ((m : ℝ) * s) * Real.Gamma (1 + s) ^ m / Real.Gamma (1 + (m : ℝ) * s)) := by linarith
      _ ≤ C_gam * Real.log s := hCbd
      _ ≤ C₀ * Real.log s := mul_le_mul_of_nonneg_right (le_max_left _ _) hlogs_nn
  -- Main quantitative curvature lower bound for all s ≥ 2:
  -- s^2 * L''(s) ≥ cM - B / √s
  have hcurv_asymp : ∃ B ≥ 0, ∀ s : ℝ, 2 ≤ s →
      cM - B / Real.sqrt s ≤ s ^ 2 * iteratedDeriv 2 (logMoment v) s := by
    let m : ℕ := Fintype.card I
    let A : ℝ := 2 * C₀ / Real.sqrt 2
    let B₁ : ℝ := Real.exp A * (2 * C₀) + (m : ℝ) * Real.sqrt 2
    let B : ℝ := (7 / 24 : ℝ) * B₁ + (10 * (m : ℝ) / 24)
    refine ⟨B, by dsimp [B, B₁]; positivity, fun s hs => ?_⟩
    have hs0 : 0 < s := by linarith
    have hs1 : 1 < s := by linarith
    have hsm1 : 0 < s - 1 := by linarith
    have hsqrt_s : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
    -- Construct constant-s tilt model P
    let P := Tilt.Model.mk M v hv hd (fun _ => s) (fun _ => hs0)
    -- Step 1: E_s[(s / u_i - 1)_+] ≤ 1 / √(s - 1) via stochastic_dominance on truncations
    have hpos_part_int (i : I) : Integrable (fun z : E → ℂ => max (s / P.u i z - 1) 0) P.ν := by
      have hinv := (inverse_identity v hv hd (fun _ => s) (fun _ => hs0) i).1
      have hinv_ν : Integrable (fun z : E → ℂ => s / P.u i z) P.ν := by
        have h1 : Integrable (fun z : E → ℂ => s / P.u i z) P.μ := by
          rw [P.integrable]
          refine (hinv.const_mul s).congr (Eventually.of_forall fun z => ?_)
          dsimp [Tilt.Model.w, inverseDensity]
          rw [P.u_eq i z]; ring
        exact P.intν h1
      refine hinv_ν.mono' (((measurable_const.div (P.u_meas i)).sub measurable_const).max measurable_const).aestronglyMeasurable ?_
      filter_upwards [P.aeν] with z hz
      have hup : 0 < P.u i z := P.u_pos hz i
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith) (by positivity)
    have hpos_part_le (i : I) :
        (∫ z, max (s / P.u i z - 1) 0 ∂P.ν) ≤ 1 / Real.sqrt (s - 1) := by
      let fN (N : ℕ) (x : ℝ) : ℝ := min (max (s / x - 1) 0) (N : ℝ)
      have hfN_bd (N : ℕ) (x : ℝ) (hx : 0 < x) : ‖fN N x‖ ≤ (N : ℝ) := by
        dsimp [fN]
        have hnn : 0 ≤ min (max (s / x - 1) 0) (N : ℝ) :=
          le_min (le_max_right _ _) (Nat.cast_nonneg N)
        rw [abs_of_nonneg hnn]
        exact min_le_right _ _
      have hfN_anti (N : ℕ) : AntitoneOn (fN N) (Set.Ioi 0) := by
        intro x hx y hy hxy
        dsimp [fN]
        have hdiv : s / y ≤ s / x := div_le_div_of_nonneg_left hs0.le hx hxy
        exact min_le_min_right (N : ℝ) (max_le_max_right 0 (sub_le_sub_right hdiv 1))
      have hfN_le_avg (N : ℕ) : (∫ z, fN N (P.u i z) ∂P.ν) ≤ 1 / Real.sqrt (s - 1) := by
        have hdom := (P.stochastic_dominance i (f := fN N) (C := (N : ℝ)) (hfN_bd N) (hfN_anti N)).1
        have havg_le : Stoch.average s (fN N) ≤ Stoch.average s (fun x => max (s / x - 1) 0) := by
          unfold Stoch.average
          refine div_le_div_of_nonneg_right ?_ (Real.Gamma_pos_of_pos (by linarith)).le
          have hw_meas : Measurable (Stoch.w s) :=
            (measurable_id.pow_const s).mul (Real.measurable_exp.comp measurable_neg)
          have hint_fN : IntegrableOn (fun x => Stoch.w s x * fN N x) (Set.Ioi 0) := by
            refine ((Stoch.w_int hs0).const_mul (N : ℝ)).mono'
              (hw_meas.mul ((((measurable_const.div measurable_id).sub measurable_const).max measurable_const).min measurable_const)).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            rw [norm_mul, Real.norm_of_nonneg (Stoch.w_pos hx s).le, mul_comm]
            exact mul_le_mul_of_nonneg_right (hfN_bd N x hx) (Stoch.w_pos hx s).le
          have hint_max : IntegrableOn (fun x => Stoch.w s x * max (s / x - 1) 0) (Set.Ioi 0) := by
            have hinv_int : IntegrableOn (fun x => s * (x ^ (s - 1) * Real.exp (-x))) (Set.Ioi 0) := by
              have hconv : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 0) :=
                Real.GammaIntegral_convergent hs0
              have hfun : (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) = (fun x : ℝ => x ^ (s - 1) * Real.exp (-x)) := by
                funext x; ring
              rw [hfun] at hconv
              exact hconv.const_mul s
            refine hinv_int.mono'
              (hw_meas.mul (((measurable_const.div measurable_id).sub measurable_const).max measurable_const)).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            have hxp : 0 < x := hx
            rw [Real.norm_of_nonneg (mul_nonneg (Stoch.w_pos hx s).le (le_max_right _ _))]
            have hle : max (s / x - 1) 0 ≤ s / x := max_le (by linarith) (by positivity)
            unfold Stoch.w
            have hpow : x ^ s * (s / x) = s * x ^ (s - 1) := by
              rw [div_eq_mul_inv, mul_left_comm, ← Real.rpow_neg_one x, ← Real.rpow_add hxp]; ring_nf
            calc x ^ s * Real.exp (-x) * max (s / x - 1) 0
                ≤ x ^ s * Real.exp (-x) * (s / x) := mul_le_mul_of_nonneg_left hle (Stoch.w_pos hx s).le
              _ = s * (x ^ (s - 1) * Real.exp (-x)) := by rw [mul_right_comm, hpow]; ring
          exact setIntegral_mono_on hint_fN hint_max measurableSet_Ioi fun x hx =>
            mul_le_mul_of_nonneg_left (min_le_left _ _) (Stoch.w_pos hx s).le
        exact (hdom.trans havg_le).trans (stoch_average_pos_part_le hs1)
      have hlim_N : Tendsto (fun N : ℕ => ∫ z, fN N (P.u i z) ∂P.ν) atTop
          (𝓝 (∫ z, max (s / P.u i z - 1) 0 ∂P.ν)) := by
        refine tendsto_integral_of_dominated_convergence (fun z => max (s / P.u i z - 1) 0)
          (fun N => ((((measurable_const.div (P.u_meas i)).sub measurable_const).max measurable_const).min measurable_const).aestronglyMeasurable)
          (hpos_part_int i) (fun N => ?_) ?_
        · filter_upwards [P.aeν] with z _
          dsimp [fN]
          rw [abs_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg N))]
          exact min_le_left _ _
        · filter_upwards [P.aeν] with z _
          obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (s / P.u i z - 1) 0)
          refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
          dsimp [fN]
          exact min_eq_left (hN₀.trans (Nat.cast_le.mpr hN))
      exact le_of_tendsto' hlim_N hfN_le_avg
    -- Step 2: Product integral ∫ ∏ (s / u_i) dP.ν = D₀ * normalized v (s - 1) / normalized v s
    have hprod_int : Integrable (fun z : E → ℂ => ∏ i, (s / P.u i z)) P.ν ∧
        (∫ z, (∏ i, (s / P.u i z)) ∂P.ν) = D₀ * (normalized v (s - 1) / normalized v s) := by
      have hae_prod : ∀ᵐ z : E → ℂ ∂volume,
          P.w z * (∏ i, (s / P.u i z)) = D₀ * s ^ m * productWeight v (fun _ => s - 1) z := by
        filter_upwards [all_nonzero v hv hd] with z hz
        have hpos_i (i : I) : 0 < ‖herm (v i) z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hz i))
        dsimp [Tilt.Model.w, productWeight, D₀, m]
        have hprod_u : (∏ i, (s / P.u i z)) = s ^ Fintype.card I * (∏ i, (M i i).re) / ∏ i, ‖herm (v i) z‖ ^ 2 := by
          have hstep (i : I) : s / P.u i z = (s * (M i i).re) / ‖herm (v i) z‖ ^ 2 := by
            rw [P.u_eq i z, div_div_eq_mul_div]
          simp_rw [hstep, Finset.prod_div_distrib, Finset.prod_mul_distrib,
            Finset.prod_const, Finset.card_univ]
        rw [hprod_u]
        have hpow_split : (∏ i, (‖herm (v i) z‖ ^ 2) ^ s) / (∏ i, ‖herm (v i) z‖ ^ 2) =
            ∏ i, (‖herm (v i) z‖ ^ 2) ^ (s - 1) := by
          rw [← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Real.rpow_sub (hpos_i i), Real.rpow_one]
        calc gauss z * (∏ i, (‖herm (v i) z‖ ^ 2) ^ s) *
              (s ^ Fintype.card I * (∏ i, (M i i).re) / ∏ i, ‖herm (v i) z‖ ^ 2)
            = (∏ i, (M i i).re) * s ^ Fintype.card I *
              (gauss z * ((∏ i, (‖herm (v i) z‖ ^ 2) ^ s) / ∏ i, ‖herm (v i) z‖ ^ 2)) := by ring
          _ = _ := by rw [hpow_split]
      have hint_sm1 : Integrable (productWeight v (fun _ => s - 1)) volume := by
        have h := (ray_integrable_iff v hv hd (α := fun _ => 1) (fun _ => zero_lt_one) (s - 1)).mpr (by linarith)
        simpa only [mul_one] using h
      have hint_μ : Integrable (fun z : E → ℂ => ∏ i, (s / P.u i z)) P.μ := by
        rw [P.integrable]
        refine (hint_sm1.const_mul (D₀ * s ^ m)).congr ?_
        filter_upwards [hae_prod] with z hz
        rw [smul_eq_mul, hz]
      refine ⟨P.intν hint_μ, ?_⟩
      rw [P.integralν, P.integral]
      simp_rw [smul_eq_mul]
      rw [integral_congr_ae hae_prod, integral_const_mul]
      change D₀ * s ^ m * mixedMass v (fun _ => s - 1) / mixedMass v (fun _ => s) = _
      have hm_s : mixedMass v (fun _ => s) = normalized v s * Real.Gamma (1 + s) ^ m := by
        have h1 : normalized v s = mixedMass v (fun _ => s) / Real.Gamma (1 + s) ^ m := by
          unfold normalized mixedMass productWeight value; dsimp [m]
          congr 1; congr 1; funext z; congr 1
          rw [norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _)]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]; rfl
        rw [h1, div_mul_cancel₀ _ (pow_pos (Real.Gamma_pos_of_pos (by linarith)) m).ne']
      have hm_sm1 : mixedMass v (fun _ => s - 1) = normalized v (s - 1) * Real.Gamma s ^ m := by
        have h1 : normalized v (s - 1) = mixedMass v (fun _ => s - 1) / Real.Gamma (1 + (s - 1)) ^ m := by
          unfold normalized mixedMass productWeight value; dsimp [m]
          congr 1; congr 1; funext z; congr 1
          rw [norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _)]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]; rfl
        rw [show 1 + (s - 1) = s by ring] at h1
        rw [h1, div_mul_cancel₀ _ (pow_pos (Real.Gamma_pos_of_pos hs0) m).ne']
      rw [hm_s, hm_sm1]
      have hG_rec : Real.Gamma (1 + s) = s * Real.Gamma s := by
        rw [add_comm, Real.Gamma_add_one hs0.ne']
      rw [hG_rec, mul_pow]
      have hne1 : s ^ m ≠ 0 := (pow_pos hs0 m).ne'
      have hne2 : Real.Gamma s ^ m ≠ 0 := (pow_pos (Real.Gamma_pos_of_pos hs0) m).ne'
      have hne3 : normalized v s ≠ 0 := (normalized_pos v hv hd hs0.le).ne'
      field_simp [hne1, hne2, hne3]
    -- Step 3: Integrate clipping_inequality under P.ν to lower bound D(s)
    let D : ℝ := ∑ i, deficit M v (fun _ => s) i
    have hdef_eq (i : I) : deficit M v (fun _ => s) i = ∫ z, (1 - s / P.u i z) ∂P.ν := by
      have hinv := (inverse_identity v hv hd (fun _ => s) (fun _ => hs0) i).1
      have hinv_ν : Integrable (fun z : E → ℂ => s / P.u i z) P.ν := by
        have h1 : Integrable (fun z : E → ℂ => s / P.u i z) P.μ := by
          rw [P.integrable]
          refine (hinv.const_mul s).congr (Eventually.of_forall fun z => ?_)
          dsimp [Tilt.Model.w, inverseDensity]
          rw [P.u_eq i z]; ring
        exact P.intν h1
      rw [integral_sub (integrable_const 1) hinv_ν, integral_const, probReal_univ, one_smul,
        P.integralν, P.integral]
      unfold deficit inverseDensity
      congr 1
      rw [← mul_div_assoc, ← integral_const_mul]
      refine congrArg (fun g : (E → ℂ) → ℝ => (∫ z, g z) / mixedMass v (fun _ => s)) (funext fun z => ?_)
      rw [smul_eq_mul, P.u_eq i z]; dsimp [Tilt.Model.w]; ring
    have hD_lower : 1 - D₀ * (normalized v (s - 1) / normalized v s) - (m : ℝ) / Real.sqrt (s - 1) ≤ D := by
      have hinv_int (i : I) : Integrable (fun z : E → ℂ => 1 - s / P.u i z) P.ν := by
        have hinv := (inverse_identity v hv hd (fun _ => s) (fun _ => hs0) i).1
        have h1 : Integrable (fun z : E → ℂ => s / P.u i z) P.μ := by
          rw [P.integrable]
          refine (hinv.const_mul s).congr (Eventually.of_forall fun z => ?_)
          dsimp [Tilt.Model.w, inverseDensity]
          rw [P.u_eq i z]; ring
        exact (integrable_const 1).sub (P.intν h1)
      have h1m_int : Integrable (fun z : E → ℂ => 1 - ∏ i, (s / P.u i z)) P.ν :=
        (integrable_const 1).sub hprod_int.1
      have hsum_pp_int : Integrable (fun z : E → ℂ => ∑ i, max (s / P.u i z - 1) 0) P.ν :=
        integrable_finsetSum _ fun i _ => hpos_part_int i
      have hlhs_int : Integrable (fun z : E → ℂ =>
          (1 - ∏ i, (s / P.u i z)) - ∑ i, max (s / P.u i z - 1) 0) P.ν :=
        h1m_int.sub hsum_pp_int
      have hrhs_int : Integrable (fun z : E → ℂ => ∑ i, (1 - s / P.u i z)) P.ν :=
        integrable_finsetSum _ fun i _ => hinv_int i
      have hmono := integral_mono_ae hlhs_int hrhs_int (P.aeν.mono fun z hz =>
        clipping_inequality (fun i => s / P.u i z) fun i => div_nonneg hs0.le (P.u_pos hz i).le)
      rw [integral_sub h1m_int hsum_pp_int,
        integral_sub (integrable_const 1) hprod_int.1, integral_const, probReal_univ, one_smul,
        hprod_int.2, integral_finsetSum _ fun i _ => hpos_part_int i,
        integral_finsetSum _ fun i _ => hinv_int i] at hmono
      have hsum_pp : (∑ i, ∫ z, max (s / P.u i z - 1) 0 ∂P.ν) ≤ (m : ℝ) / Real.sqrt (s - 1) := by
        calc (∑ i : I, ∫ z, max (s / P.u i z - 1) 0 ∂P.ν)
            ≤ ∑ _ : I, (1 / Real.sqrt (s - 1)) := Finset.sum_le_sum fun i _ => hpos_part_le i
          _ = (m : ℝ) / Real.sqrt (s - 1) := by simp [m, div_eq_mul_inv]
      have hD_sum : D = ∑ i, ∫ z, (1 - s / P.u i z) ∂P.ν := Finset.sum_congr rfl fun i _ => hdef_eq i
      linarith
    -- Step 4: Upper bound Q_{s-1}/Q_s = R⁻¹ * exp(H(s) - H(s-1))
    have hratio_eq : normalized v (s - 1) / normalized v s = (R v)⁻¹ * Real.exp (H s - H (s - 1)) := by
      have h1 : 0 < normalized v (s - 1) := normalized_pos v hv hd hsm1.le
      have h2 : 0 < normalized v s := normalized_pos v hv hd hs0.le
      rw [← Real.exp_log (div_pos h1 h2), Real.log_div h1.ne' h2.ne', ← Real.exp_log (inv_pos.mpr hR_pos),
        ← Real.exp_add, Real.log_inv]
      congr 1; dsimp [H, logMoment]; ring
    have hHdiff_le : H s - H (s - 1) ≤ (2 * C₀) / Real.sqrt s := by
      have hlog_le : Real.log s ≤ 2 * Real.sqrt s := by
        have h1 : Real.log (Real.sqrt s) ≤ Real.sqrt s := by linarith [Real.log_le_sub_one_of_pos hsqrt_s]
        rw [Real.log_sqrt hs0.le] at h1; linarith
      calc H s - H (s - 1) ≤ H s / s := hH_step_le s hs1
        _ ≤ (C₀ * Real.log s) / s := div_le_div_of_nonneg_right (hH_log_bound s hs) hs0.le
        _ ≤ (C₀ * (2 * Real.sqrt s)) / s :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hC₀_pos.le) hs0.le
        _ = (2 * C₀) / Real.sqrt s := by
            have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
            field_simp [hs0.ne', hsqrt_s.ne']; linarith
    have hHdiff_le_A : H s - H (s - 1) ≤ A := by
      dsimp [A]
      exact hHdiff_le.trans (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr zero_lt_two)
        (Real.sqrt_le_sqrt hs))
    have hexp_le : Real.exp (H s - H (s - 1)) ≤ 1 + (Real.exp A * (2 * C₀)) / Real.sqrt s := by
      set u := H s - H (s - 1)
      by_cases hu : u ≤ 0
      · have h1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu
        have h2 : 0 ≤ (Real.exp A * (2 * C₀)) / Real.sqrt s := by positivity
        linarith
      · push Not at hu
        obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope Real.exp hu
          Real.continuous_exp.continuousOn Real.differentiable_exp.differentiableOn
        rw [Real.deriv_exp, Real.exp_zero, sub_zero] at hslope
        have hexp_u : Real.exp u - 1 = Real.exp ξ * u := by
          have h := hslope.symm; rw [div_eq_iff hu.ne'] at h; exact h
        have hξ_le : Real.exp ξ ≤ Real.exp A := Real.exp_le_exp.mpr (hξ.2.le.trans hHdiff_le_A)
        calc Real.exp u = 1 + Real.exp ξ * u := by linarith
          _ ≤ 1 + Real.exp A * ((2 * C₀) / Real.sqrt s) := by
              nlinarith [mul_le_mul hξ_le hHdiff_le hu.le (Real.exp_pos A).le]
          _ = 1 + (Real.exp A * (2 * C₀)) / Real.sqrt s := by ring
    have hsqrt_sm1 : 1 / Real.sqrt (s - 1) ≤ Real.sqrt 2 / Real.sqrt s := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hsm1) hsqrt_s, one_mul, ← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt (by linarith)
    have hD_clean : (1 - D₀ / R v) - B₁ / Real.sqrt s ≤ D := by
      have hD₀R_le1 : D₀ / R v ≤ 1 := (div_le_one hR_pos).mpr hD₀_le_R
      have h1 : D₀ * (normalized v (s - 1) / normalized v s) ≤
          D₀ / R v + (Real.exp A * (2 * C₀)) / Real.sqrt s := by
        rw [hratio_eq, ← mul_assoc, ← div_eq_mul_inv]
        calc (D₀ / R v) * Real.exp (H s - H (s - 1))
            ≤ (D₀ / R v) * (1 + (Real.exp A * (2 * C₀)) / Real.sqrt s) :=
              mul_le_mul_of_nonneg_left hexp_le (div_nonneg hD₀_pos.le hR_pos.le)
          _ = D₀ / R v + (D₀ / R v) * ((Real.exp A * (2 * C₀)) / Real.sqrt s) := by ring
          _ ≤ D₀ / R v + 1 * ((Real.exp A * (2 * C₀)) / Real.sqrt s) := by
              nlinarith [show 0 ≤ (Real.exp A * (2 * C₀)) / Real.sqrt s by positivity]
          _ = D₀ / R v + (Real.exp A * (2 * C₀)) / Real.sqrt s := by ring
      have h2 : (m : ℝ) / Real.sqrt (s - 1) ≤ ((m : ℝ) * Real.sqrt 2) / Real.sqrt s := by
        have := mul_le_mul_of_nonneg_left hsqrt_sm1 (Nat.cast_nonneg (α := ℝ) m)
        simpa only [mul_one_div, mul_div_assoc] using this
      dsimp [B₁]
      rw [add_div]
      linarith
    -- Step 5: Combine with high_curvature_lower and D ≤ m
    have hD_le_m : D ≤ (m : ℝ) := by
      have hdef_le1 (i : I) : deficit M v (fun _ => s) i ≤ 1 := by
        unfold deficit
        have hnn : 0 ≤ (∫ z, inverseDensity M v (fun _ => s) i z) / mixedMass v (fun _ => s) :=
          div_nonneg (integral_nonneg fun z => by
            unfold inverseDensity; exact div_nonneg (mixed_nonneg _ _ _) (div_nonneg (sq_nonneg _) (hd i).le))
            (mixed_pos v hv hd _ (fun _ => hs0.le)).le
        nlinarith
      calc D = ∑ i : I, deficit M v (fun _ => s) i := rfl
        _ ≤ ∑ _ : I, (1 : ℝ) := Finset.sum_le_sum fun i _ => hdef_le1 i
        _ = (m : ℝ) := by simp [m]
    have hD_nn : 0 ≤ D := Finset.sum_nonneg fun i _ => (deficit_real v hv hd (fun _ => s) (fun _ => hs0) i).1
    have hhigh := (high_curvature_lower v hv hd (s := s) (by linarith)).1
    have hcoeff_eq : Radial.highCoeff s = 7 / 24 - 10 / (24 * (s + 1)) := by
      unfold Radial.highCoeff
      have hne : s + 1 ≠ 0 := by linarith
      field_simp [hne]; ring
    have hinv_le : 1 / (s + 1) ≤ 1 / Real.sqrt s := by
      have h1 : Real.sqrt s ≤ s + 1 := by
        have : Real.sqrt s ≤ s := by
          rw [Real.sqrt_le_left hs0.le]; nlinarith
        linarith
      exact one_div_le_one_div_of_le hsqrt_s h1
    calc cM - B / Real.sqrt s
        = (7 / 24 : ℝ) * ((1 - D₀ / R v) - B₁ / Real.sqrt s) - (10 * (m : ℝ) / 24) * (1 / Real.sqrt s) := by
          dsimp [cM, B]; ring
      _ ≤ (7 / 24 : ℝ) * D - (10 / (24 * (s + 1))) * D := by
          have hterm1 : (7 / 24 : ℝ) * ((1 - D₀ / R v) - B₁ / Real.sqrt s) ≤ (7 / 24 : ℝ) * D :=
            mul_le_mul_of_nonneg_left hD_clean (by norm_num)
          have hterm2 : (10 / (24 * (s + 1))) * D ≤ (10 * (m : ℝ) / 24) * (1 / Real.sqrt s) := by
            have hsp1 : s + 1 ≠ 0 := by linarith
            calc (10 / (24 * (s + 1))) * D
                ≤ (10 / (24 * (s + 1))) * (m : ℝ) := mul_le_mul_of_nonneg_left hD_le_m (by positivity)
              _ = (10 * (m : ℝ) / 24) * (1 / (s + 1)) := by field_simp [hsp1]
              _ ≤ (10 * (m : ℝ) / 24) * (1 / Real.sqrt s) :=
                  mul_le_mul_of_nonneg_left hinv_le (by positivity)
          linarith
      _ = Radial.highCoeff s * D := by rw [hcoeff_eq]; ring
      _ ≤ s ^ 2 * iteratedDeriv 2 (logMoment v) s := hhigh
  obtain ⟨B, hB_nn, hB⟩ := hcurv_asymp
  -- Consequence 1: ∀ ε > 0, ∀ᶠ s, cM - ε ≤ s^2 L''(s)
  have hliminf_eps : ∀ ε > 0, ∀ᶠ s : ℝ in atTop, cM - ε ≤ s ^ 2 * iteratedDeriv 2 (logMoment v) s := by
    intro ε hε
    filter_upwards [eventually_ge_atTop (max 2 ((B / ε) ^ 2 + 1))] with s hs
    have hs2 : 2 ≤ s := (le_max_left _ _).trans hs
    have hBs : B / Real.sqrt s ≤ ε := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
      have h1 : (B / ε) ^ 2 ≤ s := by linarith [(le_max_right 2 ((B / ε) ^ 2 + 1)).trans hs]
      have h2 : B / ε ≤ Real.sqrt s := (Real.le_sqrt (by positivity) (by linarith)).mpr h1
      linarith [(div_le_iff₀ hε).mp h2]
    linarith [hB s hs2]
  -- Consequence 2: (cM : EReal) ≤ liminf (s^2 L''(s)) in EReal
  have hliminf_ereal : (cM : EReal) ≤
      Filter.liminf (fun s : ℝ => (s ^ 2 * iteratedDeriv 2 (logMoment v) s : EReal)) atTop := by
    refine le_of_forall_lt_imp_le_of_dense fun a ha =>
      Filter.le_liminf_of_le (by isBoundedDefault) ?_
    induction a with
    | bot => exact Eventually.of_forall fun _ => bot_le
    | top => exact (not_lt_of_ge le_top ha).elim
    | coe r =>
      have hr : r < cM := EReal.coe_lt_coe_iff.mp ha
      filter_upwards [hliminf_eps (cM - r) (sub_pos.mpr hr)] with s hs
      exact EReal.coe_le_coe_iff.mpr (by linarith)
  -- Consequence 3: Double integration via monotoneOn_of_deriv_nonneg -> Q_s / R^s ≤ C * s^{-cM}
  have hdecay_explicit : ∃ C > 0, ∀ s : ℝ, 2 ≤ s → normalized v s / (R v) ^ s ≤ C * s ^ (-cM) := by
    -- Helper: logMoment v = rayLog v (fun _ => 1) on (0, ∞) so smooth & differentiable
    have hLM_smooth : ContDiffOn ℝ ⊤ (logMoment v) (Set.Ioi 0) := (unified_curvature_theorem v hv hd).2.2.1
    have hLM_diff (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ (logMoment v) t :=
      (hLM_smooth.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by simp)
    have hLM_eq_on : Set.EqOn (logMoment v) (rayLog v (fun _ => 1)) (Set.Ioi 0) :=
      fun t ht => (hL_eq t ht.le).symm
    have hLM'_eq (t : ℝ) (ht : 0 < t) : deriv (logMoment v) t = deriv (rayLog v (fun _ => 1)) t :=
      (hLM_eq_on.eventuallyEq_of_mem (Ioi_mem_nhds ht)).deriv_eq
    have hLM'_diff (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ (deriv (logMoment v)) t := by
      have h1 : DifferentiableAt ℝ (deriv (rayLog v (fun _ => 1))) t :=
        hL'_diff.differentiableAt (Ioi_mem_nhds (by linarith))
      exact h1.congr_of_eventuallyEq (Filter.mem_of_superset (Ioi_mem_nhds ht) fun x hx => hLM'_eq x hx)
    have hLM'_le (t : ℝ) (ht : 0 < t) : deriv (logMoment v) t ≤ Real.log (R v) := by
      have h := resolved_triangle v hv hd ht
      linarith [h.2.2.2.2.1, h.2.2.2.2.2.2.2.1]
    -- First integration: F₁(t) = L'(t) + cM / t - (2/3) B t^(-3/2) is monotone on [2, ∞)
    let F₁ (t : ℝ) : ℝ := deriv (logMoment v) t + cM / t - (2 / 3 : ℝ) * B * t ^ (-(3 / 2 : ℝ))
    have hF₁_deriv (t : ℝ) (ht : 2 ≤ t) :
        HasDerivAt F₁ (iteratedDeriv 2 (logMoment v) t - cM / t ^ 2 + B * t ^ (-(5 / 2 : ℝ))) t := by
      have ht0 : 0 < t := by linarith
      have hd1 : HasDerivAt (deriv (logMoment v)) (iteratedDeriv 2 (logMoment v) t) t := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hLM'_diff t ht0).hasDerivAt
      have hd2 : HasDerivAt (fun x : ℝ => cM / x) (-cM / t ^ 2) t := by
        have h := (hasDerivAt_inv ht0.ne').const_mul cM
        have hfun : (fun x : ℝ => cM * x⁻¹) = (fun x : ℝ => cM / x) := funext fun x => (div_eq_mul_inv cM x).symm
        rw [hfun] at h
        convert h using 1
        field_simp [ht0.ne']
      have hd3 : HasDerivAt (fun x : ℝ => (2 / 3 : ℝ) * B * x ^ (-(3 / 2 : ℝ)))
          (-B * t ^ (-(5 / 2 : ℝ))) t := by
        have h := (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl ht0.ne')).const_mul ((2 / 3 : ℝ) * B)
        convert h using 1
        norm_num; ring
      have hcomb := (hd1.add hd2).fun_sub hd3
      convert hcomb using 1; ring
    have hF₁_mono : MonotoneOn F₁ (Set.Ici 2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 2)
        (fun t ht => (hF₁_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hF₁_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      have ht2 : 2 ≤ t := interior_subset ht
      have ht0 : 0 < t := by linarith
      rw [(hF₁_deriv t ht2).deriv]
      have hcurv := hB t ht2
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht0
      have hrew : B * t ^ (-(5 / 2 : ℝ)) = (B / Real.sqrt t) / t ^ 2 := by
        rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, Real.sqrt_eq_rpow, div_div,
          ← Real.rpow_natCast t 2, ← Real.rpow_add ht0]
        congr 2; norm_num
      rw [hrew]
      have h1 := div_le_div_of_nonneg_right hcurv ht2_pos.le
      rw [mul_div_cancel_left₀ _ ht2_pos.ne', sub_div] at h1
      linarith
    have hH'_lower (s : ℝ) (hs : 2 ≤ s) :
        cM / s - (2 / 3 : ℝ) * B * s ^ (-(3 / 2 : ℝ)) ≤ Real.log (R v) - deriv (logMoment v) s := by
      have hbound (T : ℝ) (hT : s ≤ T) :
          F₁ s ≤ Real.log (R v) + cM / T := by
        have hT2 : 2 ≤ T := hs.trans hT
        have hT0 : 0 < T := by linarith
        have h1 := hF₁_mono hs hT2 hT
        have h2 : deriv (logMoment v) T ≤ Real.log (R v) := hLM'_le T hT0
        have h3 : 0 ≤ (2 / 3 : ℝ) * B * T ^ (-(3 / 2 : ℝ)) := by positivity
        dsimp [F₁] at h1 ⊢
        linarith
      have hlim : Tendsto (fun T : ℝ => Real.log (R v) + cM / T) atTop (𝓝 (Real.log (R v))) := by
        have h := (tendsto_const_nhds (x := Real.log (R v))).add ((tendsto_const_nhds (x := cM)).div_atTop tendsto_id)
        simpa using h
      have hF₁_le : F₁ s ≤ Real.log (R v) :=
        ge_of_tendsto hlim (eventually_ge_atTop s |>.mono hbound)
      dsimp [F₁] at hF₁_le
      linarith
    -- Second integration: F₂(t) = H(t) - cM * log t - (4/3) B t^(-1/2) is monotone on [2, ∞)
    let F₂ (t : ℝ) : ℝ := H t - cM * Real.log t - (4 / 3 : ℝ) * B * t ^ (-(1 / 2 : ℝ))
    have hF₂_deriv (t : ℝ) (ht : 2 ≤ t) :
        HasDerivAt F₂ ((Real.log (R v) - deriv (logMoment v) t) - cM / t + (2 / 3 : ℝ) * B * t ^ (-(3 / 2 : ℝ))) t := by
      have ht0 : 0 < t := by linarith
      have hdH : HasDerivAt H (Real.log (R v) - deriv (logMoment v) t) t := by
        have h1 : HasDerivAt (fun x : ℝ => x * Real.log (R v)) (Real.log (R v)) t := by
          simpa using (hasDerivAt_id' t).mul_const (Real.log (R v))
        exact h1.fun_sub (hLM_diff t ht0).hasDerivAt
      have hdlog : HasDerivAt (fun x : ℝ => cM * Real.log x) (cM / t) t := by
        have h := (Real.hasDerivAt_log ht0.ne').const_mul cM
        rwa [← div_eq_mul_inv] at h
      have hdpow : HasDerivAt (fun x : ℝ => (4 / 3 : ℝ) * B * x ^ (-(1 / 2 : ℝ)))
          (-((2 / 3 : ℝ) * B * t ^ (-(3 / 2 : ℝ)))) t := by
        have h := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl ht0.ne')).const_mul ((4 / 3 : ℝ) * B)
        convert h using 1
        norm_num; ring
      have hcomb := (hdH.fun_sub hdlog).fun_sub hdpow
      convert hcomb using 1; ring
    have hF₂_mono : MonotoneOn F₂ (Set.Ici 2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 2)
        (fun t ht => (hF₂_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hF₂_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      have ht2 : 2 ≤ t := interior_subset ht
      rw [(hF₂_deriv t ht2).deriv]
      linarith [hH'_lower t ht2]
    refine ⟨Real.exp (-F₂ 2), Real.exp_pos _, fun s hs => ?_⟩
    have hs0 : 0 < s := by linarith
    have hF₂_le := hF₂_mono (le_refl 2) hs hs
    have htail_nn : 0 ≤ (4 / 3 : ℝ) * B * s ^ (-(1 / 2 : ℝ)) := by positivity
    have hH_ge : cM * Real.log s + F₂ 2 ≤ H s := by dsimp [F₂] at hF₂_le ⊢; linarith
    have hrat_eq : normalized v s / (R v) ^ s = Real.exp (-H s) := by
      have hpos_q : 0 < normalized v s := normalized_pos v hv hd hs0.le
      rw [← Real.exp_log (div_pos hpos_q (Real.rpow_pos_of_pos hR_pos s)),
        Real.log_div hpos_q.ne' (Real.rpow_pos_of_pos hR_pos s).ne', Real.log_rpow hR_pos]
      congr 1; dsimp [H, logMoment]; ring
    rw [hrat_eq, Real.rpow_def_of_pos hs0, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨C, hC_pos, hC⟩ := hdecay_explicit
  -- Consequence 4: Big-O notation
  have hbigO : (fun s : ℝ => normalized v s / (R v) ^ s) =O[atTop] (fun s : ℝ => s ^ (-cM)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, eventually_ge_atTop (2 : ℝ) |>.mono fun s hs => ?_⟩
    have hs0 : 0 < s := by linarith
    rw [Real.norm_of_nonneg (div_nonneg (normalized_nonneg v hs0.le) (Real.rpow_pos_of_pos hR_pos s).le),
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hs0 (-cM)).le]
    exact hC s hs
  -- Consequence 5: Zero atom at upper endpoint R v when ¬Diag M
  have hzero_atom : ¬Diag M → ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ν (Set.Iio 0) = 0 →
      (∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν ∧ (∫ x, x ^ k ∂ν) = normalized v k) →
      ν {R v} = 0 := by
    intro hnd ν _ hν_nn hν_mom
    have hcpos : 0 < cM := hcM_pos hnd
    have hν_ae_nn : ∀ᵐ x ∂ν, 0 ≤ x := by
      rw [ae_iff]
      have heq : {x : ℝ | ¬0 ≤ x} = Set.Iio 0 := by ext x; simp
      rw [heq]; exact hν_nn
    have hle_k (k : ℕ) (hk : 2 ≤ k) : ν.real {R v} ≤ C * (k : ℝ) ^ (-cM) := by
      have h1 : (R v) ^ k * ν.real {R v} ≤ normalized v k := by
        have h_int_pt : (∫ x in ({R v} : Set ℝ), x ^ k ∂ν) = (R v) ^ k * ν.real {R v} := by
          rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul, mul_comm]
          rfl
        rw [← h_int_pt, ← (hν_mom k).2, ← integral_indicator (measurableSet_singleton _)]
        refine integral_mono_ae ((hν_mom k).1.indicator (measurableSet_singleton _)) (hν_mom k).1 ?_
        filter_upwards [hν_ae_nn] with x hx
        by_cases hmem : x ∈ ({R v} : Set ℝ)
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]; exact pow_nonneg hx k
      have h2 := hC (k : ℝ) (by exact_mod_cast hk)
      rw [Real.rpow_natCast] at h2
      have h3 : ν.real {R v} ≤ normalized v k / (R v) ^ k :=
        (le_div_iff₀ (pow_pos hR_pos k)).mpr (by linarith)
      exact h3.trans h2
    have hlim : Tendsto (fun k : ℕ => C * (k : ℝ) ^ (-cM)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (k : ℝ) ^ (-cM)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hcpos).comp tendsto_natCast_atTop_atTop
      simpa using h1.const_mul C
    have hle0 : ν.real {R v} ≤ 0 := ge_of_tendsto hlim (eventually_ge_atTop 2 |>.mono hle_k)
    have hreal0 : ν.real {R v} = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top ν _)
  exact ⟨hcM_nn, hcM_pos, hliminf_ereal, hliminf_eps, ⟨C, hC_pos, hC⟩, hbigO, hzero_atom⟩

/-- Corollary 8.2 (lower endpoint): For `M > 0` nondiagonal, any representing probability measure `ν`
has no atom at its lower support endpoint `1 / R(M⁻¹)` either. -/
theorem sphere_minimum_no_atom [Nonempty I] [Nonempty E] [Nonempty F] {M : Matrix I I ℂ}
    (hM : M.PosDef) (hnd : ¬Diag M)
    (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (w : I → F → ℂ) (hw : ∀ i j, M⁻¹ i j = ∑ x, star (w i x) * w j x)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν_nn : ν (Set.Iio 0) = 0)
    (hν_mom : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν ∧ (∫ x, x ^ k ∂ν) = normalized v k) :
    ν {1 / R w} = 0 := by
  have hdMinv : PositiveDiag M⁻¹ := posDef_positiveDiag hM.inv
  have hnd_inv : ¬Diag M⁻¹ := fun h => hnd ((posDef_inv_diag_iff hM).mp h)
  have hrec := (reciprocal_representation_theorem hM v hv w hw).1 ν hν_nn hν_mom
  obtain ⟨ν_inv, ⟨hprob_inv, hnn_inv, hmom_inv, hform⟩, _⟩ := hrec.2.2.1
  have hRw_pos : 0 < R w := hrec.2.2.2.2.1
  have hzero_inv : ν_inv {R w} = 0 :=
    (sphere_maximum_decay_theorem w hw hdMinv).2.2.2.2.2.2 hnd_inv ν_inv hnn_inv hmom_inv
  have h1 := hform (({R w} : Set ℝ).indicator (1 : ℝ → ℝ)) 1
    ((measurable_const : Measurable (1 : ℝ → ℝ)).indicator (measurableSet_singleton _))
    (fun y => by
      by_cases hy : y ∈ ({R w} : Set ℝ)
      · simp [hy]
      · simp [hy])
  rw [integral_indicator_one (measurableSet_singleton _)] at h1
  have hreal_zero : ν_inv.real {R w} = 0 := by rw [Measure.real_def, hzero_inv]; simp
  rw [hreal_zero] at h1
  have hdet_pos : 0 < (M.det).re := (posDef_det_real_pos hM).1
  have hind_eq : (fun x : ℝ => ({R w} : Set ℝ).indicator (1 : ℝ → ℝ) x⁻¹ * x⁻¹) =
      ({1 / R w} : Set ℝ).indicator (fun _ => R w) := by
    funext x
    by_cases hx : x = 1 / R w
    · subst hx
      have hinv : (1 / R w)⁻¹ = R w := by rw [one_div, inv_inv]
      rw [hinv, Set.indicator_of_mem (Set.mem_singleton _), Set.indicator_of_mem (Set.mem_singleton _)]
      simp
    · have hne : x⁻¹ ≠ R w := by
        intro heq
        apply hx
        have h2 := congrArg Inv.inv heq
        rwa [inv_inv, ← one_div] at h2
      rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne),
        Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hx), zero_mul]
  rw [hind_eq, integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul] at h1
  have hprod0 : (M.det).re * (ν.real {1 / R w} * R w) = 0 := h1.symm
  have hreal_v : ν.real {1 / R w} = 0 := by
    have h := mul_eq_zero.mp hprod0
    rcases h with h0 | h0
    · exact (hdet_pos.ne' h0).elim
    · exact (mul_eq_zero.mp h0).resolve_right hRw_pos.ne'
  exact (ENNReal.toReal_eq_zero_iff _).mp hreal_v |>.resolve_right (measure_ne_top ν _)

end SphereMaximumDecay

end PateAllOrders.Fock

end
