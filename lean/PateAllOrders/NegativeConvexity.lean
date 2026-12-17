module

public import PateAllOrders.NegativeDomain
public import PateAllOrders.GammaAsymptotics

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open MeasureTheory Complex Real Finset Matrix Filter Topology
open scoped ComplexOrder Classical

/-! ### Section 8.2: Conditional Centering (Proposition 8.1) -/

section BetaLogistic

/-- The 1D logistic-beta integral `∫_ℝ exp(p x) / (1 + exp x) dx = Γ(p) Γ(1 - p)`. -/
def betaInt (p : ℝ) : ℝ :=
  ∫ x : ℝ, Real.exp (p * x) / (1 + Real.exp x)

/-- `log B(p) = log (Γ(p) Γ(1 - p))`. -/
def logBeta (p : ℝ) : ℝ :=
  Real.log (Real.Gamma p * Real.Gamma (1 - p))

lemma betaKernel_pos (p x : ℝ) : 0 < Real.exp (p * x) / (1 + Real.exp x) :=
  div_pos (Real.exp_pos _) (by positivity)

lemma betaKernel_le_exp_neg_abs {p c : ℝ} (hc1 : c ≤ p) (hc2 : c ≤ 1 - p) (x : ℝ) :
    Real.exp (p * x) / (1 + Real.exp x) ≤ Real.exp (-c * |x|) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    have hden : Real.exp x ≤ 1 + Real.exp x := by linarith
    calc Real.exp (p * x) / (1 + Real.exp x)
        ≤ Real.exp (p * x) / Real.exp x :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hden
      _ = Real.exp ((p - 1) * x) := by rw [← Real.exp_sub]; ring_nf
      _ ≤ Real.exp (-c * x) := by
          apply Real.exp_le_exp.mpr
          nlinarith
  · push Not at hx
    rw [abs_of_neg hx]
    have hden : (1 : ℝ) ≤ 1 + Real.exp x := by linarith [Real.exp_pos x]
    calc Real.exp (p * x) / (1 + Real.exp x)
        ≤ Real.exp (p * x) / 1 :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le zero_lt_one hden
      _ = Real.exp (p * x) := div_one _
      _ ≤ Real.exp (-c * -x) := by
          apply Real.exp_le_exp.mpr
          nlinarith

lemma abs_pow_mul_exp_neg_bound {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, |x| ^ k * Real.exp (-c * |x|) ≤ K * Real.exp (-(c / 2) * |x|) := by
  obtain ⟨K, hKpos, hK⟩ := pow_sum_abs_mul_exp_bound (I := Unit) hc k
  refine ⟨K, hKpos, fun x => ?_⟩
  have h := hK (fun _ : Unit => x)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, nsmul_eq_mul,
    Nat.cast_one, one_mul, Finset.prod_const, pow_one] using h

lemma betaKernel_poly_integrable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    Integrable (fun x : ℝ => |x| ^ k * (Real.exp (p * x) / (1 + Real.exp x))) := by
  let c : ℝ := min p (1 - p)
  have hc : 0 < c := lt_min hp0 (by linarith)
  obtain ⟨K, _, hK⟩ := abs_pow_mul_exp_neg_bound hc k
  refine ((integrable_exp_neg_abs (half_pos hc)).const_mul K).mono' ?_
    (Eventually.of_forall fun x => ?_)
  · exact (Continuous.mul (by fun_prop)
      (Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (betaKernel_pos p x).le)]
    calc |x| ^ k * (Real.exp (p * x) / (1 + Real.exp x))
        ≤ |x| ^ k * Real.exp (-c * |x|) :=
          mul_le_mul_of_nonneg_left (betaKernel_le_exp_neg_abs (min_le_left _ _) (min_le_right _ _) x)
            (pow_nonneg (abs_nonneg _) _)
      _ ≤ K * Real.exp (-(c / 2) * |x|) := hK x

lemma betaInt_eq_gamma {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    betaInt p = Real.Gamma p * Real.Gamma (1 - p) := by
  let M : Matrix Unit Unit ℂ := fun _ _ => 1
  let v : Unit → Unit → ℂ := fun _ _ => 1
  have hv : ∀ i j : Unit, M i j = ∑ x : Unit, star (v i x) * v j x := by
    intro i j; simp [M, v]
  have hd : PositiveDiag M := by
    intro i; simp [M]
  have hdom : rankDomain v (fun _ : Unit => p) := by
    refine ⟨fun _ => hp0, fun S hS => ?_⟩
    have hSu : S = {()} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun u _ => Subsingleton.elim u ()⟩
      obtain ⟨a, ha⟩ := hS
      rwa [Subsingleton.elim a ()] at ha
    subst hSu
    have hvne : v () ≠ 0 := by
      intro h0
      have := congrFun h0 ()
      simp [v] at this
    rw [spanRank_singleton_of_ne_zero v hvne]
    simpa using hp1
  have hmel := (mellin_determinant_eq v hv hd hdom).2
  have hL : mixedMass v (fun _ : Unit => -p) = Real.Gamma (1 - p) := by
    unfold mixedMass productWeight
    have hrad := radius_rpow_moment (E := Unit) (s := -p) (by simp; linarith)
    rw [Fintype.card_unit, Nat.cast_one, Real.Gamma_one, div_one] at hrad
    have hfun : (fun z : Unit → ℂ => gauss z * ∏ i : Unit, (‖herm (v i) z‖ ^ 2) ^ (-p)) =
        (fun z : Unit → ℂ => gauss z * (radiusSq z) ^ (-p)) := by
      funext z
      congr 1
      have h1 : herm (v ()) z = z () := by simp [herm, v, dotProduct]
      have h2 : radiusSq z = ‖z ()‖ ^ 2 := by simp [radiusSq]
      simp [h1, h2]
    rw [hfun, hrad]
    ring_nf
  have hR : detZ v (fun _ : Unit => p) = betaInt p := by
    unfold detZ betaInt
    have hH (y : Unit → ℝ) : Hdet v y = 1 + Real.exp (y ()) := by
      unfold Hdet Hmat
      rw [Matrix.det_unique]
      simp [v, Matrix.vecMulVec_apply, Complex.exp_ofReal_re]
    have hfun : (fun y : Unit → ℝ => Real.exp (∑ i : Unit, p * y i) / Hdet v y) =
        fun y : Unit → ℝ => (fun x : ℝ => Real.exp (p * x) / (1 + Real.exp x))
          ((MeasurableEquiv.funUnique Unit ℝ) y) := by
      funext y
      simp only [hH, Fintype.sum_unique, MeasurableEquiv.funUnique_apply]
    rw [hfun]
    exact (volume_preserving_funUnique Unit ℝ).integral_comp'
      (g := fun x : ℝ => Real.exp (p * x) / (1 + Real.exp x))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_unit, pow_one, hL, hR] at hmel
  exact hmel.symm

lemma betaInt_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < betaInt p := by
  rw [betaInt_eq_gamma hp0 hp1]
  exact mul_pos (Real.Gamma_pos_of_pos hp0) (Real.Gamma_pos_of_pos (by linarith))

lemma logBeta_eq_log_betaInt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    logBeta p = Real.log (betaInt p) := by
  rw [logBeta, betaInt_eq_gamma hp0 hp1]

lemma hasDerivAt_betaInt_pow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    HasDerivAt (fun q : ℝ => ∫ x : ℝ, x ^ k * (Real.exp (q * x) / (1 + Real.exp x)))
      (∫ x : ℝ, x ^ (k + 1) * (Real.exp (p * x) / (1 + Real.exp x))) p := by
  let c : ℝ := min p (1 - p) / 2
  have hc : 0 < c := by dsimp [c]; linarith [lt_min hp0 (show 0 < 1 - p by linarith)]
  have hc_le_p : c ≤ p - c := by dsimp [c]; linarith [min_le_left p (1 - p)]
  have hc_le_1p : c ≤ 1 - (p + c) := by dsimp [c]; linarith [min_le_right p (1 - p)]
  obtain ⟨K, _, hK⟩ := abs_pow_mul_exp_neg_bound hc (k + 1)
  let bound : ℝ → ℝ := fun x => K * Real.exp (-(c / 2) * |x|)
  have hbound_int : Integrable bound := (integrable_exp_neg_abs (half_pos hc)).const_mul K
  have hball : Metric.ball p c ∈ 𝓝 p := Metric.ball_mem_nhds p hc
  have hF_meas : ∀ᶠ q in 𝓝 p, AEStronglyMeasurable
      (fun x : ℝ => x ^ k * (Real.exp (q * x) / (1 + Real.exp x))) volume :=
    Eventually.of_forall fun q =>
      (Continuous.mul (by fun_prop)
        (Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity))).aestronglyMeasurable
  have hF_int : Integrable (fun x : ℝ => x ^ k * (Real.exp (p * x) / (1 + Real.exp x))) := by
    refine (betaKernel_poly_integrable hp0 hp1 k).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (Continuous.mul (by fun_prop)
        (Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (betaKernel_pos p x)]
  have hF'_meas : AEStronglyMeasurable
      (fun x : ℝ => x ^ (k + 1) * (Real.exp (p * x) / (1 + Real.exp x))) volume :=
    (Continuous.mul (by fun_prop)
      (Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity))).aestronglyMeasurable
  have hderiv : ∀ x : ℝ, ∀ q ∈ Metric.ball p c,
      HasDerivAt (fun r : ℝ => x ^ k * (Real.exp (r * x) / (1 + Real.exp x)))
        (x ^ (k + 1) * (Real.exp (q * x) / (1 + Real.exp x))) q := by
    intro x q _
    have h1 : HasDerivAt (fun r : ℝ => Real.exp (r * x)) (Real.exp (q * x) * x) q := by
      have hlin : HasDerivAt (fun r : ℝ => r * x) x q := by
        simpa using (hasDerivAt_id q).mul_const x
      exact (Real.hasDerivAt_exp (q * x)).comp q hlin
    have h2 : HasDerivAt (fun r : ℝ => Real.exp (r * x) / (1 + Real.exp x))
        (Real.exp (q * x) * x / (1 + Real.exp x)) q := h1.div_const (1 + Real.exp x)
    have h3 := h2.const_mul (x ^ k)
    convert h3 using 1
    ring
  have hdom : ∀ x : ℝ, ∀ q ∈ Metric.ball p c,
      ‖x ^ (k + 1) * (Real.exp (q * x) / (1 + Real.exp x))‖ ≤ bound x := by
    intro x q hq
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hq
    have hqc1 : c ≤ q := by linarith
    have hqc2 : c ≤ 1 - q := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (betaKernel_pos q x)]
    calc |x| ^ (k + 1) * (Real.exp (q * x) / (1 + Real.exp x))
        ≤ |x| ^ (k + 1) * Real.exp (-c * |x|) :=
          mul_le_mul_of_nonneg_left (betaKernel_le_exp_neg_abs hqc1 hqc2 x)
            (pow_nonneg (abs_nonneg _) _)
      _ ≤ K * Real.exp (-(c / 2) * |x|) := hK x
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int hF'_meas
    (Eventually.of_forall hdom) hbound_int (Eventually.of_forall hderiv)).2

lemma hasDerivAt_logBeta {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt logBeta ((∫ x : ℝ, x * (Real.exp (p * x) / (1 + Real.exp x))) / betaInt p) p := by
  have heq : logBeta =ᶠ[𝓝 p] fun q => Real.log (betaInt q) := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with q hq
    exact logBeta_eq_log_betaInt hq.1 hq.2
  have h0 : HasDerivAt betaInt (∫ x : ℝ, x * (Real.exp (p * x) / (1 + Real.exp x))) p := by
    have h := hasDerivAt_betaInt_pow hp0 hp1 0
    simp only [pow_zero, one_mul, zero_add, pow_one] at h
    exact h
  exact (h0.log (betaInt_pos hp0 hp1).ne').congr_of_eventuallyEq heq

lemma deriv_logBeta_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    deriv logBeta p = (∫ x : ℝ, x * (Real.exp (p * x) / (1 + Real.exp x))) / betaInt p :=
  (hasDerivAt_logBeta hp0 hp1).deriv

lemma hasDerivAt_deriv_logBeta {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (deriv logBeta)
      ((∫ x : ℝ, (x - deriv logBeta p) ^ 2 * (Real.exp (p * x) / (1 + Real.exp x))) /
        betaInt p) p := by
  have heq : deriv logBeta =ᶠ[𝓝 p]
      fun q => (∫ x : ℝ, x * (Real.exp (q * x) / (1 + Real.exp x))) / betaInt q := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with q hq
    exact deriv_logBeta_eq hq.1 hq.2
  have h0 : HasDerivAt betaInt (∫ x : ℝ, x * (Real.exp (p * x) / (1 + Real.exp x))) p := by
    have h := hasDerivAt_betaInt_pow hp0 hp1 0
    simp only [pow_zero, one_mul, zero_add, pow_one] at h
    exact h
  have h1 := hasDerivAt_betaInt_pow hp0 hp1 1
  simp only [pow_one, Nat.reduceAdd] at h1
  have hdiv := h1.fun_div h0 (betaInt_pos hp0 hp1).ne'
  have hZne : betaInt p ≠ 0 := (betaInt_pos hp0 hp1).ne'
  set μ := deriv logBeta p
  have hμ : μ = (∫ x : ℝ, x * (Real.exp (p * x) / (1 + Real.exp x))) / betaInt p :=
    deriv_logBeta_eq hp0 hp1
  have hint0 : Integrable (fun x : ℝ => Real.exp (p * x) / (1 + Real.exp x)) := by
    simpa using betaKernel_poly_integrable hp0 hp1 0
  have hint1 : Integrable (fun x : ℝ => x * (Real.exp (p * x) / (1 + Real.exp x))) := by
    refine (betaKernel_poly_integrable hp0 hp1 1).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (Continuous.mul (by fun_prop)
        (Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, pow_one, abs_of_pos (betaKernel_pos p x)]
  have hint2 : Integrable (fun x : ℝ => x ^ 2 * (Real.exp (p * x) / (1 + Real.exp x))) := by
    simpa [sq_abs] using betaKernel_poly_integrable hp0 hp1 2
  have hint21 : Integrable (fun x : ℝ =>
      x ^ 2 * (Real.exp (p * x) / (1 + Real.exp x)) -
        2 * μ * (x * (Real.exp (p * x) / (1 + Real.exp x)))) :=
    hint2.sub (hint1.const_mul (2 * μ))
  have hexp : (∫ x : ℝ, (x - μ) ^ 2 * (Real.exp (p * x) / (1 + Real.exp x))) =
      (∫ x : ℝ, x ^ 2 * (Real.exp (p * x) / (1 + Real.exp x))) -
      2 * μ * (∫ x : ℝ, x * (Real.exp (p * x) / (1 + Real.exp x))) +
      μ ^ 2 * betaInt p := by
    have hfun : (fun x : ℝ => (x - μ) ^ 2 * (Real.exp (p * x) / (1 + Real.exp x))) =
        fun x : ℝ => (x ^ 2 * (Real.exp (p * x) / (1 + Real.exp x)) -
          2 * μ * (x * (Real.exp (p * x) / (1 + Real.exp x)))) +
          μ ^ 2 * (Real.exp (p * x) / (1 + Real.exp x)) := by
      funext x; ring
    rw [hfun, integral_add hint21 (hint0.const_mul (μ ^ 2)),
      integral_sub hint2 (hint1.const_mul (2 * μ)), integral_const_mul, integral_const_mul]
    rfl
  have hval : ((∫ x : ℝ, x ^ 2 * (Real.exp (p * x) / (1 + Real.exp x))) * betaInt p -
      (∫ x : ℝ, x * (Real.exp (p * x) / (1 + Real.exp x))) *
        (∫ x : ℝ, x * (Real.exp (p * x) / (1 + Real.exp x)))) / (betaInt p) ^ 2 =
      (∫ x : ℝ, (x - μ) ^ 2 * (Real.exp (p * x) / (1 + Real.exp x))) / betaInt p := by
    rw [hexp, hμ]
    set I1 := ∫ x : ℝ, x * (Real.exp (p * x) / (1 + Real.exp x))
    set I2 := ∫ x : ℝ, x ^ 2 * (Real.exp (p * x) / (1 + Real.exp x))
    set Z := betaInt p
    field_simp [hZne]
    ring
  rw [hval] at hdiv
  exact hdiv.congr_of_eventuallyEq heq

lemma iteratedDeriv_two_logBeta_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    iteratedDeriv 2 logBeta p =
      (∫ x : ℝ, (x - deriv logBeta p) ^ 2 * (Real.exp (p * x) / (1 + Real.exp x))) /
        betaInt p := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_logBeta hp0 hp1).deriv

end BetaLogistic

section DetZDerivatives

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]

/-- The normalized negative log-moment `L(p) = log Z(p) - ∑_i log B(p_i)`. -/
def calL (v : I → E → ℂ) (p : I → ℝ) : ℝ :=
  Real.log (detZ v p) - ∑ i, logBeta (p i)

/-- The unnormalized density `w_p(y) = exp(p · y) / H(y)` on `ℝ^I`. -/
def detWeight (v : I → E → ℂ) (p : I → ℝ) (y : I → ℝ) : ℝ :=
  Real.exp (∑ i, p i * y i) / Hdet v y

omit [DecidableEq I] in
lemma detWeight_pos (v : I → E → ℂ) (p : I → ℝ) (y : I → ℝ) : 0 < detWeight v p y :=
  div_pos (Real.exp_pos _) (Hdet_pos v y)

omit [DecidableEq I] in
lemma detWeight_continuous (v : I → E → ℂ) (p : I → ℝ) : Continuous (detWeight v p) :=
  Continuous.div (by fun_prop) (Hdet_continuous v) (fun y => (Hdet_pos v y).ne')

omit [DecidableEq I] in
lemma continuous_linForm (h : I → ℝ) : Continuous (fun y : I → ℝ => ∑ i, h i * y i) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

lemma detWeight_poly_integrable [Nonempty I] (v : I → E → ℂ) {p : I → ℝ}
    (hp : rankDomain v p) (k : ℕ) {f : (I → ℝ) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (C : ℝ) (hC : ∀ y, |f y| ≤ C * (1 + ∑ i, |y i|) ^ k) :
    Integrable (fun y : I → ℝ => f y * detWeight v p y) := by
  have h1 : ∀ y : I → ℝ, (1 + ∑ i, |y i|) ^ k ≤ 2 ^ k * (1 + (∑ i, |y i|) ^ k) := by
    intro y
    have hs : 0 ≤ ∑ i, |y i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    by_cases hle : ∑ i, |y i| ≤ 1
    · calc (1 + ∑ i, |y i|) ^ k ≤ (1 + 1 : ℝ) ^ k :=
            pow_le_pow_left₀ (by linarith) (by linarith) k
        _ = 2 ^ k * 1 := by ring
        _ ≤ 2 ^ k * (1 + (∑ i, |y i|) ^ k) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith [pow_nonneg hs k]
    · push Not at hle
      calc (1 + ∑ i, |y i|) ^ k ≤ (∑ i, |y i| + ∑ i, |y i|) ^ k :=
            pow_le_pow_left₀ (by linarith) (by linarith) k
        _ = 2 ^ k * (∑ i, |y i|) ^ k := by rw [← two_mul, mul_pow]
        _ ≤ 2 ^ k * (1 + (∑ i, |y i|) ^ k) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
  have hdom : Integrable (fun y : I → ℝ =>
      (|C| * 2 ^ k) * (detWeight v p y + (∑ i, |y i|) ^ k * detWeight v p y)) :=
    ((detZ_integrable_of_rankDomain v hp).add
      (detZ_poly_integrable_of_rankDomain v hp k)).const_mul (|C| * 2 ^ k)
  refine hdom.mono' (hf_meas.mul (detWeight_continuous v p).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (detWeight_pos v p y)]
  have hpos : 0 ≤ (1 + ∑ i, |y i|) ^ k :=
    pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)) k
  calc |f y| * detWeight v p y
      ≤ (C * (1 + ∑ i, |y i|) ^ k) * detWeight v p y :=
        mul_le_mul_of_nonneg_right (hC y) (detWeight_pos v p y).le
    _ ≤ (|C| * (1 + ∑ i, |y i|) ^ k) * detWeight v p y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hpos)
          (detWeight_pos v p y).le
    _ ≤ (|C| * (2 ^ k * (1 + (∑ i, |y i|) ^ k))) * detWeight v p y :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (h1 y) (abs_nonneg C)) (detWeight_pos v p y).le
    _ = (|C| * 2 ^ k) * (detWeight v p y + (∑ i, |y i|) ^ k * detWeight v p y) := by ring

omit [Fintype E] [DecidableEq I] [DecidableEq E] in
lemma rankDomain_line_margin [Nonempty I] {v : I → E → ℂ} {p : I → ℝ}
    (hp : rankDomain v p) (h : I → ℝ) :
    ∃ ε > 0, ∃ δ > 0, ∀ t : ℝ, |t| < ε →
      (∀ i, δ ≤ p i + t * h i) ∧
      ∀ S : Finset I, S.Nonempty → ∑ i ∈ S, (p i + t * h i) + δ ≤ (spanRank v S : ℝ) := by
  obtain ⟨δ₀, hδ₀, hlo, hhi⟩ := rankDomain_exists_margin hp
  let Mh : ℝ := ∑ i, |h i| + 1
  have hMh : 0 < Mh := by positivity
  refine ⟨δ₀ / (2 * Mh), by positivity, δ₀ / 2, half_pos hδ₀, fun t ht => ?_⟩
  have htsum : |t| * ∑ i, |h i| ≤ δ₀ / 2 := by
    have h1 : |t| * Mh < δ₀ / 2 := by
      have := (lt_div_iff₀ (show (0 : ℝ) < 2 * Mh by positivity)).mp ht
      linarith
    have h2 : |t| * ∑ i, |h i| ≤ |t| * Mh :=
      mul_le_mul_of_nonneg_left (by dsimp [Mh]; linarith) (abs_nonneg t)
    linarith
  constructor
  · intro i
    have hi : |t * h i| ≤ δ₀ / 2 := by
      rw [abs_mul]
      calc |t| * |h i| ≤ |t| * ∑ j, |h j| :=
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun j _ => abs_nonneg (h j)) (Finset.mem_univ i)) (abs_nonneg t)
        _ ≤ δ₀ / 2 := htsum
    have := neg_abs_le (t * h i)
    linarith [hlo i]
  · intro S hS
    have hSbound : ∑ i ∈ S, t * h i ≤ δ₀ / 2 := by
      calc ∑ i ∈ S, t * h i ≤ ∑ i ∈ S, |t * h i| := Finset.sum_le_sum fun i _ => le_abs_self _
        _ = |t| * ∑ i ∈ S, |h i| := by simp_rw [abs_mul, ← Finset.mul_sum]
        _ ≤ |t| * ∑ i, |h i| :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun i => abs_nonneg (h i)) (abs_nonneg t)
        _ ≤ δ₀ / 2 := htsum
    rw [Finset.sum_add_distrib]
    linarith [hhi S hS]

omit [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] in
lemma rankDomain_of_margin [Nonempty I] {v : I → E → ℂ} {q : I → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hlo : ∀ i, δ ≤ q i)
    (hhi : ∀ S : Finset I, S.Nonempty → ∑ i ∈ S, q i + δ ≤ (spanRank v S : ℝ)) :
    rankDomain v q :=
  ⟨fun i => lt_of_lt_of_le hδ (hlo i), fun S hS => by linarith [hhi S hS]⟩

lemma hasDerivAt_detZ_line_pow [Nonempty I] (v : I → E → ℂ) {p : I → ℝ}
    (hp : rankDomain v p) (h : I → ℝ) (k : ℕ) :
    HasDerivAt
      (fun t : ℝ => ∫ y : I → ℝ, (∑ i, h i * y i) ^ k * detWeight v (fun i => p i + t * h i) y)
      (∫ y : I → ℝ, (∑ i, h i * y i) ^ (k + 1) * detWeight v p y) 0 := by
  obtain ⟨ε, hε, δ, hδ, hmarg⟩ := rankDomain_line_margin hp h
  obtain ⟨C, _, hC⟩ := Hdet_exponential_decay v
  have hc : 0 < δ / (Fintype.card I : ℝ) := div_pos hδ (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨K, _, hK⟩ := pow_sum_abs_mul_exp_bound (I := I) hc (k + 1)
  let Mh : ℝ := ∑ i, |h i| + 1
  have hMh : 0 < Mh := by positivity
  let bound : (I → ℝ) → ℝ := fun y =>
    (Mh ^ (k + 1) * C * K) * ∏ i, Real.exp (-((δ / (Fintype.card I : ℝ)) / 2) * |y i|)
  have hbound_int : Integrable bound :=
    (integrable_prod_exp_neg_abs (half_pos hc)).const_mul (Mh ^ (k + 1) * C * K)
  have hball : Metric.ball (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hε
  have hlin_bound (y : I → ℝ) : |∑ i, h i * y i| ≤ Mh * ∑ i, |y i| := by
    calc |∑ i, h i * y i| ≤ ∑ i, |h i * y i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |h i| * |y i| := by simp_rw [abs_mul]
      _ ≤ ∑ i, Mh * |y i| := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right
            (le_trans (Finset.single_le_sum (fun j _ => abs_nonneg (h j)) (Finset.mem_univ i))
              (by dsimp [Mh]; linarith)) (abs_nonneg _)
      _ = Mh * ∑ i, |y i| := (Finset.mul_sum _ _ _).symm
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable
      (fun y : I → ℝ => (∑ i, h i * y i) ^ k * detWeight v (fun i => p i + t * h i) y) volume :=
    Eventually.of_forall fun t =>
      (((continuous_linForm h).pow k).mul (detWeight_continuous v _)).aestronglyMeasurable
  have hF_int : Integrable (fun y : I → ℝ =>
      (∑ i, h i * y i) ^ k * detWeight v (fun i => p i + 0 * h i) y) := by
    have h0 : (fun i => p i + (0 : ℝ) * h i) = p := by funext i; simp
    rw [h0]
    refine detWeight_poly_integrable v hp k ((continuous_linForm h).pow k).aestronglyMeasurable
      (Mh ^ k) fun y => ?_
    rw [abs_pow]
    calc |∑ i, h i * y i| ^ k ≤ (Mh * ∑ i, |y i|) ^ k :=
          pow_le_pow_left₀ (abs_nonneg _) (hlin_bound y) k
      _ = Mh ^ k * (∑ i, |y i|) ^ k := mul_pow _ _ _
      _ ≤ Mh ^ k * (1 + ∑ i, |y i|) ^ k :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith) k)
            (by positivity)
  have hF'_meas : AEStronglyMeasurable
      (fun y : I → ℝ => (∑ i, h i * y i) ^ (k + 1) * detWeight v p y) volume :=
    (((continuous_linForm h).pow (k + 1)).mul (detWeight_continuous v p)).aestronglyMeasurable
  have hderiv : ∀ y : I → ℝ, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      HasDerivAt
        (fun s : ℝ => (∑ i, h i * y i) ^ k * detWeight v (fun i => p i + s * h i) y)
        ((∑ i, h i * y i) ^ (k + 1) * detWeight v (fun i => p i + t * h i) y) t := by
    intro y t _
    have hsum : HasDerivAt (fun s : ℝ => ∑ i, (p i + s * h i) * y i) (∑ i, h i * y i) t := by
      have : (fun s : ℝ => ∑ i, (p i + s * h i) * y i) =
          fun s : ℝ => (∑ i, p i * y i) + s * (∑ i, h i * y i) := by
        funext s; simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [this]
      simpa using ((hasDerivAt_id t).mul_const (∑ i, h i * y i)).const_add (∑ i, p i * y i)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (∑ i, (p i + s * h i) * y i))
        (Real.exp (∑ i, (p i + t * h i) * y i) * (∑ i, h i * y i)) t :=
      (Real.hasDerivAt_exp _).comp t hsum
    have hdiv : HasDerivAt (fun s : ℝ => detWeight v (fun i => p i + s * h i) y)
        (Real.exp (∑ i, (p i + t * h i) * y i) * (∑ i, h i * y i) / Hdet v y) t :=
      hexp.div_const (Hdet v y)
    have hmul := hdiv.const_mul ((∑ i, h i * y i) ^ k)
    convert hmul using 1
    unfold detWeight; ring
  have hdom : ∀ y : I → ℝ, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      ‖(∑ i, h i * y i) ^ (k + 1) * detWeight v (fun i => p i + t * h i) y‖ ≤ bound y := by
    intro y t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    obtain ⟨hlo, hhi⟩ := hmarg t ht
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (detWeight_pos v _ y)]
    calc |∑ i, h i * y i| ^ (k + 1) * detWeight v (fun i => p i + t * h i) y
        ≤ (Mh * ∑ i, |y i|) ^ (k + 1) *
            (C * ∏ i, Real.exp (-(δ / (Fintype.card I : ℝ)) * |y i|)) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hlin_bound y) (k + 1))
            (hC _ δ hδ hlo hhi y) (detWeight_pos v _ y).le (by positivity)
      _ = (Mh ^ (k + 1) * C) *
            ((∑ i, |y i|) ^ (k + 1) * ∏ i, Real.exp (-(δ / (Fintype.card I : ℝ)) * |y i|)) := by
          rw [mul_pow]; ring
      _ ≤ (Mh ^ (k + 1) * C) *
            (K * ∏ i, Real.exp (-((δ / (Fintype.card I : ℝ)) / 2) * |y i|)) :=
          mul_le_mul_of_nonneg_left (hK y) (by positivity)
      _ = bound y := by dsimp [bound]; ring
  have h0eq : (fun i => p i + (0 : ℝ) * h i) = p := by funext i; simp
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int
    (by simpa [h0eq] using hF'_meas)
    (Eventually.of_forall hdom) hbound_int (Eventually.of_forall hderiv)).2
  simpa [h0eq] using hres

lemma hasDerivAt_detZ_line_at [Nonempty I] (v : I → E → ℂ) {p : I → ℝ}
    (h : I → ℝ) (k : ℕ) {t₀ : ℝ}
    (ht₀ : rankDomain v (fun i => p i + t₀ * h i)) :
    HasDerivAt
      (fun t : ℝ => ∫ y : I → ℝ, (∑ i, h i * y i) ^ k * detWeight v (fun i => p i + t * h i) y)
      (∫ y : I → ℝ, (∑ i, h i * y i) ^ (k + 1) * detWeight v (fun i => p i + t₀ * h i) y) t₀ := by
  have hshift := hasDerivAt_detZ_line_pow v ht₀ h k
  have hsub : t₀ - t₀ = 0 := sub_self t₀
  rw [← hsub] at hshift
  have hsub_d : HasDerivAt (fun t : ℝ => t - t₀) 1 t₀ := by
    simpa using (hasDerivAt_id t₀).sub_const t₀
  have hcomp := HasDerivAt.comp (h := fun t : ℝ => t - t₀) t₀ hshift hsub_d
  dsimp only [Function.comp_def] at hcomp
  rw [mul_one] at hcomp
  have hfun : (fun t : ℝ => ∫ y : I → ℝ, (∑ i, h i * y i) ^ k *
        detWeight v (fun i => (p i + t₀ * h i) + (t - t₀) * h i) y) =
      fun t : ℝ => ∫ y : I → ℝ, (∑ i, h i * y i) ^ k *
        detWeight v (fun i => p i + t * h i) y := by
    funext t; congr 1; funext y; congr 1
    unfold detWeight; congr 2; congr 1; funext i; ring
  rwa [hfun] at hcomp

lemma hasDerivAt_calL_line_near [Nonempty I] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {p : I → ℝ} (hp : rankDomain v p) (h : I → ℝ) :
    let μ := (∫ y : I → ℝ, (∑ i, h i * y i) * detWeight v p y) / detZ v p
    (∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun s : ℝ => calL v (fun i => p i + s * h i)) t) ∧
    HasDerivAt (deriv (fun s : ℝ => calL v (fun i => p i + s * h i)))
      ((∫ y : I → ℝ, (∑ i, h i * y i - μ) ^ 2 * detWeight v p y) / detZ v p -
       ∑ i, (h i) ^ 2 * iteratedDeriv 2 logBeta (p i)) 0 := by
  intro μ
  obtain ⟨ε, hε, δ, hδ, hmarg⟩ := rankDomain_line_margin hp h
  have hdom_near : ∀ᶠ t in 𝓝 (0 : ℝ), rankDomain v (fun i => p i + t * h i) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    obtain ⟨hlo, hhi⟩ := hmarg t ht
    exact rankDomain_of_margin hδ hlo hhi
  have hlt1_near : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < p i + t * h i ∧ p i + t * h i < 1 := by
    filter_upwards [hdom_near] with t ht
    intro i
    exact ⟨ht.1 i, rankDomain_lt_one v hv hd ht i⟩
  have hlogZ_deriv_near : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s : ℝ => Real.log (detZ v (fun i => p i + s * h i)))
        ((∫ y : I → ℝ, (∑ i, h i * y i) * detWeight v (fun i => p i + t * h i) y) /
          detZ v (fun i => p i + t * h i)) t := by
    filter_upwards [hdom_near] with t ht
    have h0 := hasDerivAt_detZ_line_at v h 0 ht
    simp only [pow_zero, one_mul, zero_add, pow_one] at h0
    exact h0.log (detZ_pos_of_rankDomain v ht).ne'
  have hlogZ_d2 : HasDerivAt
      (deriv (fun s : ℝ => Real.log (detZ v (fun i => p i + s * h i))))
      ((∫ y : I → ℝ, (∑ i, h i * y i - μ) ^ 2 * detWeight v p y) / detZ v p) 0 := by
    have heq : deriv (fun s : ℝ => Real.log (detZ v (fun i => p i + s * h i))) =ᶠ[𝓝 (0 : ℝ)]
        fun t => (∫ y : I → ℝ, (∑ i, h i * y i) * detWeight v (fun i => p i + t * h i) y) /
          detZ v (fun i => p i + t * h i) :=
      hlogZ_deriv_near.mono fun t ht => ht.deriv
    have h0 : HasDerivAt (fun t : ℝ => detZ v (fun i => p i + t * h i))
        (∫ y : I → ℝ, (∑ i, h i * y i) * detWeight v p y) 0 := by
      have h' := hasDerivAt_detZ_line_pow v hp h 0
      simp only [pow_zero, one_mul, zero_add, pow_one] at h'
      exact h'
    have h1 := hasDerivAt_detZ_line_pow v hp h 1
    simp only [pow_one, Nat.reduceAdd] at h1
    have h0eq : (fun i => p i + (0 : ℝ) * h i) = p := by funext i; simp
    have hZ0 : detZ v (fun i => p i + (0 : ℝ) * h i) ≠ 0 := by
      rw [h0eq]; exact (detZ_pos_of_rankDomain v hp).ne'
    have hdiv := h1.fun_div h0 hZ0
    simp only [h0eq] at hdiv
    have hZne : detZ v p ≠ 0 := (detZ_pos_of_rankDomain v hp).ne'
    have hint0 : Integrable (detWeight v p) := detZ_integrable_of_rankDomain v hp
    have hint1 : Integrable (fun y : I → ℝ => (∑ i, h i * y i) * detWeight v p y) := by
      let Mh : ℝ := ∑ i, |h i| + 1
      refine detWeight_poly_integrable v hp 1 (continuous_linForm h).aestronglyMeasurable Mh fun y => ?_
      rw [pow_one]
      calc |∑ i, h i * y i| ≤ ∑ i, |h i| * |y i| := by
            simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun i => h i * y i) univ
        _ ≤ ∑ i, Mh * |y i| := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right
              (le_trans (Finset.single_le_sum (fun j _ => abs_nonneg (h j)) (Finset.mem_univ i))
                (by dsimp [Mh]; linarith)) (abs_nonneg _)
        _ = Mh * ∑ i, |y i| := (Finset.mul_sum _ _ _).symm
        _ ≤ Mh * (1 + ∑ i, |y i|) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hint2 : Integrable (fun y : I → ℝ => (∑ i, h i * y i) ^ 2 * detWeight v p y) := by
      let Mh : ℝ := ∑ i, |h i| + 1
      refine detWeight_poly_integrable v hp 2 ((continuous_linForm h).pow 2).aestronglyMeasurable
        (Mh ^ 2) fun y => ?_
      rw [abs_pow]
      have hl : |∑ i, h i * y i| ≤ Mh * (1 + ∑ i, |y i|) := by
        calc |∑ i, h i * y i| ≤ ∑ i, |h i| * |y i| := by
              simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun i => h i * y i) univ
          _ ≤ ∑ i, Mh * |y i| := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right
                (le_trans (Finset.single_le_sum (fun j _ => abs_nonneg (h j)) (Finset.mem_univ i))
                  (by dsimp [Mh]; linarith)) (abs_nonneg _)
          _ = Mh * ∑ i, |y i| := (Finset.mul_sum _ _ _).symm
          _ ≤ Mh * (1 + ∑ i, |y i|) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc |∑ i, h i * y i| ^ 2 ≤ (Mh * (1 + ∑ i, |y i|)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hl 2
        _ = Mh ^ 2 * (1 + ∑ i, |y i|) ^ 2 := mul_pow _ _ _
    have hint21 : Integrable (fun y : I → ℝ =>
        (∑ i, h i * y i) ^ 2 * detWeight v p y -
          2 * μ * ((∑ i, h i * y i) * detWeight v p y)) :=
      hint2.sub (hint1.const_mul (2 * μ))
    have hexp : (∫ y : I → ℝ, (∑ i, h i * y i - μ) ^ 2 * detWeight v p y) =
        (∫ y : I → ℝ, (∑ i, h i * y i) ^ 2 * detWeight v p y) -
        2 * μ * (∫ y : I → ℝ, (∑ i, h i * y i) * detWeight v p y) +
        μ ^ 2 * detZ v p := by
      have hfun : (fun y : I → ℝ => (∑ i, h i * y i - μ) ^ 2 * detWeight v p y) =
          fun y : I → ℝ => ((∑ i, h i * y i) ^ 2 * detWeight v p y -
            2 * μ * ((∑ i, h i * y i) * detWeight v p y)) +
            μ ^ 2 * detWeight v p y := by
        funext y; ring
      rw [hfun, integral_add hint21 (hint0.const_mul (μ ^ 2)),
        integral_sub hint2 (hint1.const_mul (2 * μ)), integral_const_mul, integral_const_mul]
      rfl
    have hval : ((∫ y : I → ℝ, (∑ i, h i * y i) ^ 2 * detWeight v p y) * detZ v p -
        (∫ y : I → ℝ, (∑ i, h i * y i) * detWeight v p y) *
          (∫ y : I → ℝ, (∑ i, h i * y i) * detWeight v p y)) / (detZ v p) ^ 2 =
        (∫ y : I → ℝ, (∑ i, h i * y i - μ) ^ 2 * detWeight v p y) / detZ v p := by
      rw [hexp]
      dsimp only [μ]
      field_simp [hZne]
      ring
    rw [hval] at hdiv
    exact hdiv.congr_of_eventuallyEq heq
  have hB_deriv_near : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s : ℝ => ∑ i, logBeta (p i + s * h i))
        (∑ i, deriv logBeta (p i + t * h i) * h i) t := by
    filter_upwards [hlt1_near] with t ht
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hlin : HasDerivAt (fun s : ℝ => p i + s * h i) (h i) t := by
      simpa using ((hasDerivAt_id t).mul_const (h i)).const_add (p i)
    have hlog := hasDerivAt_logBeta (ht i).1 (ht i).2
    rw [← deriv_logBeta_eq (ht i).1 (ht i).2] at hlog
    exact HasDerivAt.comp (h₂ := logBeta) t hlog hlin
  have hB_d2 : HasDerivAt (deriv (fun s : ℝ => ∑ i, logBeta (p i + s * h i)))
      (∑ i, (h i) ^ 2 * iteratedDeriv 2 logBeta (p i)) 0 := by
    have heq : deriv (fun s : ℝ => ∑ i, logBeta (p i + s * h i)) =ᶠ[𝓝 (0 : ℝ)]
        fun t => ∑ i, deriv logBeta (p i + t * h i) * h i :=
      hB_deriv_near.mono fun t ht => ht.deriv
    have hsum : HasDerivAt (fun t : ℝ => ∑ i, deriv logBeta (p i + t * h i) * h i)
        (∑ i, (h i) ^ 2 * iteratedDeriv 2 logBeta (p i)) 0 := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hlin : HasDerivAt (fun s : ℝ => p i + s * h i) (h i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h i)).const_add (p i)
      have hp_i1 : p i < 1 := rankDomain_lt_one v hv hd hp i
      have hd2 := hasDerivAt_deriv_logBeta (hp.1 i) hp_i1
      have hp0eq : p i + (0 : ℝ) * h i = p i := by ring
      rw [← hp0eq] at hd2
      have hcomp := (hd2.comp 0 hlin).mul_const (h i)
      dsimp only [Function.comp_def] at hcomp
      simp only [zero_mul, add_zero] at hcomp
      convert hcomp using 1
      rw [iteratedDeriv_two_logBeta_eq (hp.1 i) hp_i1]
      ring
    exact hsum.congr_of_eventuallyEq heq
  have hcalL_diff_near :
      ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun s : ℝ => calL v (fun i => p i + s * h i)) t := by
    filter_upwards [hlogZ_deriv_near, hB_deriv_near] with t ht1 ht2
    exact (ht1.fun_sub ht2).differentiableAt
  have hcalL_deriv_near :
      deriv (fun t : ℝ => calL v (fun i => p i + t * h i)) =ᶠ[𝓝 (0 : ℝ)]
        fun t => deriv (fun s : ℝ => Real.log (detZ v (fun i => p i + s * h i))) t -
          deriv (fun s : ℝ => ∑ i, logBeta (p i + s * h i)) t := by
    filter_upwards [hlogZ_deriv_near, hB_deriv_near] with t ht1 ht2
    change deriv (fun s : ℝ => Real.log (detZ v (fun i => p i + s * h i)) -
      ∑ i, logBeta (p i + s * h i)) t = _
    rw [(ht1.fun_sub ht2).deriv, ht1.deriv, ht2.deriv]
  exact ⟨hcalL_diff_near, (hlogZ_d2.fun_sub hB_d2).congr_of_eventuallyEq hcalL_deriv_near⟩

lemma iteratedDeriv_two_calL_line [Nonempty I] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {p : I → ℝ} (hp : rankDomain v p) (h : I → ℝ) :
    let μ := (∫ y : I → ℝ, (∑ i, h i * y i) * detWeight v p y) / detZ v p
    iteratedDeriv 2 (fun t : ℝ => calL v (fun i => p i + t * h i)) 0 =
      (∫ y : I → ℝ, (∑ i, h i * y i - μ) ^ 2 * detWeight v p y) / detZ v p -
      ∑ i, (h i) ^ 2 * iteratedDeriv 2 logBeta (p i) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_calL_line_near v hv hd hp h).2.deriv

end DetZDerivatives

section ConditionalDecomposition

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]

omit [DecidableEq E] in
private lemma radiusSq_nn (u : E → ℂ) : 0 ≤ radiusSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq E] in
private lemma herm_add_r (u x y : E → ℂ) : herm u (x + y) = herm u x + herm u y :=
  dotProduct_add _ _ _

omit [DecidableEq E] in
private lemma herm_sum_r {ι : Type} (s : Finset ι) (u : E → ℂ) (f : ι → E → ℂ) :
    herm u (∑ j ∈ s, f j) = ∑ j ∈ s, herm u (f j) :=
  dotProduct_sum _ _ _

omit [DecidableEq E] in
private lemma herm_cs (u w : E → ℂ) : ‖herm u w‖ ^ 2 ≤ radiusSq u * radiusSq w := by
  unfold herm radiusSq dotProduct
  have htri : ‖∑ k, star (u k) * w k‖ ≤ ∑ k, ‖u k‖ * ‖w k‖ := by
    calc ‖∑ k, star (u k) * w k‖ ≤ ∑ k, ‖star (u k) * w k‖ := norm_sum_le _ _
      _ = ∑ k, ‖u k‖ * ‖w k‖ := by simp_rw [norm_mul, norm_star]
  calc ‖∑ k, star (u k) * w k‖ ^ 2 ≤ (∑ k, ‖u k‖ * ‖w k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ k, ‖u k‖ ^ 2) * (∑ k, ‖w k‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- `T_i(y) = I_d + ∑_{j ≠ i} exp(y_j) v_j v_j^*`, independent of `y_i`. -/
def T_omit (v : I → E → ℂ) (i : I) (y : I → ℝ) : Matrix E E ℂ :=
  1 + ∑ j ∈ Finset.univ.erase i, (Real.exp (y j) : ℂ) • Matrix.vecMulVec (v j) (star (v j))

lemma T_omit_posDef (v : I → E → ℂ) (i : I) (y : I → ℝ) : (T_omit v i y).PosDef := by
  unfold T_omit
  refine Matrix.PosDef.one.add_posSemidef ?_
  exact psd_sum (Finset.univ.erase i) fun j _ =>
    (posDef_vecMulVec_psd (v j)).smul (Complex.zero_le_real.mpr (Real.exp_pos _).le)

omit [Fintype E] in
lemma T_omit_congr (v : I → E → ℂ) (i : I) {y₁ y₂ : I → ℝ}
    (h : ∀ j, j ≠ i → y₁ j = y₂ j) : T_omit v i y₁ = T_omit v i y₂ := by
  unfold T_omit
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Finset.mem_erase.mp hj).1]

/-- `b_i(y) = Re ⟨v_i, T_i(y)⁻¹ v_i⟩`. -/
def b_cond (v : I → E → ℂ) (i : I) (y : I → ℝ) : ℝ :=
  (herm (v i) ((T_omit v i y)⁻¹ *ᵥ v i)).re

lemma b_cond_congr (v : I → E → ℂ) (i : I) {y₁ y₂ : I → ℝ}
    (h : ∀ j, j ≠ i → y₁ j = y₂ j) : b_cond v i y₁ = b_cond v i y₂ := by
  unfold b_cond; rw [T_omit_congr v i h]

lemma herm_inv_spectral {A : Matrix E E ℂ} (hA : A.PosDef) (u : E → ℂ) :
    let hH := hA.isHermitian
    let U : Matrix E E ℂ := hH.eigenvectorUnitary.val
    let L : E → ℝ := hH.eigenvalues
    let c : E → ℂ := Uᴴ *ᵥ u
    (herm u (A⁻¹ *ᵥ u)).re = ∑ k, (L k)⁻¹ * ‖c k‖ ^ 2 ∧
    radiusSq u = ∑ k, ‖c k‖ ^ 2 := by
  intro hH U L c
  have hU_left : Uᴴ * U = 1 := hH.eigenvectorUnitary.property.1
  have hU_right : U * Uᴴ = 1 := hH.eigenvectorUnitary.property.2
  have hspec : A = U * Matrix.diagonal (fun k => (L k : ℂ)) * Uᴴ := hH.spectral_theorem
  have hL_pos : ∀ k, 0 < L k := hA.eigenvalues_pos
  have hinv : A⁻¹ = U * Matrix.diagonal (fun k => ((L k)⁻¹ : ℂ)) * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    have hdiag : Matrix.diagonal (fun k => (L k : ℂ)) * Matrix.diagonal (fun k => ((L k)⁻¹ : ℂ)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext a b
      by_cases hab : a = b
      · subst hab; simp [(hL_pos a).ne']
      · simp [hab]
    calc A * (U * Matrix.diagonal (fun k => ((L k)⁻¹ : ℂ)) * Uᴴ)
        = U * Matrix.diagonal (fun k => (L k : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun k => ((L k)⁻¹ : ℂ)) * Uᴴ := by
          rw [hspec]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k => (L k : ℂ)) * Matrix.diagonal (fun k => ((L k)⁻¹ : ℂ))) * Uᴴ := by
          rw [hU_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Uᴴ := by rw [hdiag, Matrix.mul_one]
      _ = 1 := hU_right
  have hUc : U *ᵥ c = u := by
    dsimp [c]; rw [Matrix.mulVec_mulVec, hU_right, Matrix.one_mulVec]
  have hiso (x y : E → ℂ) : herm (U *ᵥ x) (U *ᵥ y) = herm x y := by
    rw [Resolvent.forward, Matrix.mulVec_mulVec, hU_left, Matrix.one_mulVec]
  constructor
  · have hAu : A⁻¹ *ᵥ u = U *ᵥ (fun k => ((L k)⁻¹ : ℂ) * c k) := by
      rw [hinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      congr 1; funext k; exact Matrix.mulVec_diagonal _ _ k
    rw [hAu, ← hUc, hiso]
    change (∑ k, star (c k) * (((L k)⁻¹ : ℂ) * c k)).re = _
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_left_comm, norm_square, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_comm]
  · have hcc := hiso c c
    rw [hUc, herm_self, herm_self] at hcc
    have hre := congrArg Complex.re hcc
    simp only [Complex.ofReal_re] at hre
    exact hre

lemma posDef_inv_quad_pos {A : Matrix E E ℂ} (hA : A.PosDef) {u : E → ℂ} (hu : u ≠ 0) :
    0 < (herm u (A⁻¹ *ᵥ u)).re := by
  obtain ⟨hinv, hrad⟩ := herm_inv_spectral hA u
  rw [hinv]
  have hr : 0 < radiusSq u := by
    rcases (radiusSq_nn u).eq_or_lt with h0 | hpos
    · exfalso; apply hu; funext x
      have hle : ‖u x‖ ^ 2 ≤ radiusSq u :=
        Finset.single_le_sum (fun k _ => sq_nonneg ‖u k‖) (Finset.mem_univ x)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    · exact hpos
  rw [hrad] at hr
  have hex : ∃ k ∈ Finset.univ, 0 < ‖(hA.isHermitian.eigenvectorUnitary.valᴴ *ᵥ u) k‖ ^ 2 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ k : E, ‖(hA.isHermitian.eigenvectorUnitary.valᴴ *ᵥ u) k‖ ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun k hk => hall k hk
    linarith
  obtain ⟨k₀, hk₀, hpos₀⟩ := hex
  exact Finset.sum_pos'
    (fun k _ => mul_nonneg (inv_pos.mpr (hA.eigenvalues_pos k)).le (sq_nonneg _))
    ⟨k₀, hk₀, mul_pos (inv_pos.mpr (hA.eigenvalues_pos k₀)) hpos₀⟩

lemma b_cond_pos (v : I → E → ℂ) (i : I) (hvi : v i ≠ 0) (y : I → ℝ) :
    0 < b_cond v i y :=
  posDef_inv_quad_pos (T_omit_posDef v i y) hvi

lemma Hdet_factor (v : I → E → ℂ) (i : I) (y : I → ℝ) :
    Hdet v y = ((T_omit v i y).det).re * (1 + b_cond v i y * Real.exp (y i)) := by
  have hsplit : Hmat v y =
      T_omit v i y + (Real.exp (y i) : ℂ) • Matrix.vecMulVec (v i) (star (v i)) := by
    unfold Hmat T_omit
    rw [add_assoc]
    congr 1
    rw [add_comm, Finset.add_sum_erase _
      (fun j => (Real.exp (y j) : ℂ) • Matrix.vecMulVec (v j) (star (v j)))
      (Finset.mem_univ i)]
  have hupd := (posDef_det_rank_one_update (T_omit_posDef v i y) (v i) (Real.exp_pos (y i)).le).2
  unfold Hdet b_cond
  rw [hsplit, hupd]
  ring

lemma b_cond_bounds (v : I → E → ℂ) (i : I) (y : I → ℝ) :
    let M₀ := 1 + ∑ j ∈ Finset.univ.erase i, Real.exp (y j) * radiusSq (v j)
    radiusSq (v i) / M₀ ≤ b_cond v i y ∧ b_cond v i y ≤ radiusSq (v i) := by
  intro M₀
  let A := T_omit v i y
  have hA : A.PosDef := T_omit_posDef v i y
  let hH := hA.isHermitian
  let U : Matrix E E ℂ := hH.eigenvectorUnitary.val
  let L : E → ℝ := hH.eigenvalues
  let c : E → ℂ := Uᴴ *ᵥ v i
  have hspec := herm_inv_spectral hA (v i)
  have hAspec : A = U * Matrix.diagonal (fun l => (L l : ℂ)) * Uᴴ := hH.spectral_theorem
  have hM₀_pos : 0 < M₀ := by
    dsimp [M₀]
    have : 0 ≤ ∑ j ∈ Finset.univ.erase i, Real.exp (y j) * radiusSq (v j) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (Real.exp_pos _).le (radiusSq_nn _)
    linarith
  have hL_bounds : ∀ k, 1 ≤ L k ∧ L k ≤ M₀ := by
    intro k
    let ek : E → ℂ := Pi.single (M := fun _ : E => ℂ) k (1 : ℂ)
    let e : E → ℂ := U *ᵥ ek
    have hU_left : Uᴴ * U = 1 := hH.eigenvectorUnitary.property.1
    have he_norm : radiusSq e = 1 := by
      have hiso : herm e e = herm ek ek := by
        dsimp [e]; rw [Resolvent.forward, Matrix.mulVec_mulVec, hU_left, Matrix.one_mulVec]
      rw [herm_self, herm_self] at hiso
      have hre := congrArg Complex.re hiso
      simp only [Complex.ofReal_re] at hre
      rw [hre]
      unfold radiusSq
      rw [Finset.sum_eq_single k]
      · simp [ek]
      · intro l _ hlk; simp [ek, Pi.single_eq_of_ne hlk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hAe : (herm e (A *ᵥ e)).re = L k := by
      have hAe_vec : A *ᵥ e = U *ᵥ (fun l => (L l : ℂ) * ek l) := by
        dsimp [e]
        rw [hAspec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU_left,
          Matrix.mul_one, ← Matrix.mulVec_mulVec]
        congr 1; funext l; exact Matrix.mulVec_diagonal _ _ l
      rw [hAe_vec]
      have hiso : herm e (U *ᵥ (fun l => (L l : ℂ) * ek l)) =
          herm ek (fun l => (L l : ℂ) * ek l) := by
        dsimp [e]; rw [Resolvent.forward, Matrix.mulVec_mulVec, hU_left, Matrix.one_mulVec]
      rw [hiso]
      change (∑ l, star (ek l) * ((L l : ℂ) * ek l)).re = L k
      rw [Finset.sum_eq_single k]
      · simp [ek]
      · intro l _ hlk; simp [ek, Pi.single_eq_of_ne hlk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hquad : (herm e (A *ᵥ e)).re =
        radiusSq e + ∑ j ∈ Finset.univ.erase i, Real.exp (y j) * ‖herm (v j) e‖ ^ 2 := by
      dsimp [A, T_omit]
      rw [Matrix.add_mulVec, Matrix.one_mulVec, herm_add_r, Complex.add_re, herm_self,
        Complex.ofReal_re, Matrix.sum_mulVec, herm_sum_r, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      change (herm e (((Real.exp (y j) : ℂ) • Matrix.vecMulVec (v j) (star (v j))) *ᵥ e)).re = _
      rw [Matrix.smul_mulVec, herm_smul_right, real_mul_re]
      congr 1
      have hvec : Matrix.vecMulVec (v j) (star (v j)) *ᵥ e = herm (v j) e • v j := by
        ext x
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
          herm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hvec, herm_smul_right, ← herm_star (v j) e, mul_comm, norm_square, Complex.ofReal_re]
    rw [hAe, he_norm] at hquad
    constructor
    · have : 0 ≤ ∑ j ∈ Finset.univ.erase i, Real.exp (y j) * ‖herm (v j) e‖ ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      linarith
    · rw [hquad]
      dsimp [M₀]
      gcongr with j _
      have hcs := herm_cs (v j) e
      rw [he_norm, mul_one] at hcs
      exact hcs
  change radiusSq (v i) / M₀ ≤ (herm (v i) (A⁻¹ *ᵥ v i)).re ∧
    (herm (v i) (A⁻¹ *ᵥ v i)).re ≤ radiusSq (v i)
  rw [hspec.1, hspec.2]
  constructor
  · rw [div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (hA.eigenvalues_pos k) (hL_bounds k).2) (sq_nonneg _)
  · refine Finset.sum_le_sum fun k _ => ?_
    have h1 : (L k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hL_bounds k).1
    nlinarith [sq_nonneg ‖c k‖]

lemma abs_log_b_cond_bound (v : I → E → ℂ) (i : I) (hvi : v i ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : I → ℝ, |Real.log (b_cond v i y)| ≤ C + ∑ j, |y j| := by
  have hr : 0 < radiusSq (v i) := by
    rcases (radiusSq_nn (v i)).eq_or_lt with h0 | hpos
    · exfalso
      apply hvi; funext x
      have hle : ‖v i x‖ ^ 2 ≤ radiusSq (v i) :=
        Finset.single_le_sum (fun k _ => sq_nonneg ‖v i k‖) (Finset.mem_univ x)
      have hsq : ‖v i x‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · exact hpos
  let S₀ : ℝ := 1 + ∑ j, radiusSq (v j)
  have hS₀ : 1 ≤ S₀ := by
    dsimp [S₀]
    have hnn : 0 ≤ ∑ j : I, radiusSq (v j) := Finset.sum_nonneg fun j _ => radiusSq_nn (v j)
    linarith
  have hlogS_nn : 0 ≤ Real.log S₀ := Real.log_nonneg hS₀
  refine ⟨|Real.log (radiusSq (v i))| + Real.log S₀ + 1, by positivity, fun y => ?_⟩
  obtain ⟨hlo, hhi⟩ := b_cond_bounds v i y
  have hbpos := b_cond_pos v i hvi y
  let M₀ := 1 + ∑ j ∈ Finset.univ.erase i, Real.exp (y j) * radiusSq (v j)
  have hM₀_pos : 0 < M₀ := by
    dsimp [M₀]
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, Real.exp (y j) * radiusSq (v j) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (Real.exp_pos (y j)).le (radiusSq_nn (v j))
    linarith
  have hM₀_le : M₀ ≤ S₀ * Real.exp (∑ k, |y k|) := by
    have hsum_nn : 0 ≤ ∑ k, |y k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : (1 : ℝ) ≤ Real.exp (∑ k, |y k|) := Real.one_le_exp hsum_nn
    have h2 : ∑ j ∈ Finset.univ.erase i, Real.exp (y j) * radiusSq (v j) ≤
        (∑ j, radiusSq (v j)) * Real.exp (∑ k, |y k|) := by
      rw [Finset.sum_mul]
      refine le_trans (Finset.sum_le_sum fun j _ => ?_)
        (Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (radiusSq_nn _) (Real.exp_pos _).le)
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (radiusSq_nn _)
      exact (le_abs_self (y j)).trans
        (Finset.single_le_sum (fun k _ => abs_nonneg (y k)) (Finset.mem_univ j))
    dsimp [M₀, S₀]; linarith
  have hlog_hi : Real.log (b_cond v i y) ≤ Real.log (radiusSq (v i)) :=
    Real.log_le_log hbpos hhi
  have hlog_lo : Real.log (radiusSq (v i)) - Real.log S₀ - ∑ k, |y k| ≤ Real.log (b_cond v i y) := by
    have h1 : Real.log (radiusSq (v i) / M₀) ≤ Real.log (b_cond v i y) :=
      Real.log_le_log (div_pos hr hM₀_pos) hlo
    rw [Real.log_div hr.ne' hM₀_pos.ne'] at h1
    have h2 : Real.log M₀ ≤ Real.log S₀ + ∑ k, |y k| := by
      calc Real.log M₀ ≤ Real.log (S₀ * Real.exp (∑ k, |y k|)) :=
            Real.log_le_log hM₀_pos hM₀_le
        _ = Real.log S₀ + ∑ k, |y k| := by
            rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
    linarith
  rw [abs_le]
  have hsum_nn : 0 ≤ ∑ j, |y j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  constructor
  · linarith [neg_abs_le (Real.log (radiusSq (v i)))]
  · linarith [le_abs_self (Real.log (radiusSq (v i)))]

omit [Fintype E] in
lemma T_omit_continuous (v : I → E → ℂ) (i : I) : Continuous (T_omit v i) := by
  unfold T_omit
  refine continuous_const.add (continuous_finsetSum _ fun j _ => ?_)
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_apply j))).smul
    continuous_const

lemma matrix_det_continuous : Continuous (Matrix.det : Matrix E E ℂ → ℂ) := by
  fun_prop

lemma matrix_adjugate_continuous : Continuous (Matrix.adjugate : Matrix E E ℂ → Matrix E E ℂ) := by
  refine continuous_pi fun r => continuous_pi fun c => ?_
  simp only [Matrix.adjugate_apply]
  refine matrix_det_continuous.comp (continuous_pi fun a => continuous_pi fun b => ?_)
  by_cases hac : a = c
  · subst hac; simpa [Matrix.updateRow_self] using continuous_const
  · simp only [Matrix.updateRow_ne hac]
    exact (continuous_apply b).comp (continuous_apply a : Continuous fun B : Matrix E E ℂ => B a)

lemma matrix_inv_continuousAt {A : Matrix E E ℂ} (hdet : A.det ≠ 0) :
    ContinuousAt (fun B : Matrix E E ℂ => B⁻¹) A := by
  have heq : (fun B : Matrix E E ℂ => B⁻¹) = (fun B : Matrix E E ℂ => B.det⁻¹ • B.adjugate) := by
    funext B; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (matrix_det_continuous.continuousAt.inv₀ hdet).smul matrix_adjugate_continuous.continuousAt

lemma matrix_inv_continuousOn_posDef :
    ContinuousOn (fun A : Matrix E E ℂ => A⁻¹) {A | A.PosDef} := by
  intro A hA
  have hdet_ne : A.det ≠ 0 := by
    intro h0; exact (posDef_det_real_pos hA).1.ne' (by simp [h0])
  exact (matrix_inv_continuousAt hdet_ne).continuousWithinAt

lemma b_cond_continuous (v : I → E → ℂ) (i : I) : Continuous (b_cond v i) := by
  unfold b_cond
  have hinv : Continuous (fun y : I → ℝ => (T_omit v i y)⁻¹) :=
    matrix_inv_continuousOn_posDef.comp_continuous (T_omit_continuous v i) (T_omit_posDef v i)
  have hmv : Continuous (fun y : I → ℝ => (T_omit v i y)⁻¹ *ᵥ v i) := by
    refine continuous_pi fun k => continuous_finsetSum _ fun l _ => ?_
    exact (((continuous_apply l).comp ((continuous_apply k).comp hinv)).mul continuous_const)
  have hherm : Continuous (fun y : I → ℝ => herm (v i) ((T_omit v i y)⁻¹ *ᵥ v i)) := by
    unfold herm
    refine continuous_finsetSum _ fun k _ => ?_
    exact continuous_const.mul ((continuous_apply k).comp hmv)
  exact Complex.continuous_re.comp hherm

/-- Conditional mean `m_i(y) = (log B)'(p_i) - log b_i(y)` (independent of `y_i`). -/
def m_cond (v : I → E → ℂ) (p : I → ℝ) (i : I) (y : I → ℝ) : ℝ :=
  deriv logBeta (p i) - Real.log (b_cond v i y)

/-- Centered coordinate `g_i(y) = y_i - m_i(y)`. -/
def g_cond (v : I → E → ℂ) (p : I → ℝ) (i : I) (y : I → ℝ) : ℝ :=
  y i - m_cond v p i y

lemma m_cond_congr (v : I → E → ℂ) (p : I → ℝ) (i : I) {y₁ y₂ : I → ℝ}
    (h : ∀ j, j ≠ i → y₁ j = y₂ j) : m_cond v p i y₁ = m_cond v p i y₂ := by
  unfold m_cond; rw [b_cond_congr v i h]

lemma m_cond_continuous (v : I → E → ℂ) (p : I → ℝ) (i : I) (hvi : v i ≠ 0) :
    Continuous (m_cond v p i) :=
  continuous_const.sub ((b_cond_continuous v i).log fun y => (b_cond_pos v i hvi y).ne')

lemma g_cond_continuous (v : I → E → ℂ) (p : I → ℝ) (i : I) (hvi : v i ≠ 0) :
    Continuous (g_cond v p i) :=
  (continuous_apply i).sub (m_cond_continuous v p i hvi)

lemma m_cond_linear_bound (v : I → E → ℂ) (p : I → ℝ) (i : I) (hvi : v i ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : I → ℝ, |m_cond v p i y| ≤ C * (1 + ∑ j, |y j|) := by
  obtain ⟨C₀, hC₀, hB⟩ := abs_log_b_cond_bound v i hvi
  refine ⟨|deriv logBeta (p i)| + C₀ + 1, by positivity, fun y => ?_⟩
  have h1 : |m_cond v p i y| ≤ |deriv logBeta (p i)| + |Real.log (b_cond v i y)| := by
    unfold m_cond; exact abs_sub _ _
  have h2 := hB y
  have hsum : 0 ≤ ∑ j, |y j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  nlinarith [abs_nonneg (deriv logBeta (p i))]

lemma g_cond_linear_bound (v : I → E → ℂ) (p : I → ℝ) (i : I) (hvi : v i ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : I → ℝ, |g_cond v p i y| ≤ C * (1 + ∑ j, |y j|) := by
  obtain ⟨C₀, hC₀, hM⟩ := m_cond_linear_bound v p i hvi
  refine ⟨C₀ + 1, by positivity, fun y => ?_⟩
  have h1 : |g_cond v p i y| ≤ |y i| + |m_cond v p i y| := by
    unfold g_cond; exact abs_sub _ _
  have hyi : |y i| ≤ ∑ j, |y j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i)
  have h2 := hM y
  have hsum : 0 ≤ ∑ j, |y j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  nlinarith

/-- Measurable volume-preserving splitting of `I → ℝ` into coordinate `i` and the rest. -/
def splitCoord (i : I) : (I → ℝ) ≃ᵐ ℝ × ({j : I // j ≠ i} → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ) (fun j => j = i)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.funUnique {j : I // j = i} ℝ)
      (MeasurableEquiv.refl _))

lemma volume_preserving_splitCoord (i : I) :
    MeasurePreserving (splitCoord i) volume volume := by
  unfold splitCoord
  have h1 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ) (fun j => j = i))
      volume volume := by
    convert volume_preserving_piEquivPiSubtypeProd (fun _ : I => ℝ) (fun j => j = i)
  have h2 : MeasurePreserving (MeasurableEquiv.funUnique {j : I // j = i} ℝ) volume volume :=
    volume_preserving_funUnique {j : I // j = i} ℝ
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique {j : I // j = i} ℝ)
        (MeasurableEquiv.refl ({j : I // j ≠ i} → ℝ)))
      volume volume :=
    h2.prod (MeasurePreserving.id volume)
  exact h3.comp h1

omit [Fintype I] in
lemma splitCoord_symm_apply_self (i : I) (x : ℝ) (y' : {j : I // j ≠ i} → ℝ) :
    (splitCoord i).symm (x, y') i = x := by
  simp [splitCoord, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
    MeasurableEquiv.funUnique, MeasurableEquiv.piUnique, MeasurableEquiv.prodCongr]

omit [Fintype I] in
lemma splitCoord_symm_apply_ne (i : I) (x : ℝ) (y' : {j : I // j ≠ i} → ℝ)
    {j : I} (hji : j ≠ i) :
    (splitCoord i).symm (x, y') j = y' ⟨j, hji⟩ := by
  simp [splitCoord, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
    MeasurableEquiv.funUnique, MeasurableEquiv.piUnique, MeasurableEquiv.prodCongr, hji]

omit [Fintype I] in
lemma splitCoord_symm_continuous (i : I) : Continuous (splitCoord i).symm := by
  refine continuous_pi fun j => ?_
  by_cases hji : j = i
  · subst hji
    have heq : (fun q : ℝ × ({k : I // k ≠ j} → ℝ) => (splitCoord j).symm q j) = Prod.fst := by
      funext q; exact splitCoord_symm_apply_self j q.1 q.2
    rw [heq]; exact continuous_fst
  · have heq : (fun q : ℝ × ({k : I // k ≠ i} → ℝ) => (splitCoord i).symm q j) =
        fun q => q.2 ⟨j, hji⟩ := by
      funext q; exact splitCoord_symm_apply_ne i q.1 q.2 hji
    rw [heq]; exact (continuous_apply (⟨j, hji⟩ : {k : I // k ≠ i})).comp continuous_snd

lemma detWeight_split (v : I → E → ℂ) (p : I → ℝ) (i : I) (x : ℝ) (y' : {j : I // j ≠ i} → ℝ) :
    let y₀ := (splitCoord i).symm (0, y')
    detWeight v p ((splitCoord i).symm (x, y')) =
      (Real.exp (∑ j ∈ Finset.univ.erase i, p j * y₀ j) / ((T_omit v i y₀).det).re) *
      (Real.exp (p i * x) / (1 + b_cond v i y₀ * Real.exp x)) := by
  intro y₀
  have hcongr : ∀ j, j ≠ i → (splitCoord i).symm (x, y') j = y₀ j := by
    intro j hji
    dsimp only [y₀]
    rw [splitCoord_symm_apply_ne i x y' hji, splitCoord_symm_apply_ne i 0 y' hji]
  have hH := Hdet_factor v i ((splitCoord i).symm (x, y'))
  rw [splitCoord_symm_apply_self, T_omit_congr v i hcongr, b_cond_congr v i hcongr] at hH
  have hsum : ∑ j, p j * (splitCoord i).symm (x, y') j =
      p i * x + ∑ j ∈ Finset.univ.erase i, p j * y₀ j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), splitCoord_symm_apply_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hcongr j (Finset.mem_erase.mp hj).1]
  unfold detWeight
  rw [hH, hsum, Real.exp_add, mul_div_mul_comm]
  ring

lemma integral_shifted_beta {p b : ℝ} (hb : 0 < b) (φ : ℝ → ℝ) :
    (∫ x : ℝ, φ (x + Real.log b) * (Real.exp (p * x) / (1 + b * Real.exp x))) =
      b ^ (-p) * ∫ u : ℝ, φ u * (Real.exp (p * u) / (1 + Real.exp u)) := by
  rw [← integral_const_mul]
  rw [← integral_add_right_eq_self
    (fun u : ℝ => b ^ (-p) * (φ u * (Real.exp (p * u) / (1 + Real.exp u)))) (Real.log b)]
  congr 1; funext x
  have hexp1 : Real.exp (p * (x + Real.log b)) = b ^ p * Real.exp (p * x) := by
    rw [mul_add, Real.exp_add, Real.rpow_def_of_pos hb]; ring_nf
  have hexp2 : Real.exp (x + Real.log b) = b * Real.exp x := by
    rw [Real.exp_add, Real.exp_log hb]; ring
  have hmul : b ^ (-p) * b ^ p = 1 := by
    rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
  rw [hexp1, hexp2]
  calc φ (x + Real.log b) * (Real.exp (p * x) / (1 + b * Real.exp x))
      = (b ^ (-p) * b ^ p) * (φ (x + Real.log b) * (Real.exp (p * x) / (1 + b * Real.exp x))) := by
        rw [hmul, one_mul]
    _ = b ^ (-p) * (φ (x + Real.log b) * (b ^ p * Real.exp (p * x) / (1 + b * Real.exp x))) := by
        ring

lemma integral_g_cond_slice_zero {p b : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b) :
    (∫ x : ℝ, (x - (deriv logBeta p - Real.log b)) *
      (Real.exp (p * x) / (1 + b * Real.exp x))) = 0 := by
  have h := integral_shifted_beta (p := p) hb (fun u => u - deriv logBeta p)
  have hrew : (fun x : ℝ => (x + Real.log b - deriv logBeta p) *
      (Real.exp (p * x) / (1 + b * Real.exp x))) =
      fun x : ℝ => (x - (deriv logBeta p - Real.log b)) *
        (Real.exp (p * x) / (1 + b * Real.exp x)) := by
    funext x; ring
  rw [hrew] at h
  rw [h]
  have hint0 : Integrable (fun u : ℝ => Real.exp (p * u) / (1 + Real.exp u)) := by
    simpa using betaKernel_poly_integrable hp0 hp1 0
  have hint1 : Integrable (fun u : ℝ => u * (Real.exp (p * u) / (1 + Real.exp u))) := by
    refine (betaKernel_poly_integrable hp0 hp1 1).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (Continuous.mul (by fun_prop)
        (Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, pow_one, abs_of_pos (betaKernel_pos p x)]
  have hsub : (fun u : ℝ => (u - deriv logBeta p) * (Real.exp (p * u) / (1 + Real.exp u))) =
      fun u : ℝ => u * (Real.exp (p * u) / (1 + Real.exp u)) -
        deriv logBeta p * (Real.exp (p * u) / (1 + Real.exp u)) := by
    funext u; ring
  rw [hsub, integral_sub hint1 (hint0.const_mul _), integral_const_mul,
    deriv_logBeta_eq hp0 hp1]
  have hne : betaInt p ≠ 0 := (betaInt_pos hp0 hp1).ne'
  change b ^ (-p) * ((∫ u : ℝ, u * (Real.exp (p * u) / (1 + Real.exp u))) -
    (∫ u : ℝ, u * (Real.exp (p * u) / (1 + Real.exp u))) / betaInt p * betaInt p) = 0
  rw [div_mul_cancel₀ _ hne, sub_self, mul_zero]

lemma integral_g_cond_slice_sq {p b : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b) :
    (∫ x : ℝ, (x - (deriv logBeta p - Real.log b)) ^ 2 *
      (Real.exp (p * x) / (1 + b * Real.exp x))) =
      iteratedDeriv 2 logBeta p * (∫ x : ℝ, Real.exp (p * x) / (1 + b * Real.exp x)) := by
  have h2 := integral_shifted_beta (p := p) hb (fun u => (u - deriv logBeta p) ^ 2)
  have h0 := integral_shifted_beta (p := p) hb (fun _ => (1 : ℝ))
  simp only [one_mul] at h0
  have hrew : (fun x : ℝ => (x + Real.log b - deriv logBeta p) ^ 2 *
      (Real.exp (p * x) / (1 + b * Real.exp x))) =
      fun x : ℝ => (x - (deriv logBeta p - Real.log b)) ^ 2 *
        (Real.exp (p * x) / (1 + b * Real.exp x)) := by
    funext x; ring
  rw [hrew] at h2
  rw [h2, h0, iteratedDeriv_two_logBeta_eq hp0 hp1]
  change b ^ (-p) * (∫ u : ℝ, (u - deriv logBeta p) ^ 2 * (Real.exp (p * u) / (1 + Real.exp u))) =
    (∫ u : ℝ, (u - deriv logBeta p) ^ 2 * (Real.exp (p * u) / (1 + Real.exp u))) / betaInt p *
      (b ^ (-p) * betaInt p)
  have hne : betaInt p ≠ 0 := (betaInt_pos hp0 hp1).ne'
  field_simp [hne]

lemma integral_g_cond_mul_indep [Nonempty I] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {p : I → ℝ} (hp : rankDomain v p) (i : I)
    {F : (I → ℝ) → ℝ}
    (hF_indep : ∀ y₁ y₂ : I → ℝ, (∀ j, j ≠ i → y₁ j = y₂ j) → F y₁ = F y₂)
    (hF_int : Integrable (fun y : I → ℝ => g_cond v p i y * F y * detWeight v p y)) :
    (∫ y : I → ℝ, g_cond v p i y * F y * detWeight v p y) = 0 := by
  have hvi : v i ≠ 0 := by
    intro h0; have hM := hd i; rw [hv i i] at hM; simp [h0] at hM
  have hp0 : 0 < p i := hp.1 i
  have hp1 : p i < 1 := rankDomain_lt_one v hv hd hp i
  have hmp := (volume_preserving_splitCoord i).symm
  have hint_prod : Integrable (fun q : ℝ × ({j : I // j ≠ i} → ℝ) =>
      g_cond v p i ((splitCoord i).symm q) * F ((splitCoord i).symm q) *
        detWeight v p ((splitCoord i).symm q)) (volume.prod volume) :=
    (hmp.integrable_comp_emb (splitCoord i).symm.measurableEmbedding).mpr hF_int
  have hcomp : (∫ y : I → ℝ, g_cond v p i y * F y * detWeight v p y) =
      ∫ q : ℝ × ({j : I // j ≠ i} → ℝ),
        g_cond v p i ((splitCoord i).symm q) * F ((splitCoord i).symm q) *
          detWeight v p ((splitCoord i).symm q) ∂(volume.prod volume) :=
    (hmp.integral_comp' (g := fun y : I → ℝ => g_cond v p i y * F y * detWeight v p y)).symm
  rw [hcomp, integral_prod_symm _ hint_prod]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y' => ?_)
  dsimp only
  let y₀ := (splitCoord i).symm (0, y')
  have hcongr (x : ℝ) : ∀ j, j ≠ i → (splitCoord i).symm (x, y') j = y₀ j := by
    intro j hji
    dsimp only [y₀]
    rw [splitCoord_symm_apply_ne i x y' hji, splitCoord_symm_apply_ne i 0 y' hji]
  have hrew : (fun x : ℝ => g_cond v p i ((splitCoord i).symm (x, y')) *
        F ((splitCoord i).symm (x, y')) * detWeight v p ((splitCoord i).symm (x, y'))) =
      fun x : ℝ => (F y₀ * (Real.exp (∑ j ∈ Finset.univ.erase i, p j * y₀ j) /
          ((T_omit v i y₀).det).re)) *
        ((x - (deriv logBeta (p i) - Real.log (b_cond v i y₀))) *
          (Real.exp (p i * x) / (1 + b_cond v i y₀ * Real.exp x))) := by
    funext x
    rw [detWeight_split v p i x y', hF_indep _ _ (hcongr x)]
    unfold g_cond m_cond
    rw [splitCoord_symm_apply_self, b_cond_congr v i (hcongr x)]
    ring
  rw [hrew, integral_const_mul, integral_g_cond_slice_zero hp0 hp1 (b_cond_pos v i hvi y₀), mul_zero]
  rfl

lemma integral_g_cond_sq [Nonempty I] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {p : I → ℝ} (hp : rankDomain v p) (i : I) :
    (∫ y : I → ℝ, (g_cond v p i y) ^ 2 * detWeight v p y) =
      iteratedDeriv 2 logBeta (p i) * detZ v p := by
  have hvi : v i ≠ 0 := by
    intro h0; have hM := hd i; rw [hv i i] at hM; simp [h0] at hM
  have hp0 : 0 < p i := hp.1 i
  have hp1 : p i < 1 := rankDomain_lt_one v hv hd hp i
  obtain ⟨Cg, _, hgB⟩ := g_cond_linear_bound v p i hvi
  have hint_g2 : Integrable (fun y : I → ℝ => (g_cond v p i y) ^ 2 * detWeight v p y) := by
    refine detWeight_poly_integrable v hp 2
      ((g_cond_continuous v p i hvi).pow 2).aestronglyMeasurable (Cg ^ 2) fun y => ?_
    rw [abs_pow]
    calc |g_cond v p i y| ^ 2 ≤ (Cg * (1 + ∑ j, |y j|)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hgB y) 2
      _ = Cg ^ 2 * (1 + ∑ j, |y j|) ^ 2 := mul_pow _ _ _
  have hint_w : Integrable (detWeight v p) := detZ_integrable_of_rankDomain v hp
  have hmp := (volume_preserving_splitCoord i).symm
  have hint_prod2 : Integrable (fun q : ℝ × ({j : I // j ≠ i} → ℝ) =>
      (g_cond v p i ((splitCoord i).symm q)) ^ 2 * detWeight v p ((splitCoord i).symm q))
      (volume.prod volume) :=
    (hmp.integrable_comp_emb (splitCoord i).symm.measurableEmbedding).mpr hint_g2
  have hint_prod0 : Integrable (fun q : ℝ × ({j : I // j ≠ i} → ℝ) =>
      detWeight v p ((splitCoord i).symm q)) (volume.prod volume) :=
    (hmp.integrable_comp_emb (splitCoord i).symm.measurableEmbedding).mpr hint_w
  have hL : (∫ y : I → ℝ, (g_cond v p i y) ^ 2 * detWeight v p y) =
      ∫ y' : {j : I // j ≠ i} → ℝ, ∫ x : ℝ,
        (g_cond v p i ((splitCoord i).symm (x, y'))) ^ 2 *
          detWeight v p ((splitCoord i).symm (x, y')) := by
    rw [← hmp.integral_comp' (g := fun y : I → ℝ => (g_cond v p i y) ^ 2 * detWeight v p y)]
    exact integral_prod_symm _ hint_prod2
  have hR : detZ v p = ∫ y' : {j : I // j ≠ i} → ℝ, ∫ x : ℝ,
      detWeight v p ((splitCoord i).symm (x, y')) := by
    change (∫ y : I → ℝ, detWeight v p y) = _
    rw [← hmp.integral_comp' (g := detWeight v p)]
    exact integral_prod_symm _ hint_prod0
  rw [hL, hR, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
  dsimp only
  let y₀ := (splitCoord i).symm (0, y')
  have hcongr (x : ℝ) : ∀ j, j ≠ i → (splitCoord i).symm (x, y') j = y₀ j := by
    intro j hji
    dsimp only [y₀]
    rw [splitCoord_symm_apply_ne i x y' hji, splitCoord_symm_apply_ne i 0 y' hji]
  let c₀ := Real.exp (∑ j ∈ Finset.univ.erase i, p j * y₀ j) / ((T_omit v i y₀).det).re
  have hrew2 : (fun x : ℝ => (g_cond v p i ((splitCoord i).symm (x, y'))) ^ 2 *
        detWeight v p ((splitCoord i).symm (x, y'))) =
      fun x : ℝ => c₀ * ((x - (deriv logBeta (p i) - Real.log (b_cond v i y₀))) ^ 2 *
          (Real.exp (p i * x) / (1 + b_cond v i y₀ * Real.exp x))) := by
    funext x
    rw [detWeight_split v p i x y']
    unfold g_cond m_cond
    rw [splitCoord_symm_apply_self, b_cond_congr v i (hcongr x)]
    dsimp [c₀]; ring
  have hrew0 : (fun x : ℝ => detWeight v p ((splitCoord i).symm (x, y'))) =
      fun x : ℝ => c₀ * (Real.exp (p i * x) / (1 + b_cond v i y₀ * Real.exp x)) := by
    funext x; exact detWeight_split v p i x y'
  rw [hrew2, hrew0, integral_const_mul, integral_const_mul,
    integral_g_cond_slice_sq hp0 hp1 (b_cond_pos v i hvi y₀)]
  ring

end ConditionalDecomposition

section ShermanMorrisonCovariance

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]

/-- Exact Sherman–Morrison quadratic form difference for a rank-1 PSD update. -/
lemma sherman_morrison_quad {A : Matrix E E ℂ} (hA : A.PosDef) (u w : E → ℂ)
    {c : ℝ} (hc : 0 ≤ c) :
    let A' := A + (c : ℂ) • Matrix.vecMulVec u (star u)
    (herm w (A⁻¹ *ᵥ w)).re - (herm w (A'⁻¹ *ᵥ w)).re =
      c * ‖herm u (A⁻¹ *ᵥ w)‖ ^ 2 / (1 + c * (herm u (A⁻¹ *ᵥ u)).re) := by
  intro A'
  have hA' : A'.PosDef := hA.add_posSemidef
    ((posDef_vecMulVec_psd u).smul (Complex.zero_le_real.mpr hc))
  have hA_unit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hA'_unit : IsUnit A'.det := (Matrix.isUnit_iff_isUnit_det A').mp hA'.isUnit
  have hq_nn : 0 ≤ (herm u (A⁻¹ *ᵥ u)).re := by
    by_cases hu : u = 0
    · simp [hu, herm]
    · exact (posDef_inv_quad_pos hA hu).le
  have hq_im : (herm u (A⁻¹ *ᵥ u)).im = 0 := by
    let x := A⁻¹ *ᵥ u
    have hAx : A *ᵥ x = u := by
      dsimp [x]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_unit, Matrix.one_mulVec]
    have h1 : herm u x = star (herm x (A *ᵥ x)) := by rw [hAx, herm_star]
    have h2 : (herm x (A *ᵥ x)).im = 0 := by
      have hher : star (herm x (A *ᵥ x)) = herm x (A *ᵥ x) := by
        rw [herm_star, Resolvent.forward, hA.isHermitian.eq]
      exact Complex.conj_eq_iff_im.mp hher
    rw [h1]; simp [h2]
  have hdenom_pos : 0 < 1 + c * (herm u (A⁻¹ *ᵥ u)).re := by positivity
  have hdenomC : (1 : ℂ) + (c : ℂ) * herm u (A⁻¹ *ᵥ u) =
      ((1 + c * (herm u (A⁻¹ *ᵥ u)).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [Complex.mul_re]
    · simp [Complex.mul_im, hq_im]
  have hdenomC_ne : (1 : ℂ) + (c : ℂ) * herm u (A⁻¹ *ᵥ u) ≠ 0 := by
    rw [hdenomC]; exact Complex.ofReal_ne_zero.mpr hdenom_pos.ne'
  let α : ℂ := (c : ℂ) * herm u (A⁻¹ *ᵥ w) / (1 + (c : ℂ) * herm u (A⁻¹ *ᵥ u))
  let v_sol : E → ℂ := A⁻¹ *ᵥ w - α • (A⁻¹ *ᵥ u)
  have hvec_mul (x : E → ℂ) : Matrix.vecMulVec u (star u) *ᵥ x = herm u x • u := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      herm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hsol : A' *ᵥ v_sol = w := by
    dsimp only [A', v_sol]
    rw [Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_unit,
      Matrix.one_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      hvec_mul, herm_sub_right, herm_smul_right, smul_smul, sub_add_eq_add_sub,
      add_sub_assoc]
    have hcoeff : ((c : ℂ) * (herm u (A⁻¹ *ᵥ w) - α * herm u (A⁻¹ *ᵥ u))) • u - α • u = 0 := by
      rw [← sub_smul]
      have hz : (c : ℂ) * (herm u (A⁻¹ *ᵥ w) - α * herm u (A⁻¹ *ᵥ u)) - α = 0 := by
        dsimp [α]; field_simp [hdenomC_ne]; ring
      rw [hz, zero_smul]
    rw [hcoeff, add_zero]
  have hA'_inv : A'⁻¹ *ᵥ w = v_sol := by
    calc A'⁻¹ *ᵥ w = A'⁻¹ *ᵥ (A' *ᵥ v_sol) := by rw [hsol]
      _ = v_sol := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA'_unit, Matrix.one_mulVec]
  have hsymm : herm w (A⁻¹ *ᵥ u) = star (herm u (A⁻¹ *ᵥ w)) := by
    have hAu : A *ᵥ (A⁻¹ *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_unit, Matrix.one_mulVec]
    have hAw : A *ᵥ (A⁻¹ *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_unit, Matrix.one_mulVec]
    calc herm w (A⁻¹ *ᵥ u) = herm (A *ᵥ (A⁻¹ *ᵥ w)) (A⁻¹ *ᵥ u) := by rw [hAw]
      _ = herm (A⁻¹ *ᵥ w) (Aᴴ *ᵥ (A⁻¹ *ᵥ u)) := Resolvent.forward _ _ _
      _ = herm (A⁻¹ *ᵥ w) (A *ᵥ (A⁻¹ *ᵥ u)) := by rw [hA.isHermitian.eq]
      _ = herm (A⁻¹ *ᵥ w) u := by rw [hAu]
      _ = star (herm u (A⁻¹ *ᵥ w)) := (herm_star _ _).symm
  rw [hA'_inv]
  dsimp only [v_sol]
  rw [herm_sub_right, Complex.sub_re, sub_sub_cancel, herm_smul_right, hsymm]
  dsimp [α]
  have hsq : herm u (A⁻¹ *ᵥ w) * star (herm u (A⁻¹ *ᵥ w)) = ((‖herm u (A⁻¹ *ᵥ w)‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, norm_square]
  rw [hdenomC, div_mul_eq_mul_div, mul_assoc, ← Complex.star_def, hsq,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

omit [Fintype E] in
private lemma T_omit_coord_diff (v : I → E → ℂ) {i j : I} (hij : i ≠ j)
    (y' : {k : I // k ≠ i} → ℝ) (x₁ x₂ : ℝ) :
    T_omit v j ((splitCoord i).symm (x₂, y')) =
      T_omit v j ((splitCoord i).symm (x₁, y')) +
      ((Real.exp x₂ - Real.exp x₁ : ℝ) : ℂ) • Matrix.vecMulVec (v i) (star (v i)) := by
  let y₁ := (splitCoord i).symm (x₁, y')
  let y₂ := (splitCoord i).symm (x₂, y')
  unfold T_omit
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  rw [add_assoc]
  congr 1
  rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hi_mem]
  have hrest : ∑ k ∈ (Finset.univ.erase j).erase i,
        (Real.exp (y₂ k) : ℂ) • Matrix.vecMulVec (v k) (star (v k)) =
      ∑ k ∈ (Finset.univ.erase j).erase i,
        (Real.exp (y₁ k) : ℂ) • Matrix.vecMulVec (v k) (star (v k)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    dsimp [y₁, y₂]
    rw [splitCoord_symm_apply_ne i x₂ y' hki, splitCoord_symm_apply_ne i x₁ y' hki]
  change (Real.exp (y₂ i) : ℂ) • Matrix.vecMulVec (v i) (star (v i)) + _ =
    ((Real.exp (y₁ i) : ℂ) • Matrix.vecMulVec (v i) (star (v i)) + _) + _
  rw [hrest]
  have hy1 : y₁ i = x₁ := splitCoord_symm_apply_self i x₁ y'
  have hy2 : y₂ i = x₂ := splitCoord_symm_apply_self i x₂ y'
  rw [hy1, hy2]
  have hsm : (Real.exp x₂ : ℂ) • Matrix.vecMulVec (v i) (star (v i)) =
      (Real.exp x₁ : ℂ) • Matrix.vecMulVec (v i) (star (v i)) +
      ((Real.exp x₂ - Real.exp x₁ : ℝ) : ℂ) • Matrix.vecMulVec (v i) (star (v i)) := by
    rw [← add_smul, ← Complex.ofReal_add, add_sub_cancel]
  rw [hsm]; abel

lemma m_cond_monotone_coord (v : I → E → ℂ) (p : I → ℝ) {i j : I} (hij : i ≠ j)
    (hvi : v i ≠ 0) (hvj : v j ≠ 0) (y' : {k : I // k ≠ i} → ℝ) :
    Monotone (fun x : ℝ => m_cond v p j ((splitCoord i).symm (x, y'))) := by
  intro x₁ x₂ hle
  unfold m_cond
  apply sub_le_sub_left
  apply Real.log_le_log (b_cond_pos v j hvj _)
  let y₁ := (splitCoord i).symm (x₁, y')
  let y₂ := (splitCoord i).symm (x₂, y')
  have hTdiff := T_omit_coord_diff v hij y' x₁ x₂
  have hc : 0 ≤ Real.exp x₂ - Real.exp x₁ := sub_nonneg.mpr (Real.exp_le_exp.mpr hle)
  have hsm := sherman_morrison_quad (T_omit_posDef v j y₁) (v i) (v j) hc
  change b_cond v j y₂ ≤ b_cond v j y₁
  unfold b_cond
  rw [hTdiff]
  have hden_pos : 0 < 1 + (Real.exp x₂ - Real.exp x₁) *
      (herm (v i) ((T_omit v j y₁)⁻¹ *ᵥ v i)).re := by
    have := (posDef_inv_quad_pos (T_omit_posDef v j y₁) hvi).le
    positivity
  have hdiff_nn : 0 ≤ (Real.exp x₂ - Real.exp x₁) *
      ‖herm (v i) ((T_omit v j y₁)⁻¹ *ᵥ v j)‖ ^ 2 /
        (1 + (Real.exp x₂ - Real.exp x₁) * (herm (v i) ((T_omit v j y₁)⁻¹ *ᵥ v i)).re) :=
    div_nonneg (mul_nonneg hc (sq_nonneg _)) hden_pos.le
  linarith [hsm]

lemma m_cond_strict_on_box {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ a b, M a b = ∑ x, star (v a x) * v b x) (hd : PositiveDiag M)
    (p : I → ℝ) {i j : I} (hij : i ≠ j) (hMij : M i j ≠ 0) :
    ∃ r₀ : ℝ, ∃ ε > 0,
      ∀ y' : {k : I // k ≠ i} → ℝ, (∀ k, |y' k - (-r₀)| < ε) →
      ∀ x₁ x₂ : ℝ, |x₁ - (-r₀)| < ε → |x₂ - (-r₀)| < ε → x₁ < x₂ →
        m_cond v p j ((splitCoord i).symm (x₁, y')) <
        m_cond v p j ((splitCoord i).symm (x₂, y')) := by
  have hvi : v i ≠ 0 := by
    intro h0; have hM := hd i; rw [hv i i] at hM; simp [h0] at hM
  have hvj : v j ≠ 0 := by
    intro h0; have hM := hd j; rw [hv j j] at hM; simp [h0] at hM
  have hT_lim : Tendsto (fun r : ℝ => T_omit v j (fun _ => -r)) atTop (𝓝 (1 : Matrix E E ℂ)) := by
    have hsum : Tendsto (fun r : ℝ => ∑ k ∈ Finset.univ.erase j,
        (Real.exp (-r) : ℂ) • Matrix.vecMulVec (v k) (star (v k))) atTop (𝓝 0) := by
      have h0 : (0 : Matrix E E ℂ) = ∑ k ∈ Finset.univ.erase j, (0 : Matrix E E ℂ) := by simp
      rw [h0]
      refine tendsto_finsetSum _ fun k _ => ?_
      have hexp : Tendsto (fun r : ℝ => (Real.exp (-r) : ℂ)) atTop (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto 0).comp
          (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
      simpa using hexp.smul_const (Matrix.vecMulVec (v k) (star (v k)))
    simpa [T_omit] using tendsto_const_nhds.add hsum
  have hinv_cont_1 : ContinuousAt (fun A : Matrix E E ℂ => A⁻¹) (1 : Matrix E E ℂ) :=
    matrix_inv_continuousAt (by simp)
  have hinv_lim : Tendsto (fun r : ℝ => (T_omit v j (fun _ => -r))⁻¹) atTop (𝓝 (1 : Matrix E E ℂ)) := by
    have h := hinv_cont_1.tendsto.comp hT_lim
    rw [inv_one] at h
    exact h
  have hφ_cont : Continuous (fun y : I → ℝ => herm (v i) ((T_omit v j y)⁻¹ *ᵥ v j)) := by
    have hinv : Continuous (fun y : I → ℝ => (T_omit v j y)⁻¹) :=
      matrix_inv_continuousOn_posDef.comp_continuous (T_omit_continuous v j) (T_omit_posDef v j)
    have hmv : Continuous (fun y : I → ℝ => (T_omit v j y)⁻¹ *ᵥ v j) :=
      continuous_pi fun k => continuous_finsetSum _ fun l _ =>
        ((continuous_apply l).comp ((continuous_apply k).comp hinv)).mul continuous_const
    unfold herm
    exact continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_apply k).comp hmv)
  have hφ_lim : Tendsto (fun r : ℝ => herm (v i) ((T_omit v j (fun _ => -r))⁻¹ *ᵥ v j))
      atTop (𝓝 (M i j)) := by
    have hmv_cont : Continuous (fun A : Matrix E E ℂ => herm (v i) (A *ᵥ v j)) := by
      unfold herm
      refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
      refine continuous_finsetSum _ fun l _ => ?_
      exact ((continuous_apply l).comp (continuous_apply k : Continuous fun B : Matrix E E ℂ => B k)).mul
        continuous_const
    have h := (hmv_cont.tendsto 1).comp hinv_lim
    have h1 : herm (v i) ((1 : Matrix E E ℂ) *ᵥ v j) = M i j := by
      rw [Matrix.one_mulVec, hv i j]; rfl
    rw [h1] at h
    exact h
  have hne_ev : ∀ᶠ r : ℝ in atTop, herm (v i) ((T_omit v j (fun _ => -r))⁻¹ *ᵥ v j) ≠ 0 :=
    hφ_lim.eventually_ne hMij
  obtain ⟨r₀, hr₀⟩ := hne_ev.exists
  have hopen : IsOpen {y : I → ℝ | herm (v i) ((T_omit v j y)⁻¹ *ᵥ v j) ≠ 0} :=
    isOpen_ne.preimage hφ_cont
  have hmem : (fun _ : I => -r₀) ∈ {y : I → ℝ | herm (v i) ((T_omit v j y)⁻¹ *ᵥ v j) ≠ 0} := hr₀
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨ε, hε, hball⟩ := hopen _ hmem
  refine ⟨r₀, ε, hε, fun y' hy' x₁ x₂ hx₁ hx₂ hlt => ?_⟩
  let y₁ := (splitCoord i).symm (x₁, y')
  let y₂ := (splitCoord i).symm (x₂, y')
  have hy₁_in : y₁ ∈ Metric.ball (fun _ : I => -r₀) ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro k
    rw [Real.dist_eq]
    by_cases hki : k = i
    · subst hki; dsimp [y₁]; rwa [splitCoord_symm_apply_self]
    · dsimp [y₁]; rw [splitCoord_symm_apply_ne i x₁ y' hki]; exact hy' ⟨k, hki⟩
  have hne : herm (v i) ((T_omit v j y₁)⁻¹ *ᵥ v j) ≠ 0 := hball hy₁_in
  unfold m_cond
  apply sub_lt_sub_left
  apply Real.log_lt_log (b_cond_pos v j hvj _)
  have hTdiff := T_omit_coord_diff v hij y' x₁ x₂
  have hc : 0 < Real.exp x₂ - Real.exp x₁ := sub_pos.mpr (Real.exp_lt_exp.mpr hlt)
  have hsm := sherman_morrison_quad (T_omit_posDef v j y₁) (v i) (v j) hc.le
  change b_cond v j y₂ < b_cond v j y₁
  unfold b_cond
  rw [hTdiff]
  have hden_pos : 0 < 1 + (Real.exp x₂ - Real.exp x₁) *
      (herm (v i) ((T_omit v j y₁)⁻¹ *ᵥ v i)).re := by
    have := (posDef_inv_quad_pos (T_omit_posDef v j y₁) hvi).le
    positivity
  have hdiff_pos : 0 < (Real.exp x₂ - Real.exp x₁) *
      ‖herm (v i) ((T_omit v j y₁)⁻¹ *ᵥ v j)‖ ^ 2 /
        (1 + (Real.exp x₂ - Real.exp x₁) * (herm (v i) ((T_omit v j y₁)⁻¹ *ᵥ v i)).re) :=
    div_pos (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hne))) hden_pos
  linarith [hsm]

/-- Two-copy covariance identity on `ℝ` for a positive integrable density `ρ`. -/
lemma two_copy_cov_identity {ρ φ : ℝ → ℝ}
    (hρ_pos : ∀ x, 0 < ρ x)
    (hρ_int : Integrable ρ)
    (hxρ_int : Integrable (fun x => x * ρ x))
    (hφρ_int : Integrable (fun x => φ x * ρ x))
    (hxφρ_int : Integrable (fun x => x * φ x * ρ x))
    (hφ_mono : Monotone φ) :
    let Z := ∫ x, ρ x
    let μ := (∫ x, x * ρ x) / Z
    (∫ x, (x - μ) * φ x * ρ x) =
      (1 / (2 * Z)) * ∫ p : ℝ × ℝ, (p.1 - p.2) * (φ p.1 - φ p.2) * (ρ p.1 * ρ p.2) ∧
    0 ≤ ∫ x, (x - μ) * φ x * ρ x := by
  intro Z μ
  have hZpos : 0 < Z := by
    have hsup : Function.support ρ = Set.univ := by
      ext x; simp [(hρ_pos x).ne']
    exact (integral_pos_iff_support_of_nonneg (fun x => (hρ_pos x).le) hρ_int).mpr
      (by rw [hsup]; simp)
  have hZne : Z ≠ 0 := hZpos.ne'
  have hint_prod1 : Integrable (fun p : ℝ × ℝ => (p.1 * φ p.1 * ρ p.1) * ρ p.2) :=
    hxφρ_int.mul_prod hρ_int
  have hint_prod2 : Integrable (fun p : ℝ × ℝ => (p.2 * ρ p.2) * (φ p.1 * ρ p.1)) :=
    (hφρ_int.mul_prod hxρ_int).congr (Eventually.of_forall fun p => by ring)
  have hint_prod3 : Integrable (fun p : ℝ × ℝ => (p.1 * ρ p.1) * (φ p.2 * ρ p.2)) :=
    hxρ_int.mul_prod hφρ_int
  have hint_prod4 : Integrable (fun p : ℝ × ℝ => ρ p.1 * (p.2 * φ p.2 * ρ p.2)) :=
    hρ_int.mul_prod hxφρ_int
  have hint_12 : Integrable (fun p : ℝ × ℝ =>
      (p.1 * φ p.1 * ρ p.1) * ρ p.2 - (p.2 * ρ p.2) * (φ p.1 * ρ p.1)) :=
    hint_prod1.sub hint_prod2
  have hint_123 : Integrable (fun p : ℝ × ℝ =>
      ((p.1 * φ p.1 * ρ p.1) * ρ p.2 - (p.2 * ρ p.2) * (φ p.1 * ρ p.1)) -
        (p.1 * ρ p.1) * (φ p.2 * ρ p.2)) :=
    hint_12.sub hint_prod3
  have hexp : (fun p : ℝ × ℝ => (p.1 - p.2) * (φ p.1 - φ p.2) * (ρ p.1 * ρ p.2)) =
      fun p : ℝ × ℝ =>
        (((p.1 * φ p.1 * ρ p.1) * ρ p.2 - (p.2 * ρ p.2) * (φ p.1 * ρ p.1)) -
          (p.1 * ρ p.1) * (φ p.2 * ρ p.2)) + ρ p.1 * (p.2 * φ p.2 * ρ p.2) := by
    funext p; ring
  have hI1 : (∫ p : ℝ × ℝ, (p.1 * φ p.1 * ρ p.1) * ρ p.2) = (∫ x, x * φ x * ρ x) * Z :=
    integral_prod_mul (fun x => x * φ x * ρ x) ρ
  have hI2 : (∫ p : ℝ × ℝ, (p.2 * ρ p.2) * (φ p.1 * ρ p.1)) = (∫ x, φ x * ρ x) * (∫ x, x * ρ x) := by
    have : (fun p : ℝ × ℝ => (p.2 * ρ p.2) * (φ p.1 * ρ p.1)) =
        fun p : ℝ × ℝ => (φ p.1 * ρ p.1) * (p.2 * ρ p.2) := by funext p; ring
    rw [this]; exact integral_prod_mul (fun x => φ x * ρ x) (fun x => x * ρ x)
  have hI3 : (∫ p : ℝ × ℝ, (p.1 * ρ p.1) * (φ p.2 * ρ p.2)) = (∫ x, x * ρ x) * (∫ x, φ x * ρ x) :=
    integral_prod_mul (fun x => x * ρ x) (fun x => φ x * ρ x)
  have hI4 : (∫ p : ℝ × ℝ, ρ p.1 * (p.2 * φ p.2 * ρ p.2)) = Z * (∫ x, x * φ x * ρ x) :=
    integral_prod_mul ρ (fun x => x * φ x * ρ x)
  have hdouble : (∫ p : ℝ × ℝ, (p.1 - p.2) * (φ p.1 - φ p.2) * (ρ p.1 * ρ p.2)) =
      2 * (Z * (∫ x, x * φ x * ρ x) - (∫ x, x * ρ x) * (∫ x, φ x * ρ x)) := by
    rw [hexp, integral_add hint_123 hint_prod4, integral_sub hint_12 hint_prod3,
      integral_sub hint_prod1 hint_prod2, hI1, hI2, hI3, hI4]
    ring
  have hlhs : (∫ x, (x - μ) * φ x * ρ x) = (∫ x, x * φ x * ρ x) - μ * (∫ x, φ x * ρ x) := by
    have hfun : (fun x : ℝ => (x - μ) * φ x * ρ x) =
        fun x : ℝ => x * φ x * ρ x - μ * (φ x * ρ x) := by funext x; ring
    rw [hfun, integral_sub hxφρ_int (hφρ_int.const_mul μ), integral_const_mul]
  have heq : (∫ x, (x - μ) * φ x * ρ x) =
      (1 / (2 * Z)) * ∫ p : ℝ × ℝ, (p.1 - p.2) * (φ p.1 - φ p.2) * (ρ p.1 * ρ p.2) := by
    rw [hlhs, hdouble]
    dsimp [μ]
    field_simp [hZne]
  have hnn : 0 ≤ ∫ p : ℝ × ℝ, (p.1 - p.2) * (φ p.1 - φ p.2) * (ρ p.1 * ρ p.2) := by
    refine integral_nonneg fun p => mul_nonneg ?_ (mul_nonneg (hρ_pos p.1).le (hρ_pos p.2).le)
    rcases le_total p.1 p.2 with h12 | h21
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h12) (sub_nonpos.mpr (hφ_mono h12))
    · exact mul_nonneg (sub_nonneg.mpr h21) (sub_nonneg.mpr (hφ_mono h21))
  exact ⟨heq, heq ▸ mul_nonneg (by positivity) hnn⟩

lemma integral_g_cond_mul_m_cond [Nonempty I] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ a b, M a b = ∑ x, star (v a x) * v b x) (hd : PositiveDiag M)
    {p : I → ℝ} (hp : rankDomain v p) {i j : I} (hij : i ≠ j) :
    0 ≤ (∫ y : I → ℝ, g_cond v p i y * m_cond v p j y * detWeight v p y) ∧
    (M i j ≠ 0 → 0 < ∫ y : I → ℝ, g_cond v p i y * m_cond v p j y * detWeight v p y) := by
  have hvi : v i ≠ 0 := by
    intro h0; have hM := hd i; rw [hv i i] at hM; simp [h0] at hM
  have hvj : v j ≠ 0 := by
    intro h0; have hM := hd j; rw [hv j j] at hM; simp [h0] at hM
  have hp0 : 0 < p i := hp.1 i
  have hp1 : p i < 1 := rankDomain_lt_one v hv hd hp i
  obtain ⟨Cg, _, hgB⟩ := g_cond_linear_bound v p i hvi
  obtain ⟨Cm, hCm, hmB⟩ := m_cond_linear_bound v p j hvj
  have hint_gm : Integrable (fun y : I → ℝ => g_cond v p i y * m_cond v p j y * detWeight v p y) := by
    refine detWeight_poly_integrable v hp 2
      (((g_cond_continuous v p i hvi).mul (m_cond_continuous v p j hvj)).aestronglyMeasurable)
      (Cg * Cm) fun y => ?_
    rw [abs_mul]
    calc |g_cond v p i y| * |m_cond v p j y|
        ≤ (Cg * (1 + ∑ k, |y k|)) * (Cm * (1 + ∑ k, |y k|)) :=
          mul_le_mul (hgB y) (hmB y) (abs_nonneg _) (by positivity)
      _ = (Cg * Cm) * (1 + ∑ k, |y k|) ^ 2 := by ring
  let slice : ({k : I // k ≠ i} → ℝ) → ℝ := fun y' =>
    ∫ x : ℝ, g_cond v p i ((splitCoord i).symm (x, y')) *
      m_cond v p j ((splitCoord i).symm (x, y')) *
      detWeight v p ((splitCoord i).symm (x, y'))
  have hmp := (volume_preserving_splitCoord i).symm
  have hint_prod : Integrable (fun q : ℝ × ({k : I // k ≠ i} → ℝ) =>
      g_cond v p i ((splitCoord i).symm q) * m_cond v p j ((splitCoord i).symm q) *
        detWeight v p ((splitCoord i).symm q)) (volume.prod volume) :=
    (hmp.integrable_comp_emb (splitCoord i).symm.measurableEmbedding).mpr hint_gm
  have htotal : (∫ y : I → ℝ, g_cond v p i y * m_cond v p j y * detWeight v p y) =
      ∫ y' : {k : I // k ≠ i} → ℝ, slice y' := by
    rw [← hmp.integral_comp' (g := fun y : I → ℝ => g_cond v p i y * m_cond v p j y * detWeight v p y)]
    exact integral_prod_symm _ hint_prod
  rw [htotal]
  have hslice_id (y' : {k : I // k ≠ i} → ℝ) :
      let y₀ := (splitCoord i).symm (0, y')
      let b := b_cond v i y₀
      let c₀ := Real.exp (∑ k ∈ Finset.univ.erase i, p k * y₀ k) / ((T_omit v i y₀).det).re
      let ρ (x : ℝ) := Real.exp (p i * x) / (1 + b * Real.exp x)
      let φ (x : ℝ) := m_cond v p j ((splitCoord i).symm (x, y'))
      slice y' = (c₀ / (2 * ∫ x, ρ x)) *
        ∫ q : ℝ × ℝ, (q.1 - q.2) * (φ q.1 - φ q.2) * (ρ q.1 * ρ q.2) ∧
      0 ≤ slice y' := by
    intro y₀ b c₀ ρ φ
    have hb : 0 < b := b_cond_pos v i hvi y₀
    have hc₀ : 0 < c₀ := div_pos (Real.exp_pos _) (posDef_det_real_pos (T_omit_posDef v i y₀)).1
    have hρ_pos (x : ℝ) : 0 < ρ x := div_pos (Real.exp_pos _) (by positivity)
    have hρ_pow_int (k : ℕ) : Integrable (fun x : ℝ => |x| ^ k * ρ x) := by
      have hshift : Integrable (fun u : ℝ => |u - Real.log b| ^ k *
          (Real.exp (p i * u) / (1 + Real.exp u))) := by
        have hbd (u : ℝ) : |u - Real.log b| ^ k ≤
            2 ^ k * (|u| ^ k + |Real.log b| ^ k) := by
          have h1 : |u - Real.log b| ≤ |u| + |Real.log b| := abs_sub u (Real.log b)
          calc |u - Real.log b| ^ k ≤ (|u| + |Real.log b|) ^ k :=
                pow_le_pow_left₀ (abs_nonneg _) h1 k
            _ ≤ (2 * max |u| |Real.log b|) ^ k :=
                pow_le_pow_left₀ (by positivity)
                  (by linarith [le_max_left |u| |Real.log b|, le_max_right |u| |Real.log b|]) k
            _ = 2 ^ k * (max |u| |Real.log b|) ^ k := mul_pow _ _ _
            _ ≤ 2 ^ k * (|u| ^ k + |Real.log b| ^ k) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                rcases max_choice |u| |Real.log b| with h | h <;> rw [h] <;>
                  linarith [pow_nonneg (abs_nonneg u) k, pow_nonneg (abs_nonneg (Real.log b)) k]
        refine (((betaKernel_poly_integrable hp0 hp1 k).add
          ((betaKernel_poly_integrable hp0 hp1 0).const_mul (|Real.log b| ^ k))).const_mul (2 ^ k)).mono'
          ((Continuous.mul (by fun_prop)
            (Continuous.div (by fun_prop) (by fun_prop) (fun u => by positivity))).aestronglyMeasurable)
          (Eventually.of_forall fun u => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (betaKernel_pos (p i) u).le)]
        dsimp only [Pi.add_apply]
        simp only [pow_zero, one_mul]
        calc |u - Real.log b| ^ k * (Real.exp (p i * u) / (1 + Real.exp u))
            ≤ (2 ^ k * (|u| ^ k + |Real.log b| ^ k)) * (Real.exp (p i * u) / (1 + Real.exp u)) :=
              mul_le_mul_of_nonneg_right (hbd u) (betaKernel_pos (p i) u).le
          _ = 2 ^ k * (|u| ^ k * (Real.exp (p i * u) / (1 + Real.exp u)) +
                |Real.log b| ^ k * (Real.exp (p i * u) / (1 + Real.exp u))) := by ring
      have hcomp := (hshift.const_mul (b ^ (-p i))).comp_add_right (Real.log b)
      refine hcomp.congr (Eventually.of_forall fun x => ?_)
      simp only [add_sub_cancel_right]
      have hexp1 : Real.exp (p i * (x + Real.log b)) = b ^ (p i) * Real.exp (p i * x) := by
        rw [mul_add, Real.exp_add, Real.rpow_def_of_pos hb]; ring_nf
      have hexp2 : Real.exp (x + Real.log b) = b * Real.exp x := by
        rw [Real.exp_add, Real.exp_log hb]; ring
      dsimp [ρ]
      rw [hexp1, hexp2]
      have hmul_inv : b ^ (-p i) * b ^ (p i) = 1 := by
        rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
      calc b ^ (-p i) * (|x| ^ k * (b ^ (p i) * Real.exp (p i * x) / (1 + b * Real.exp x)))
          = (b ^ (-p i) * b ^ (p i)) * (|x| ^ k * (Real.exp (p i * x) / (1 + b * Real.exp x))) := by ring
        _ = |x| ^ k * (Real.exp (p i * x) / (1 + b * Real.exp x)) := by rw [hmul_inv, one_mul]
    have hρ_int : Integrable ρ := by simpa using hρ_pow_int 0
    have hxρ_int : Integrable (fun x => x * ρ x) := by
      refine (hρ_pow_int 1).mono'
        (Continuous.mul continuous_id (Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity))).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, pow_one, abs_of_pos (hρ_pos x)]
    have hφ_cont : Continuous φ :=
      (m_cond_continuous v p j hvj).comp ((splitCoord_symm_continuous i).comp
        (continuous_id.prodMk continuous_const))
    have hφ_lin : ∃ K > 0, ∀ x : ℝ, |φ x| ≤ K * (1 + |x|) := by
      let S' := ∑ k ∈ Finset.univ.erase i, |y₀ k|
      refine ⟨Cm * (1 + S'), by positivity, fun x => ?_⟩
      have h1 := hmB ((splitCoord i).symm (x, y'))
      have hsum : ∑ k, |(splitCoord i).symm (x, y') k| = |x| + S' := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), splitCoord_symm_apply_self]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        dsimp only [y₀]
        rw [splitCoord_symm_apply_ne i x y' hki, splitCoord_symm_apply_ne i 0 y' hki]
      rw [hsum] at h1
      have hS'nn : 0 ≤ S' := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hprod : 0 ≤ Cm * (S' * |x|) := mul_nonneg hCm.le (mul_nonneg hS'nn (abs_nonneg x))
      dsimp only [φ]
      linarith
    obtain ⟨K, _, hK⟩ := hφ_lin
    have hφρ_int : Integrable (fun x => φ x * ρ x) := by
      refine ((hρ_int.add (hρ_pow_int 1)).const_mul K).mono'
        (hφ_cont.mul (Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity))).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hρ_pos x)]
      dsimp only [Pi.add_apply]; rw [pow_one]
      calc |φ x| * ρ x ≤ (K * (1 + |x|)) * ρ x := mul_le_mul_of_nonneg_right (hK x) (hρ_pos x).le
        _ = K * (ρ x + |x| * ρ x) := by ring
    have hxφρ_int : Integrable (fun x => x * φ x * ρ x) := by
      refine (((hρ_pow_int 1).add (hρ_pow_int 2)).const_mul K).mono'
        (((continuous_id.mul hφ_cont).mul
          (Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity))).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hρ_pos x)]
      dsimp only [Pi.add_apply]
      calc |x| * |φ x| * ρ x ≤ |x| * (K * (1 + |x|)) * ρ x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK x) (abs_nonneg x)) (hρ_pos x).le
        _ = K * (|x| ^ 1 * ρ x + |x| ^ 2 * ρ x) := by ring
    have hφ_mono : Monotone φ := m_cond_monotone_coord v p hij hvi hvj y'
    have hcov := two_copy_cov_identity hρ_pos hρ_int hxρ_int hφρ_int hxφρ_int hφ_mono
    have hμ_eq : (∫ x, x * ρ x) / (∫ x, ρ x) = deriv logBeta (p i) - Real.log b := by
      have hz := integral_g_cond_slice_zero hp0 hp1 hb
      have hZ : 0 < ∫ x, ρ x := by
        have h0 := integral_shifted_beta (p := p i) hb (fun _ => (1 : ℝ))
        simp only [one_mul] at h0
        change 0 < ∫ x, Real.exp (p i * x) / (1 + b * Real.exp x)
        rw [h0]; exact mul_pos (Real.rpow_pos_of_pos hb _) (betaInt_pos hp0 hp1)
      have hsub : (fun x : ℝ => (x - (deriv logBeta (p i) - Real.log b)) * ρ x) =
          fun x : ℝ => x * ρ x - (deriv logBeta (p i) - Real.log b) * ρ x := by
        funext x; ring
      change (∫ x, (x - (deriv logBeta (p i) - Real.log b)) * ρ x) = 0 at hz
      rw [hsub, integral_sub hxρ_int (hρ_int.const_mul _), integral_const_mul, sub_eq_zero] at hz
      rw [hz, mul_div_cancel_right₀ _ hZ.ne']
    have hslice_eq : slice y' = c₀ * ∫ x, (x - (deriv logBeta (p i) - Real.log b)) * φ x * ρ x := by
      dsimp [slice]
      rw [← integral_const_mul]
      congr 1; funext x
      have hcongr : ∀ k, k ≠ i → (splitCoord i).symm (x, y') k = y₀ k := by
        intro k hki
        dsimp only [y₀]
        rw [splitCoord_symm_apply_ne i x y' hki, splitCoord_symm_apply_ne i 0 y' hki]
      rw [detWeight_split v p i x y']
      unfold g_cond m_cond
      rw [splitCoord_symm_apply_self, b_cond_congr v i hcongr]
      change (x - (deriv logBeta (p i) - Real.log b)) * φ x * (c₀ * ρ x) =
        c₀ * ((x - (deriv logBeta (p i) - Real.log b)) * φ x * ρ x)
      ring
    rw [hslice_eq, ← hμ_eq]
    constructor
    · rw [hcov.1]; ring
    · exact mul_nonneg hc₀.le hcov.2
  have hslice_int : Integrable slice := hint_prod.integral_prod_right
  constructor
  · exact integral_nonneg fun y' => (hslice_id y').2
  · intro hMij
    obtain ⟨r₀, ε, hε, hstrict⟩ := m_cond_strict_on_box v hv hd p hij hMij
    let B' : Set ({k : I // k ≠ i} → ℝ) := Set.univ.pi fun _ => Set.Ioo (-r₀ - ε) (-r₀ + ε)
    have hB'_pos : 0 < volume B' := by
      rw [volume_pi_pi, pos_iff_ne_zero]
      refine Finset.prod_ne_zero_iff.mpr fun _ _ => ?_
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hslice_pos_on : ∀ y' ∈ B', 0 < slice y' := by
      intro y' hy'
      have hy'_abs : ∀ k, |y' k - (-r₀)| < ε := by
        intro k
        have hk := hy' k (Set.mem_univ k)
        rw [abs_lt]; constructor <;> linarith [hk.1, hk.2]
      obtain ⟨hid, _⟩ := hslice_id y'
      rw [hid]
      let y₀ := (splitCoord i).symm (0, y')
      let b := b_cond v i y₀
      let c₀ := Real.exp (∑ k ∈ Finset.univ.erase i, p k * y₀ k) / ((T_omit v i y₀).det).re
      let ρ (x : ℝ) := Real.exp (p i * x) / (1 + b * Real.exp x)
      let φ (x : ℝ) := m_cond v p j ((splitCoord i).symm (x, y'))
      have hb : 0 < b := b_cond_pos v i hvi y₀
      have hc₀ : 0 < c₀ := div_pos (Real.exp_pos _) (posDef_det_real_pos (T_omit_posDef v i y₀)).1
      have hZpos : 0 < ∫ x, ρ x := by
        have h0 := integral_shifted_beta (p := p i) hb (fun _ => (1 : ℝ))
        simp only [one_mul] at h0
        change 0 < ∫ x, Real.exp (p i * x) / (1 + b * Real.exp x)
        rw [h0]; exact mul_pos (Real.rpow_pos_of_pos hb _) (betaInt_pos hp0 hp1)
      apply mul_pos (div_pos hc₀ (by positivity))
      have hφ_cont : Continuous φ :=
        (m_cond_continuous v p j hvj).comp ((splitCoord_symm_continuous i).comp
          (continuous_id.prodMk continuous_const))
      have hρ_cont : Continuous ρ :=
        Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)
      have hF_cont : Continuous (fun q : ℝ × ℝ => (q.1 - q.2) * (φ q.1 - φ q.2) * (ρ q.1 * ρ q.2)) :=
        ((continuous_fst.sub continuous_snd).mul
          ((hφ_cont.comp continuous_fst).sub (hφ_cont.comp continuous_snd))).mul
          ((hρ_cont.comp continuous_fst).mul (hρ_cont.comp continuous_snd))
      have hF_nn : ∀ q : ℝ × ℝ, 0 ≤ (q.1 - q.2) * (φ q.1 - φ q.2) * (ρ q.1 * ρ q.2) := by
        intro q
        have hmono := m_cond_monotone_coord v p hij hvi hvj y'
        have hρ1 : 0 < ρ q.1 := div_pos (Real.exp_pos _) (by positivity)
        have hρ2 : 0 < ρ q.2 := div_pos (Real.exp_pos _) (by positivity)
        refine mul_nonneg ?_ (mul_nonneg hρ1.le hρ2.le)
        rcases le_total q.1 q.2 with h12 | h21
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h12) (sub_nonpos.mpr (hmono h12))
        · exact mul_nonneg (sub_nonneg.mpr h21) (sub_nonneg.mpr (hmono h21))
      have hF_int : Integrable (fun q : ℝ × ℝ => (q.1 - q.2) * (φ q.1 - φ q.2) * (ρ q.1 * ρ q.2)) := by
        have hρ_pow_int (k : ℕ) : Integrable (fun x : ℝ => |x| ^ k * ρ x) := by
          have hshift : Integrable (fun u : ℝ => |u - Real.log b| ^ k *
              (Real.exp (p i * u) / (1 + Real.exp u))) := by
            have hbd (u : ℝ) : |u - Real.log b| ^ k ≤ 2 ^ k * (|u| ^ k + |Real.log b| ^ k) := by
              calc |u - Real.log b| ^ k ≤ (|u| + |Real.log b|) ^ k :=
                    pow_le_pow_left₀ (abs_nonneg _) (abs_sub u (Real.log b)) k
                _ ≤ (2 * max |u| |Real.log b|) ^ k :=
                    pow_le_pow_left₀ (by positivity)
                      (by linarith [le_max_left |u| |Real.log b|, le_max_right |u| |Real.log b|]) k
                _ = 2 ^ k * (max |u| |Real.log b|) ^ k := mul_pow _ _ _
                _ ≤ 2 ^ k * (|u| ^ k + |Real.log b| ^ k) := by
                    apply mul_le_mul_of_nonneg_left _ (by positivity)
                    rcases max_choice |u| |Real.log b| with h | h <;> rw [h] <;>
                      linarith [pow_nonneg (abs_nonneg u) k, pow_nonneg (abs_nonneg (Real.log b)) k]
            refine (((betaKernel_poly_integrable hp0 hp1 k).add
              ((betaKernel_poly_integrable hp0 hp1 0).const_mul (|Real.log b| ^ k))).const_mul (2 ^ k)).mono'
              ((Continuous.mul (by fun_prop)
                (Continuous.div (by fun_prop) (by fun_prop) (fun u => by positivity))).aestronglyMeasurable)
              (Eventually.of_forall fun u => ?_)
            rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (betaKernel_pos (p i) u).le)]
            dsimp only [Pi.add_apply]
            simp only [pow_zero, one_mul]
            calc |u - Real.log b| ^ k * (Real.exp (p i * u) / (1 + Real.exp u))
                ≤ (2 ^ k * (|u| ^ k + |Real.log b| ^ k)) * (Real.exp (p i * u) / (1 + Real.exp u)) :=
                  mul_le_mul_of_nonneg_right (hbd u) (betaKernel_pos (p i) u).le
              _ = 2 ^ k * (|u| ^ k * (Real.exp (p i * u) / (1 + Real.exp u)) +
                    |Real.log b| ^ k * (Real.exp (p i * u) / (1 + Real.exp u))) := by ring
          have hcomp := (hshift.const_mul (b ^ (-p i))).comp_add_right (Real.log b)
          refine hcomp.congr (Eventually.of_forall fun x => ?_)
          simp only [add_sub_cancel_right]
          have hexp1 : Real.exp (p i * (x + Real.log b)) = b ^ (p i) * Real.exp (p i * x) := by
            rw [mul_add, Real.exp_add, Real.rpow_def_of_pos hb]; ring_nf
          have hexp2 : Real.exp (x + Real.log b) = b * Real.exp x := by
            rw [Real.exp_add, Real.exp_log hb]; ring
          dsimp [ρ]; rw [hexp1, hexp2]
          have hmul_inv : b ^ (-p i) * b ^ (p i) = 1 := by
            rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
          calc b ^ (-p i) * (|x| ^ k * (b ^ (p i) * Real.exp (p i * x) / (1 + b * Real.exp x)))
              = (b ^ (-p i) * b ^ (p i)) * (|x| ^ k * (Real.exp (p i * x) / (1 + b * Real.exp x))) := by ring
            _ = |x| ^ k * (Real.exp (p i * x) / (1 + b * Real.exp x)) := by rw [hmul_inv, one_mul]
        have hρ_int : Integrable ρ := by simpa using hρ_pow_int 0
        have hxρ_int : Integrable (fun x => x * ρ x) := by
          refine (hρ_pow_int 1).mono' (continuous_id.mul hρ_cont).aestronglyMeasurable
            (Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_mul, pow_one, abs_of_pos (div_pos (Real.exp_pos _) (by positivity))]
        have hφ_lin : ∃ K > 0, ∀ x : ℝ, |φ x| ≤ K * (1 + |x|) := by
          let S' := ∑ k ∈ Finset.univ.erase i, |y₀ k|
          refine ⟨Cm * (1 + S'), by positivity, fun x => ?_⟩
          have h1 := hmB ((splitCoord i).symm (x, y'))
          have hsum : ∑ k, |(splitCoord i).symm (x, y') k| = |x| + S' := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), splitCoord_symm_apply_self]
            congr 1; refine Finset.sum_congr rfl fun k hk => ?_
            have hki : k ≠ i := (Finset.mem_erase.mp hk).1
            dsimp only [y₀]
            rw [splitCoord_symm_apply_ne i x y' hki, splitCoord_symm_apply_ne i 0 y' hki]
          rw [hsum] at h1
          have hS'nn : 0 ≤ S' := Finset.sum_nonneg fun _ _ => abs_nonneg _
          have hprod : 0 ≤ Cm * (S' * |x|) := mul_nonneg hCm.le (mul_nonneg hS'nn (abs_nonneg x))
          dsimp only [φ]
          linarith
        obtain ⟨K, _, hK⟩ := hφ_lin
        have hφρ_int : Integrable (fun x => φ x * ρ x) := by
          refine ((hρ_int.add (hρ_pow_int 1)).const_mul K).mono' (hφ_cont.mul hρ_cont).aestronglyMeasurable
            (Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (Real.exp_pos _) (by positivity))]
          dsimp only [Pi.add_apply]; rw [pow_one]
          calc |φ x| * ρ x ≤ (K * (1 + |x|)) * ρ x :=
                mul_le_mul_of_nonneg_right (hK x) (div_pos (Real.exp_pos _) (by positivity)).le
            _ = K * (ρ x + |x| * ρ x) := by ring
        have hxφρ_int : Integrable (fun x => x * φ x * ρ x) := by
          refine (((hρ_pow_int 1).add (hρ_pow_int 2)).const_mul K).mono'
            ((continuous_id.mul hφ_cont).mul hρ_cont).aestronglyMeasurable
            (Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (div_pos (Real.exp_pos _) (by positivity))]
          dsimp only [Pi.add_apply]
          calc |x| * |φ x| * ρ x ≤ |x| * (K * (1 + |x|)) * ρ x :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK x) (abs_nonneg x))
                  (div_pos (Real.exp_pos _) (by positivity)).le
            _ = K * (|x| ^ 1 * ρ x + |x| ^ 2 * ρ x) := by ring
        have hexp : (fun q : ℝ × ℝ => (q.1 - q.2) * (φ q.1 - φ q.2) * (ρ q.1 * ρ q.2)) =
            fun q : ℝ × ℝ =>
              (((q.1 * φ q.1 * ρ q.1) * ρ q.2 - (φ q.1 * ρ q.1) * (q.2 * ρ q.2)) -
                (q.1 * ρ q.1) * (φ q.2 * ρ q.2)) + ρ q.1 * (q.2 * φ q.2 * ρ q.2) := by
          funext q; ring
        rw [hexp]
        exact (((hxφρ_int.mul_prod hρ_int).sub (hφρ_int.mul_prod hxρ_int)).sub
          (hxρ_int.mul_prod hφρ_int)).add (hρ_int.mul_prod hxφρ_int)
      let x₁ := -r₀ - ε / 2
      let x₂ := -r₀ + ε / 2
      have hx₁ : |x₁ - (-r₀)| < ε := by
        dsimp [x₁]; rw [show -r₀ - ε / 2 - -r₀ = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]; linarith
      have hx₂ : |x₂ - (-r₀)| < ε := by
        dsimp [x₂]; rw [show -r₀ + ε / 2 - -r₀ = ε / 2 by ring, abs_of_pos (half_pos hε)]; linarith
      have hlt : x₁ < x₂ := by dsimp [x₁, x₂]; linarith
      have hφ_lt : φ x₁ < φ x₂ := hstrict y' hy'_abs x₁ x₂ hx₁ hx₂ hlt
      have hnz : (x₁ - x₂) * (φ x₁ - φ x₂) * (ρ x₁ * ρ x₂) ≠ 0 := by
        have h1 : x₁ - x₂ < 0 := sub_neg.mpr hlt
        have h2 : φ x₁ - φ x₂ < 0 := sub_neg.mpr hφ_lt
        have h3 : 0 < ρ x₁ * ρ x₂ := mul_pos (div_pos (Real.exp_pos _) (by positivity))
          (div_pos (Real.exp_pos _) (by positivity))
        exact (mul_pos (mul_pos_of_neg_of_neg h1 h2) h3).ne'
      exact integral_pos_of_integrable_nonneg_nonzero hF_cont hF_int hF_nn (x := (x₁, x₂)) hnz
    have hsup : B' ⊆ Function.support slice := fun y' hy' => (hslice_pos_on y' hy').ne'
    exact (integral_pos_iff_support_of_nonneg (fun y' => (hslice_id y').2) hslice_int).mpr
      (lt_of_lt_of_le hB'_pos (measure_mono hsup))

end ShermanMorrisonCovariance

section ConditionalCenteringTheorem

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]

/-- Proposition 8.1 (`prop:conditional`): At every positive `p` in the open rank domain,
the second directional derivative of `calL` in any direction `h ≥ 0` is nonnegative, and
strictly positive when `h > 0` and `M` is nondiagonal. -/
theorem conditional_centering [Nonempty I] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {p : I → ℝ} (hp : rankDomain v p) {h : I → ℝ} (hh : ∀ i, 0 ≤ h i) :
    0 ≤ iteratedDeriv 2 (fun t : ℝ => calL v (fun i => p i + t * h i)) 0 ∧
    ((∀ i, 0 < h i) → ¬Diag M →
      0 < iteratedDeriv 2 (fun t : ℝ => calL v (fun i => p i + t * h i)) 0) := by
  have hvi (i : I) : v i ≠ 0 := by
    intro h0; have hM := hd i; rw [hv i i] at hM; simp [h0] at hM
  have hZpos : 0 < detZ v p := detZ_pos_of_rankDomain v hp
  rw [iteratedDeriv_two_calL_line v hv hd hp h]
  set μ := (∫ y : I → ℝ, (∑ i, h i * y i) * detWeight v p y) / detZ v p
  have hint_m (i : I) : Integrable (fun y : I → ℝ => m_cond v p i y * detWeight v p y) := by
    obtain ⟨C, _, hB⟩ := m_cond_linear_bound v p i (hvi i)
    exact detWeight_poly_integrable v hp 1 (m_cond_continuous v p i (hvi i)).aestronglyMeasurable
      C (fun y => by simpa only [pow_one] using hB y)
  have hint_g (i : I) : Integrable (fun y : I → ℝ => g_cond v p i y * detWeight v p y) := by
    obtain ⟨C, _, hB⟩ := g_cond_linear_bound v p i (hvi i)
    exact detWeight_poly_integrable v hp 1 (g_cond_continuous v p i (hvi i)).aestronglyMeasurable
      C (fun y => by simpa only [pow_one] using hB y)
  have hint_gg (i j : I) :
      Integrable (fun y : I → ℝ => g_cond v p i y * g_cond v p j y * detWeight v p y) := by
    obtain ⟨Ci, _, hBi⟩ := g_cond_linear_bound v p i (hvi i)
    obtain ⟨Cj, _, hBj⟩ := g_cond_linear_bound v p j (hvi j)
    refine detWeight_poly_integrable v hp 2
      ((g_cond_continuous v p i (hvi i)).mul (g_cond_continuous v p j (hvi j))).aestronglyMeasurable
      (Ci * Cj) fun y => ?_
    rw [abs_mul]
    calc |g_cond v p i y| * |g_cond v p j y|
        ≤ (Ci * (1 + ∑ k, |y k|)) * (Cj * (1 + ∑ k, |y k|)) :=
          mul_le_mul (hBi y) (hBj y) (abs_nonneg _) (by positivity)
      _ = (Ci * Cj) * (1 + ∑ k, |y k|) ^ 2 := by ring
  have hint_gm (i j : I) :
      Integrable (fun y : I → ℝ => g_cond v p i y * m_cond v p j y * detWeight v p y) := by
    obtain ⟨Ci, _, hBi⟩ := g_cond_linear_bound v p i (hvi i)
    obtain ⟨Cj, _, hBj⟩ := m_cond_linear_bound v p j (hvi j)
    refine detWeight_poly_integrable v hp 2
      ((g_cond_continuous v p i (hvi i)).mul (m_cond_continuous v p j (hvi j))).aestronglyMeasurable
      (Ci * Cj) fun y => ?_
    rw [abs_mul]
    calc |g_cond v p i y| * |m_cond v p j y|
        ≤ (Ci * (1 + ∑ k, |y k|)) * (Cj * (1 + ∑ k, |y k|)) :=
          mul_le_mul (hBi y) (hBj y) (abs_nonneg _) (by positivity)
      _ = (Ci * Cj) * (1 + ∑ k, |y k|) ^ 2 := by ring
  have hint_mm (i j : I) :
      Integrable (fun y : I → ℝ => m_cond v p i y * m_cond v p j y * detWeight v p y) := by
    obtain ⟨Ci, _, hBi⟩ := m_cond_linear_bound v p i (hvi i)
    obtain ⟨Cj, _, hBj⟩ := m_cond_linear_bound v p j (hvi j)
    refine detWeight_poly_integrable v hp 2
      ((m_cond_continuous v p i (hvi i)).mul (m_cond_continuous v p j (hvi j))).aestronglyMeasurable
      (Ci * Cj) fun y => ?_
    rw [abs_mul]
    calc |m_cond v p i y| * |m_cond v p j y|
        ≤ (Ci * (1 + ∑ k, |y k|)) * (Cj * (1 + ∑ k, |y k|)) :=
          mul_le_mul (hBi y) (hBj y) (abs_nonneg _) (by positivity)
      _ = (Ci * Cj) * (1 + ∑ k, |y k|) ^ 2 := by ring
  have hint_gy (i j : I) :
      Integrable (fun y : I → ℝ => g_cond v p i y * y j * detWeight v p y) := by
    obtain ⟨Ci, _, hBi⟩ := g_cond_linear_bound v p i (hvi i)
    refine detWeight_poly_integrable v hp 2
      ((g_cond_continuous v p i (hvi i)).mul (continuous_apply j)).aestronglyMeasurable
      Ci fun y => ?_
    rw [abs_mul]
    have hyj : |y j| ≤ 1 + ∑ k, |y k| :=
      le_trans (Finset.single_le_sum (fun k _ => abs_nonneg (y k)) (Finset.mem_univ j)) (by linarith)
    calc |g_cond v p i y| * |y j| ≤ (Ci * (1 + ∑ k, |y k|)) * (1 + ∑ k, |y k|) :=
          mul_le_mul (hBi y) hyj (abs_nonneg _) (by positivity)
      _ = Ci * (1 + ∑ k, |y k|) ^ 2 := by ring
  have hEg_zero (i : I) : (∫ y : I → ℝ, g_cond v p i y * detWeight v p y) = 0 := by
    have h1 := integral_g_cond_mul_indep v hv hd hp i (F := fun _ => (1 : ℝ))
      (fun _ _ _ => rfl) (by simpa using hint_g i)
    simpa using h1
  have hEgm_diag (i : I) : (∫ y : I → ℝ, g_cond v p i y * m_cond v p i y * detWeight v p y) = 0 :=
    integral_g_cond_mul_indep v hv hd hp i (F := m_cond v p i)
      (fun _ _ h => m_cond_congr v p i h) (hint_gm i i)
  have hEgy_ne {i j : I} (hij : i ≠ j) :
      (∫ y : I → ℝ, g_cond v p i y * y j * detWeight v p y) = 0 :=
    integral_g_cond_mul_indep v hv hd hp i (F := fun y => y j)
      (fun _ _ h => h j hij.symm) (hint_gy i j)
  have hEgg_ne {i j : I} (hij : i ≠ j) :
      (∫ y : I → ℝ, g_cond v p i y * g_cond v p j y * detWeight v p y) =
        -(∫ y : I → ℝ, g_cond v p i y * m_cond v p j y * detWeight v p y) := by
    have hfun : (fun y : I → ℝ => g_cond v p i y * g_cond v p j y * detWeight v p y) =
        fun y : I → ℝ => g_cond v p i y * y j * detWeight v p y -
          g_cond v p i y * m_cond v p j y * detWeight v p y := by
      funext y; unfold g_cond; ring
    rw [hfun, integral_sub (hint_gy i j) (hint_gm i j), hEgy_ne hij, zero_sub]
  let Y (y : I → ℝ) := ∑ i, h i * y i
  let M_ (y : I → ℝ) := ∑ i, h i * m_cond v p i y
  let G (y : I → ℝ) := ∑ i, h i * g_cond v p i y
  have hY_eq (y : I → ℝ) : Y y = M_ y + G y := by
    dsimp [Y, M_, G]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; unfold g_cond; ring
  have hint_M : Integrable (fun y : I → ℝ => (M_ y - μ) ^ 2 * detWeight v p y) := by
    have h1 : Integrable (fun y : I → ℝ => M_ y ^ 2 * detWeight v p y) := by
      have : (fun y : I → ℝ => M_ y ^ 2 * detWeight v p y) =
          fun y => ∑ i, ∑ j, (h i * h j) * (m_cond v p i y * m_cond v p j y * detWeight v p y) := by
        funext y; dsimp [M_]; rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hint_mm i j).const_mul _
    have h2 : Integrable (fun y : I → ℝ => M_ y * detWeight v p y) := by
      have : (fun y : I → ℝ => M_ y * detWeight v p y) =
          fun y => ∑ i, h i * (m_cond v p i y * detWeight v p y) := by
        funext y; dsimp [M_]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this]; exact integrable_finsetSum _ fun i _ => (hint_m i).const_mul _
    have hfun : (fun y : I → ℝ => (M_ y - μ) ^ 2 * detWeight v p y) =
        fun y => (M_ y ^ 2 * detWeight v p y - (2 * μ) * (M_ y * detWeight v p y)) +
          μ ^ 2 * detWeight v p y := by funext y; ring
    rw [hfun]
    exact (h1.sub (h2.const_mul _)).add ((detZ_integrable_of_rankDomain v hp).const_mul _)
  have hint_G : Integrable (fun y : I → ℝ => G y ^ 2 * detWeight v p y) := by
    have : (fun y : I → ℝ => G y ^ 2 * detWeight v p y) =
        fun y => ∑ i, ∑ j, (h i * h j) * (g_cond v p i y * g_cond v p j y * detWeight v p y) := by
      funext y; dsimp [G]; rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hint_gg i j).const_mul _
  have hint_MG : Integrable (fun y : I → ℝ => (M_ y - μ) * G y * detWeight v p y) := by
    have h1 : Integrable (fun y : I → ℝ => M_ y * G y * detWeight v p y) := by
      have : (fun y : I → ℝ => M_ y * G y * detWeight v p y) =
          fun y => ∑ i, ∑ j, (h i * h j) * (g_cond v p j y * m_cond v p i y * detWeight v p y) := by
        funext y; dsimp [M_, G]; rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hint_gm j i).const_mul _
    have h2 : Integrable (fun y : I → ℝ => G y * detWeight v p y) := by
      have : (fun y : I → ℝ => G y * detWeight v p y) =
          fun y => ∑ i, h i * (g_cond v p i y * detWeight v p y) := by
        funext y; dsimp [G]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this]; exact integrable_finsetSum _ fun i _ => (hint_g i).const_mul _
    have hfun : (fun y : I → ℝ => (M_ y - μ) * G y * detWeight v p y) =
        fun y => M_ y * G y * detWeight v p y - μ * (G y * detWeight v p y) := by funext y; ring
    rw [hfun]; exact h1.sub (h2.const_mul _)
  have hIG2 : (∫ y : I → ℝ, G y ^ 2 * detWeight v p y) =
      (∑ i, (h i) ^ 2 * iteratedDeriv 2 logBeta (p i)) * detZ v p -
      ∑ i, ∑ j ∈ Finset.univ.erase i, (h i * h j) *
        (∫ y : I → ℝ, g_cond v p i y * m_cond v p j y * detWeight v p y) := by
    have hfun : (fun y : I → ℝ => G y ^ 2 * detWeight v p y) =
        fun y => ∑ i, ∑ j, (h i * h j) * (g_cond v p i y * g_cond v p j y * detWeight v p y) := by
      funext y; dsimp [G]; rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring
    rw [hfun, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint_gg i j).const_mul _]
    have hinner (i : I) :
        (∫ y : I → ℝ, ∑ j, (h i * h j) * (g_cond v p i y * g_cond v p j y * detWeight v p y)) =
        (h i) ^ 2 * iteratedDeriv 2 logBeta (p i) * detZ v p -
        ∑ j ∈ Finset.univ.erase i, (h i * h j) *
          (∫ y : I → ℝ, g_cond v p i y * m_cond v p j y * detWeight v p y) := by
      rw [integral_finsetSum _ fun j _ => (hint_gg i j).const_mul _,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), integral_const_mul]
      have hsq : (∫ y : I → ℝ, g_cond v p i y * g_cond v p i y * detWeight v p y) =
          iteratedDeriv 2 logBeta (p i) * detZ v p := by
        simpa [sq] using integral_g_cond_sq v hv hd hp i
      rw [hsq, ← sq, ← mul_assoc]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [integral_const_mul, hEgg_ne hij, mul_neg]
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_mul]
  have hIMG : (∫ y : I → ℝ, (M_ y - μ) * G y * detWeight v p y) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, (h i * h j) *
        (∫ y : I → ℝ, g_cond v p i y * m_cond v p j y * detWeight v p y) := by
    have h1 : (∫ y : I → ℝ, G y * detWeight v p y) = 0 := by
      have : (fun y : I → ℝ => G y * detWeight v p y) =
          fun y => ∑ i, h i * (g_cond v p i y * detWeight v p y) := by
        funext y; dsimp [G]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, integral_finsetSum _ fun i _ => (hint_g i).const_mul _]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_const_mul, hEg_zero i, mul_zero]
    have hfun : (fun y : I → ℝ => (M_ y - μ) * G y * detWeight v p y) =
        fun y => (∑ i, ∑ j, (h i * h j) * (g_cond v p i y * m_cond v p j y * detWeight v p y)) -
          μ * (G y * detWeight v p y) := by
      funext y; dsimp [M_, G]
      rw [sub_mul, sub_mul]
      have hprod : (∑ i, h i * m_cond v p i y) * (∑ i, h i * g_cond v p i y) * detWeight v p y =
          ∑ i, ∑ j, (h i * h j) * (g_cond v p i y * m_cond v p j y * detWeight v p y) := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hprod, mul_assoc]
    have hint_G1 : Integrable (fun y : I → ℝ => G y * detWeight v p y) := by
      have : (fun y : I → ℝ => G y * detWeight v p y) =
          fun y => ∑ i, h i * (g_cond v p i y * detWeight v p y) := by
        funext y; dsimp [G]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this]; exact integrable_finsetSum _ fun i _ => (hint_g i).const_mul _
    rw [hfun, integral_sub
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint_gm i j).const_mul _)
      (hint_G1.const_mul _),
      integral_const_mul, h1, mul_zero, sub_zero,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint_gm i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hint_gm i j).const_mul _,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), integral_const_mul, hEgm_diag i,
      mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hint_M2MG : Integrable (fun y : I → ℝ =>
      (M_ y - μ) ^ 2 * detWeight v p y + 2 * ((M_ y - μ) * G y * detWeight v p y)) :=
    hint_M.add (hint_MG.const_mul 2)
  have hmain : (∫ y : I → ℝ, (Y y - μ) ^ 2 * detWeight v p y) / detZ v p -
      ∑ i, (h i) ^ 2 * iteratedDeriv 2 logBeta (p i) =
      (∫ y : I → ℝ, (M_ y - μ) ^ 2 * detWeight v p y) / detZ v p +
      (∑ i, ∑ j ∈ Finset.univ.erase i, (h i * h j) *
        (∫ y : I → ℝ, g_cond v p i y * m_cond v p j y * detWeight v p y)) / detZ v p := by
    have hfun : (fun y : I → ℝ => (Y y - μ) ^ 2 * detWeight v p y) =
        fun y => ((M_ y - μ) ^ 2 * detWeight v p y +
          2 * ((M_ y - μ) * G y * detWeight v p y)) + G y ^ 2 * detWeight v p y := by
      funext y; rw [hY_eq y]; ring
    rw [hfun, integral_add hint_M2MG hint_G, integral_add hint_M (hint_MG.const_mul 2),
      integral_const_mul, hIMG, hIG2]
    field_simp [hZpos.ne']
    ring
  change 0 ≤ (∫ y : I → ℝ, (Y y - μ) ^ 2 * detWeight v p y) / detZ v p -
      ∑ i, (h i) ^ 2 * iteratedDeriv 2 logBeta (p i) ∧ _
  rw [hmain]
  have hM_nn : 0 ≤ (∫ y : I → ℝ, (M_ y - μ) ^ 2 * detWeight v p y) / detZ v p :=
    div_nonneg (integral_nonneg fun y => mul_nonneg (sq_nonneg _) (detWeight_pos v p y).le) hZpos.le
  have hterm_nn (i : I) (j : I) (hj : j ∈ Finset.univ.erase i) :
      0 ≤ (h i * h j) * (∫ y : I → ℝ, g_cond v p i y * m_cond v p j y * detWeight v p y) :=
    mul_nonneg (mul_nonneg (hh i) (hh j))
      (integral_g_cond_mul_m_cond v hv hd hp (Finset.mem_erase.mp hj).1.symm).1
  have hcross_nn : 0 ≤ (∑ i, ∑ j ∈ Finset.univ.erase i, (h i * h j) *
      (∫ y : I → ℝ, g_cond v p i y * m_cond v p j y * detWeight v p y)) / detZ v p :=
    div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => hterm_nn i j hj) hZpos.le
  refine ⟨add_nonneg hM_nn hcross_nn, fun hh_pos hnd => ?_⟩
  unfold Diag at hnd; push Not at hnd
  obtain ⟨i₀, j₀, hij₀, hM₀⟩ := hnd
  have hj₀_mem : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hij₀.symm, Finset.mem_univ j₀⟩
  have hterm_pos : 0 < (h i₀ * h j₀) *
      (∫ y : I → ℝ, g_cond v p i₀ y * m_cond v p j₀ y * detWeight v p y) :=
    mul_pos (mul_pos (hh_pos i₀) (hh_pos j₀))
      ((integral_g_cond_mul_m_cond v hv hd hp hij₀).2 hM₀)
  have hsum_pos : 0 < ∑ i, ∑ j ∈ Finset.univ.erase i, (h i * h j) *
      (∫ y : I → ℝ, g_cond v p i y * m_cond v p j y * detWeight v p y) := by
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j hj => hterm_nn i j hj)
      ⟨i₀, Finset.mem_univ i₀,
        Finset.sum_pos' (fun j hj => hterm_nn i₀ j hj) ⟨j₀, hj₀_mem, hterm_pos⟩⟩
  linarith [div_pos hsum_pos hZpos]

/-- On `(-t_*, 0)`, `rayLog v α t = calL v (fun i => (-t) * α i)`. -/
lemma rayLog_eq_calL_neg [Nonempty I] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {α : I → ℝ} (hα : ∀ i, 0 < α i) {t : ℝ} (ht_lo : -tStar v α < t) (ht_hi : t < 0) :
    rayLog v α t = calL v (fun i => (-t) * α i) := by
  let p : I → ℝ := fun i => (-t) * α i
  have hp : rankDomain v p := (rankDomain_ray_iff v hα ht_hi).mpr ht_lo
  have hmel := (mellin_determinant_eq v hv hd hp).2
  have hG1 : 0 < ∏ i, Real.Gamma (p i) := Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (hp.1 i)
  have hG2 : 0 < ∏ i, Real.Gamma (1 - p i) :=
    Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (by linarith [rankDomain_lt_one v hv hd hp i])
  have hZ : 0 < detZ v p := detZ_pos_of_rankDomain v hp
  have hpeq : (fun i => t * α i) = (fun i => -p i) := by funext i; dsimp [p]; ring
  have h1p (i : I) : 1 + t * α i = 1 - p i := by dsimp [p]; ring
  unfold rayLog calL
  rw [ray_weight_eq, hpeq]
  simp_rw [h1p]
  have hmass : (∫ z, productWeight v (fun i => -p i) z) = detZ v p / ∏ i, Real.Gamma (p i) := by
    change mixedMass v (fun i => -p i) = detZ v p / ∏ i, Real.Gamma (p i)
    rw [eq_div_iff hG1.ne', mul_comm]; exact hmel
  rw [hmass, div_div, Real.log_div hZ.ne' (mul_pos hG1 hG2).ne']
  congr 1
  rw [← Finset.prod_mul_distrib, Real.log_prod fun i _ =>
    (mul_pos (Real.Gamma_pos_of_pos (hp.1 i))
      (Real.Gamma_pos_of_pos (by linarith [rankDomain_lt_one v hv hd hp i]))).ne']
  rfl

/-- Strict negative-side curvature of `rayLog` on `(-t_*, 0)`. -/
theorem rayLog_neg_curvature [Nonempty I] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {α : I → ℝ} (hα : ∀ i, 0 < α i) {t : ℝ} (ht_lo : -tStar v α < t) (ht_hi : t < 0) :
    0 ≤ iteratedDeriv 2 (rayLog v α) t ∧
    (¬Diag M → 0 < iteratedDeriv 2 (rayLog v α) t) := by
  let p : I → ℝ := fun i => (-t) * α i
  have hp : rankDomain v p := (rankDomain_ray_iff v hα ht_hi).mpr ht_lo
  have heq : rayLog v α =ᶠ[𝓝 t] fun s => calL v (fun i => (-s) * α i) := by
    filter_upwards [Ioo_mem_nhds ht_lo ht_hi] with s hs
    exact rayLog_eq_calL_neg v hv hd hα hs.1 hs.2
  let f : ℝ → ℝ := fun u => calL v (fun i => p i + u * α i)
  have hcomp : (fun s : ℝ => calL v (fun i => (-s) * α i)) = fun s : ℝ => f (t - s) := by
    funext s; dsimp [f]; congr 1; funext i; dsimp [p]; ring
  obtain ⟨hf_diff, hf_d2⟩ := hasDerivAt_calL_line_near v hv hd hp α
  have hsub_tend : Tendsto (fun s : ℝ => t - s) (𝓝 t) (𝓝 (0 : ℝ)) := by
    have h := (tendsto_const_nhds (x := t) (f := 𝓝 t)).sub tendsto_id
    rwa [sub_self] at h
  have hd1_near : deriv (fun s : ℝ => f (t - s)) =ᶠ[𝓝 t] fun s => -deriv f (t - s) := by
    filter_upwards [hsub_tend.eventually hf_diff] with s hs
    have hsub : HasDerivAt (fun x : ℝ => t - x) (-1) s := by
      simpa using (hasDerivAt_const s t).fun_sub (hasDerivAt_id s)
    have h := hs.hasDerivAt.comp s hsub
    dsimp only [Function.comp_def] at h
    simpa using h.deriv
  have hd2_at : HasDerivAt (fun s : ℝ => -deriv f (t - s)) (iteratedDeriv 2 f 0) t := by
    have hsub : HasDerivAt (fun x : ℝ => t - x) (-1) t := by
      simpa using (hasDerivAt_const t t).fun_sub (hasDerivAt_id t)
    have hf_d2' : HasDerivAt (deriv f) (iteratedDeriv 2 f 0) (t - t) := by
      rw [sub_self, iteratedDeriv_succ, iteratedDeriv_one]
      have hd := hf_d2.deriv
      change deriv (deriv f) 0 = _ at hd
      rw [hd]
      exact hf_d2
    have h := (hf_d2'.comp t hsub).fun_neg
    dsimp only [Function.comp_def] at h
    simpa using h
  have hshift : iteratedDeriv 2 (rayLog v α) t = iteratedDeriv 2 f 0 := by
    rw [Filter.EventuallyEq.iteratedDeriv_eq 2 heq, hcomp,
      iteratedDeriv_succ, iteratedDeriv_one]
    exact (hd2_at.congr_of_eventuallyEq hd1_near).deriv
  rw [hshift]
  have hcc := conditional_centering v hv hd hp (fun i => (hα i).le)
  exact ⟨hcc.1, hcc.2 hα⟩

end ConditionalCenteringTheorem

end PateAllOrders.Fock

end
