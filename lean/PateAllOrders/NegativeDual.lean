module

public import PateAllOrders.NegativeConvexity
public import PateAllOrders.WeightedSphere
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.PSeries

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open MeasureTheory Complex Real Finset Matrix Filter Topology
open scoped ComplexOrder Classical

/-! ### Section 8.3: Crossing Zero, Real Analyticity, Reciprocity, and Entire Extension (Theorem 5) -/

section ComplexHolomorphic

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]

omit [Fintype I] [DecidableEq I] [DecidableEq E] in
private lemma gauss_continuous' : Continuous (gauss (D := E)) := by
  unfold gauss density; fun_prop

omit [Fintype I] [DecidableEq I] [DecidableEq E] in
private lemma gauss_integrable' : Integrable (gauss (D := E)) volume := by
  have h1 := (posDef_gaussian_integral (A := (1 : Matrix E E ℂ)) Matrix.PosDef.one).1
  have hfun : (fun z : E → ℂ => Real.exp (-(herm z ((1 : Matrix E E ℂ) *ᵥ z)).re) / Real.pi ^ Fintype.card E) =
      gauss := by
    funext z
    rw [Matrix.one_mulVec, herm_self, Complex.ofReal_re, ← gauss_radius]
  rwa [hfun] at h1

omit [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] in
private lemma analyticAt_re_of_holo {f : ℂ → ℂ} {t : ℝ} (hf : AnalyticAt ℂ f (t : ℂ)) :
    AnalyticAt ℝ (fun s : ℝ => (f (s : ℂ)).re) t := by
  have h1 : AnalyticAt ℝ (fun s : ℝ => f (s : ℂ)) t :=
    hf.restrictScalars.comp (Complex.ofRealCLM.analyticAt t)
  exact AnalyticAt.comp (g := Complex.reCLM) (f := fun s : ℝ => f (s : ℂ))
    (Complex.reCLM.analyticAt (f (t : ℂ))) h1

omit [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] in
private lemma analyticAt_log_pos {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.log x := by
  have hdiff : DifferentiableOn ℂ Complex.log {w : ℂ | 0 < w.re} := fun w hw =>
    (Complex.hasDerivAt_log (Or.inl hw)).differentiableAt.differentiableWithinAt
  have hclog : AnalyticAt ℂ Complex.log (x : ℂ) :=
    (hdiff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) (x : ℂ) (by simpa using hx)
  have hre : AnalyticAt ℝ (fun t : ℝ => (Complex.log (t : ℂ)).re) x :=
    analyticAt_re_of_holo hclog
  refine hre.congr ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  rw [Set.mem_Ioi] at ht
  rw [← Complex.ofReal_log ht.le, Complex.ofReal_re]

omit [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] in
private lemma hasDerivAt_const_rpow' {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (fun x : ℝ => c ^ x) (c ^ t * Real.log c) t := by
  have hfun : (fun x : ℝ => c ^ x) = fun x => Real.exp (Real.log c * x) := by
    funext x; exact Real.rpow_def_of_pos hc x
  rw [hfun]
  have hlin : HasDerivAt (fun x : ℝ => Real.log c * x) (Real.log c) t := by
    simpa using (hasDerivAt_id' t).const_mul (Real.log c)
  have hexp := (Real.hasDerivAt_exp (Real.log c * t)).comp t hlin
  dsimp only [Function.comp_def] at hexp
  rwa [← Real.rpow_def_of_pos hc t] at hexp

omit [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] in
private lemma hasDerivAt_re_comp_ofReal {f : ℂ → ℂ} {f' : ℂ} {t : ℝ}
    (h : HasDerivAt f f' (t : ℂ)) :
    HasDerivAt (fun s : ℝ => (f (s : ℂ)).re) f'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h.comp_ofReal

omit [Fintype I] [DecidableEq I] [DecidableEq E] in
private lemma tStar_unit_one {u : E → ℂ} (hu : radiusSq u = 1) :
    tStar (fun _ : Unit => u) (fun _ : Unit => (1 : ℝ)) = 1 := by
  let v : Unit → E → ℂ := fun _ => u
  have hune : v () ≠ 0 := by
    intro h0; have : radiusSq u = 0 := by simp [radiusSq, show u = 0 from h0]
    linarith
  unfold tStar
  apply le_antisymm
  · have hmem : ({()} : Finset Unit) ∈ Finset.univ.powerset.filter Finset.Nonempty :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.singleton_nonempty ()⟩
    refine (Finset.inf'_le (f := fun S : Finset Unit => (spanRank v S : ℝ) / ∑ _ ∈ S, (1 : ℝ)) hmem).trans_eq ?_
    rw [spanRank_singleton_of_ne_zero v hune, Finset.sum_singleton, Nat.cast_one, div_one]
  · rw [Finset.le_inf'_iff]
    intro S hS
    have hSne := (Finset.mem_filter.mp hS).2
    have hSeq : S = {()} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun x _ => Subsingleton.elim x ()⟩
      obtain ⟨a, ha⟩ := hSne; rwa [Subsingleton.elim a ()] at ha
    rw [hSeq, spanRank_singleton_of_ne_zero v hune, Finset.sum_singleton, Nat.cast_one, div_one]

omit [DecidableEq I] [DecidableEq E] in
private lemma normalized_eq_mixedMass (v : I → E → ℂ) (s : ℝ) :
    normalized v s = mixedMass v (fun _ => s) / Real.Gamma (1 + s) ^ Fintype.card I := by
  unfold normalized mixedMass productWeight value
  congr 1; congr 1; funext z; congr 1
  rw [norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
  rfl

/-- Complex Gaussian moment integrand along ray `α` (zero on the null zero-set of `rayProd`). -/
def rayIntegrandC (v : I → E → ℂ) (α : I → ℝ) (w : ℂ) (z : E → ℂ) : ℂ :=
  if 0 < rayProd v α z then
    (gauss z : ℂ) * Complex.exp (w * (Real.log (rayProd v α z) : ℂ))
  else 0

/-- Complex Gaussian moment `M_α(w)` along ray `α`. -/
def rayMassC (v : I → E → ℂ) (α : I → ℝ) (w : ℂ) : ℂ :=
  ∫ z : E → ℂ, rayIntegrandC v α w z

/-- Complex Gamma-normalized moment `Q_α(w)` along ray `α`. -/
def rayQC (v : I → E → ℂ) (α : I → ℝ) (w : ℂ) : ℂ :=
  rayMassC v α w / ∏ i, Complex.Gamma (1 + w * (α i : ℂ))

omit [DecidableEq I] [DecidableEq E] in
lemma rayProd_pos_ae {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    (α : I → ℝ) : ∀ᵐ z : E → ℂ ∂volume, 0 < rayProd v α z := by
  filter_upwards [all_nonzero v hv hd] with z hz
  unfold rayProd
  exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr (hz i))) _

omit [DecidableEq I] [DecidableEq E] in
lemma rayProd_rpow_eq {v : I → E → ℂ} {α : I → ℝ} {t : ℝ} {z : E → ℂ}
    (_hz : ∀ i, herm (v i) z ≠ 0) :
    (rayProd v α z) ^ t = ∏ i, (‖herm (v i) z‖ ^ 2) ^ (t * α i) := by
  unfold rayProd
  rw [← Real.finsetProd_rpow _ _ (fun i _ => Real.rpow_nonneg (sq_nonneg _) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_mul (sq_nonneg _), mul_comm]

omit [DecidableEq I] [DecidableEq E] in
lemma rayIntegrandC_norm (v : I → E → ℂ) (α : I → ℝ) (w : ℂ) (z : E → ℂ) :
    ‖rayIntegrandC v α w z‖ =
      if 0 < rayProd v α z then gauss z * (rayProd v α z) ^ w.re else 0 := by
  unfold rayIntegrandC
  split_ifs with h
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gauss_nonneg z),
      Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Real.rpow_def_of_pos h, mul_comm w.re]
  · simp

omit [DecidableEq I] [DecidableEq E] in
lemma rayIntegrandC_ofReal_ae {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    (α : I → ℝ) (t : ℝ) :
    ∀ᵐ z : E → ℂ ∂volume,
      rayIntegrandC v α (t : ℂ) z = ((productWeight v (fun i => t * α i) z : ℝ) : ℂ) := by
  filter_upwards [all_nonzero v hv hd] with z hz
  have hpos : 0 < rayProd v α z :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr (hz i))) _
  unfold rayIntegrandC productWeight
  simp only [hpos, ↓reduceIte]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  congr 2
  rw [mul_comm, ← Real.rpow_def_of_pos hpos, rayProd_rpow_eq hz]

omit [DecidableEq I] [DecidableEq E] in
lemma rayMassC_ofReal {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    (α : I → ℝ) (t : ℝ) :
    rayMassC v α (t : ℂ) = ((mixedMass v (fun i => t * α i) : ℝ) : ℂ) := by
  unfold rayMassC mixedMass
  rw [integral_congr_ae (rayIntegrandC_ofReal_ae v hv hd α t)]
  exact integral_ofReal

omit [DecidableEq I] [DecidableEq E] in
lemma rayQC_ofReal {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    (α : I → ℝ) (t : ℝ) :
    rayQC v α (t : ℂ) =
      ((mixedMass v (fun i => t * α i) / ∏ i, Real.Gamma (1 + t * α i) : ℝ) : ℂ) := by
  unfold rayQC
  rw [rayMassC_ofReal v hv hd α t, Complex.ofReal_div, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.Gamma_ofReal]

omit [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] in
lemma abs_log_mul_rpow_le {a' a b b' t x : ℝ} (ha : a' < a) (hb : b < b')
    (hta : a ≤ t) (htb : t ≤ b) (hx : 0 < x) :
    |Real.log x| * x ^ t ≤ max (1 / (a - a')) (1 / (b' - b)) * (x ^ a' + x ^ b') := by
  set K := max (1 / (a - a')) (1 / (b' - b))
  have hKa : 1 / (a - a') ≤ K := le_max_left _ _
  have hKb : 1 / (b' - b) ≤ K := le_max_right _ _
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity : 0 < 1 / (a - a')) hKa
  by_cases hx1 : 1 ≤ x
  · have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [abs_of_nonneg hlog_nn]
    have hlog_le : Real.log x ≤ (1 / (b' - b)) * x ^ (b' - b) := by
      have h1 : Real.log (x ^ (b' - b)) ≤ x ^ (b' - b) := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (b' - b))]
      rw [Real.log_rpow hx] at h1
      have hpos : 0 < b' - b := sub_pos.mpr hb
      calc Real.log x = (1 / (b' - b)) * ((b' - b) * Real.log x) := by field_simp [hpos.ne']
        _ ≤ (1 / (b' - b)) * x ^ (b' - b) := mul_le_mul_of_nonneg_left h1 (by positivity)
    calc Real.log x * x ^ t
        ≤ ((1 / (b' - b)) * x ^ (b' - b)) * x ^ t :=
          mul_le_mul_of_nonneg_right hlog_le (Real.rpow_pos_of_pos hx t).le
      _ = (1 / (b' - b)) * x ^ (b' - b + t) := by rw [mul_assoc, ← Real.rpow_add hx]
      _ ≤ (1 / (b' - b)) * x ^ b' := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ ≤ K * x ^ b' := mul_le_mul_of_nonneg_right hKb (Real.rpow_pos_of_pos hx b').le
      _ ≤ K * (x ^ a' + x ^ b') := by
          apply mul_le_mul_of_nonneg_left _ hKpos.le
          linarith [Real.rpow_pos_of_pos hx a']
  · push Not at hx1
    have hlog_neg : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1.le
    rw [abs_of_nonpos hlog_neg]
    have hlog_le : -Real.log x ≤ (1 / (a - a')) * x ^ (-(a - a')) := by
      have h1 : Real.log ((x⁻¹) ^ (a - a')) ≤ (x⁻¹) ^ (a - a') := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hx) (a - a'))]
      rw [Real.log_rpow (inv_pos.mpr hx), Real.log_inv, Real.inv_rpow hx.le,
        ← Real.rpow_neg hx.le] at h1
      have hpos : 0 < a - a' := sub_pos.mpr ha
      calc -Real.log x = (1 / (a - a')) * ((a - a') * (-Real.log x)) := by field_simp [hpos.ne']
        _ ≤ (1 / (a - a')) * x ^ (-(a - a')) := mul_le_mul_of_nonneg_left h1 (by positivity)
    calc -Real.log x * x ^ t
        ≤ ((1 / (a - a')) * x ^ (-(a - a'))) * x ^ t :=
          mul_le_mul_of_nonneg_right hlog_le (Real.rpow_pos_of_pos hx t).le
      _ = (1 / (a - a')) * x ^ (t - a + a') := by
          rw [mul_assoc, ← Real.rpow_add hx]; congr 2; ring
      _ ≤ (1 / (a - a')) * x ^ a' := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_ge hx hx1.le (by linarith)
      _ ≤ K * x ^ a' := mul_le_mul_of_nonneg_right hKa (Real.rpow_pos_of_pos hx a').le
      _ ≤ K * (x ^ a' + x ^ b') := by
          apply mul_le_mul_of_nonneg_left _ hKpos.le
          linarith [Real.rpow_pos_of_pos hx b']

omit [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] in
lemma rpow_le_add_rpow {a' b' t x : ℝ} (hta : a' ≤ t) (htb : t ≤ b') (hx : 0 < x) :
    x ^ t ≤ x ^ a' + x ^ b' := by
  by_cases hx1 : 1 ≤ x
  · linarith [Real.rpow_pos_of_pos hx a', Real.rpow_le_rpow_of_exponent_le hx1 htb]
  · push Not at hx1
    linarith [Real.rpow_pos_of_pos hx b', Real.rpow_le_rpow_of_exponent_ge hx hx1.le hta]

omit [DecidableEq I] [DecidableEq E] in
lemma rayIntegrandC_meas (v : I → E → ℂ) (α : I → ℝ) (hα : ∀ i, 0 < α i) (w : ℂ) :
    AEStronglyMeasurable (rayIntegrandC v α w) volume := by
  unfold rayIntegrandC
  have hcont_p : Continuous (rayProd v α) := rayProd_continuous v α hα
  have hmeas_set : MeasurableSet {z : E → ℂ | 0 < rayProd v α z} :=
    (isOpen_lt continuous_const hcont_p).measurableSet
  have hmeas_g : Measurable (fun z : E → ℂ => (gauss z : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (gauss_continuous' (E := E)).measurable
  have hmeas_e : Measurable (fun z : E → ℂ => Complex.exp (w * (Real.log (rayProd v α z) : ℂ))) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (Real.measurable_log.comp hcont_p.measurable)))
  exact ((hmeas_g.mul hmeas_e).ite hmeas_set measurable_const).aestronglyMeasurable

lemma rayMassC_hasDerivAt [Nonempty I] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {α : I → ℝ} (hα : ∀ i, 0 < α i) {w₀ : ℂ} (hw₀ : -tStar v α < w₀.re) :
    HasDerivAt (rayMassC v α)
      (∫ z : E → ℂ, if 0 < rayProd v α z then
        (gauss z : ℂ) * (Real.log (rayProd v α z) : ℂ) *
          Complex.exp (w₀ * (Real.log (rayProd v α z) : ℂ)) else 0) w₀ := by
  let δ : ℝ := (w₀.re - (-tStar v α)) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let a' : ℝ := -tStar v α + δ
  let a : ℝ := -tStar v α + 2 * δ
  let b : ℝ := w₀.re + δ
  let b' : ℝ := w₀.re + 2 * δ
  have ha'_gt : -tStar v α < a' := by dsimp [a']; linarith
  have hb'_gt : -tStar v α < b' := by dsimp [b']; linarith
  have hint_a' : Integrable (productWeight v (fun i => a' * α i)) :=
    (ray_integrable_iff v hv hd hα a').mpr ha'_gt
  have hint_b' : Integrable (productWeight v (fun i => b' * α i)) :=
    (ray_integrable_iff v hv hd hα b').mpr hb'_gt
  let K : ℝ := max (1 / (a - a')) (1 / (b' - b))
  let bound : (E → ℂ) → ℝ := fun z =>
    K * (productWeight v (fun i => a' * α i) z + productWeight v (fun i => b' * α i) z)
  have hbound_int : Integrable bound := (hint_a'.add hint_b').const_mul K
  have hball : Metric.ball w₀ δ ∈ 𝓝 w₀ := Metric.ball_mem_nhds w₀ hδ
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (rayIntegrandC v α w) volume :=
    Eventually.of_forall fun w => rayIntegrandC_meas v α hα w
  have hF_int : Integrable (rayIntegrandC v α w₀) := by
    refine (hint_a'.add hint_b').mono' (rayIntegrandC_meas v α hα w₀) ?_
    filter_upwards [all_nonzero v hv hd] with z hz
    have hpos : 0 < rayProd v α z :=
      Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr (hz i))) _
    rw [rayIntegrandC_norm]; simp only [hpos, ↓reduceIte]
    dsimp only [Pi.add_apply]
    have heq_a : productWeight v (fun i => a' * α i) z = gauss z * (rayProd v α z) ^ a' := by
      unfold productWeight; rw [rayProd_rpow_eq hz]
    have heq_b : productWeight v (fun i => b' * α i) z = gauss z * (rayProd v α z) ^ b' := by
      unfold productWeight; rw [rayProd_rpow_eq hz]
    rw [heq_a, heq_b, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_add_rpow (by dsimp [a', δ]; linarith) (by dsimp [b', δ]; linarith) hpos)
      (gauss_nonneg z)
  have hF'_meas : AEStronglyMeasurable
      (fun z : E → ℂ => if 0 < rayProd v α z then
        (gauss z : ℂ) * (Real.log (rayProd v α z) : ℂ) *
          Complex.exp (w₀ * (Real.log (rayProd v α z) : ℂ)) else 0) volume := by
    have hcont_p : Continuous (rayProd v α) := rayProd_continuous v α hα
    have hmeas_set : MeasurableSet {z : E → ℂ | 0 < rayProd v α z} :=
      (isOpen_lt continuous_const hcont_p).measurableSet
    have hmeas_g : Measurable (fun z : E → ℂ => (gauss z : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (gauss_continuous' (E := E)).measurable
    have hmeas_l : Measurable (fun z : E → ℂ => (Real.log (rayProd v α z) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (Real.measurable_log.comp hcont_p.measurable)
    have hmeas_e : Measurable (fun z : E → ℂ => Complex.exp (w₀ * (Real.log (rayProd v α z) : ℂ))) :=
      Complex.continuous_exp.measurable.comp (measurable_const.mul hmeas_l)
    exact (((hmeas_g.mul hmeas_l).mul hmeas_e).ite hmeas_set measurable_const).aestronglyMeasurable
  have hderiv : ∀ z : E → ℂ, ∀ w ∈ Metric.ball w₀ δ,
      HasDerivAt (fun s : ℂ => rayIntegrandC v α s z)
        (if 0 < rayProd v α z then
          (gauss z : ℂ) * (Real.log (rayProd v α z) : ℂ) *
            Complex.exp (w * (Real.log (rayProd v α z) : ℂ)) else 0) w := by
    intro z w _
    unfold rayIntegrandC
    split_ifs with h
    · have hlin : HasDerivAt (fun s : ℂ => s * (Real.log (rayProd v α z) : ℂ))
          (Real.log (rayProd v α z) : ℂ) w := by
        simpa using (hasDerivAt_id' w).mul_const (Real.log (rayProd v α z) : ℂ)
      have hexp := (Complex.hasDerivAt_exp (w * (Real.log (rayProd v α z) : ℂ))).comp w hlin
      dsimp only [Function.comp_def] at hexp
      have hmul := hexp.const_mul (gauss z : ℂ)
      convert hmul using 1
      ring
    · exact hasDerivAt_const w (0 : ℂ)
  have hdom : ∀ᵐ z : E → ℂ ∂volume, ∀ w ∈ Metric.ball w₀ δ,
      ‖if 0 < rayProd v α z then
        (gauss z : ℂ) * (Real.log (rayProd v α z) : ℂ) *
          Complex.exp (w * (Real.log (rayProd v α z) : ℂ)) else 0‖ ≤ bound z := by
    filter_upwards [all_nonzero v hv hd] with z hz w hw
    have hpos : 0 < rayProd v α z :=
      Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr (hz i))) _
    simp only [hpos, ↓reduceIte]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (gauss_nonneg z), Real.norm_eq_abs, Complex.norm_exp,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      mul_comm w.re, ← Real.rpow_def_of_pos hpos]
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have hre_dist : |w.re - w₀.re| < δ := by
      calc |w.re - w₀.re| = |(w - w₀).re| := by simp
        _ ≤ ‖w - w₀‖ := Complex.abs_re_le_norm _
        _ < δ := hw
    rw [abs_lt] at hre_dist
    have hwa : a ≤ w.re := by dsimp [a, δ] at *; linarith
    have hwb : w.re ≤ b := by dsimp [b, δ] at *; linarith
    have heq_a : productWeight v (fun i => a' * α i) z = gauss z * (rayProd v α z) ^ a' := by
      unfold productWeight; rw [rayProd_rpow_eq hz]
    have heq_b : productWeight v (fun i => b' * α i) z = gauss z * (rayProd v α z) ^ b' := by
      unfold productWeight; rw [rayProd_rpow_eq hz]
    dsimp [bound]
    rw [heq_a, heq_b, ← mul_add, mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (abs_log_mul_rpow_le (by dsimp [a, a']; linarith) (by dsimp [b, b']; linarith) hwa hwb hpos)
      (gauss_nonneg z)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int hF'_meas
    hdom hbound_int (Eventually.of_forall hderiv)).2

omit [DecidableEq I] [DecidableEq E] in
lemma tStar_le_inv_alpha [Nonempty I] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    (α : I → ℝ) (i : I) :
    tStar v α ≤ 1 / α i := by
  have hvi : v i ≠ 0 := by
    intro h0; have hM := hd i; rw [hv i i] at hM; simp [h0] at hM
  unfold tStar
  have hmem : ({i} : Finset I) ∈ Finset.univ.powerset.filter Finset.Nonempty :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.singleton_nonempty i⟩
  have hle := Finset.inf'_le (f := fun S : Finset I => (spanRank v S : ℝ) / ∑ j ∈ S, α j) hmem
  rw [spanRank_singleton_of_ne_zero v hvi, Finset.sum_singleton, Nat.cast_one] at hle
  exact hle

lemma rayQC_differentiableOn [Nonempty I] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {α : I → ℝ} (hα : ∀ i, 0 < α i) :
    DifferentiableOn ℂ (rayQC v α) {w : ℂ | -tStar v α < w.re} := by
  intro w hw
  have hnum : DifferentiableAt ℂ (rayMassC v α) w :=
    (rayMassC_hasDerivAt v hv hd hα hw).differentiableAt
  have harg_re (i : I) : 0 < (1 + w * (α i : ℂ)).re := by
    have hts : tStar v α ≤ 1 / α i := tStar_le_inv_alpha v hv hd α i
    have hmul : tStar v α * α i ≤ 1 := (le_div_iff₀ (hα i)).mp hts
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    have h1 : -tStar v α * α i < w.re * α i := mul_lt_mul_of_pos_right hw (hα i)
    linarith
  have hden_diff : DifferentiableAt ℂ (fun s : ℂ => ∏ i, Complex.Gamma (1 + s * (α i : ℂ))) w := by
    refine DifferentiableAt.fun_finsetProd fun i _ => ?_
    have hne : ∀ m : ℕ, 1 + w * (α i : ℂ) ≠ -(m : ℂ) := by
      intro m heq
      have hre := congrArg Complex.re heq
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [harg_re i, Nat.cast_nonneg (α := ℝ) m]
    have hlin : DifferentiableAt ℂ (fun s : ℂ => 1 + s * (α i : ℂ)) w :=
      (differentiableAt_id.mul_const _).const_add 1
    exact (Complex.differentiableAt_Gamma _ hne).comp w hlin
  have hden_ne : (∏ i, Complex.Gamma (1 + w * (α i : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Complex.Gamma_ne_zero_of_re_pos (harg_re i)
  exact (hnum.div hden_diff hden_ne).differentiableWithinAt

lemma rayMass_pos_of_gt [Nonempty I] [Nonempty E] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {α : I → ℝ} (hα : ∀ i, 0 < α i) {t : ℝ} (ht : -tStar v α < t) :
    0 < mixedMass v (fun i => t * α i) := by
  by_cases ht0 : 0 ≤ t
  · exact mixed_pos v hv hd (fun i => t * α i) (fun i => mul_nonneg ht0 (hα i).le)
  · push Not at ht0
    let p : I → ℝ := fun i => (-t) * α i
    have hp : rankDomain v p := (rankDomain_ray_iff v hα ht0).mpr ht
    have hmel := (mellin_determinant_eq v hv hd hp).2
    have hG : 0 < ∏ i, Real.Gamma (p i) := Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (hp.1 i)
    have hZ : 0 < detZ v p := detZ_pos_of_rankDomain v hp
    have hpeq : (fun i => t * α i) = (fun i => -p i) := by funext i; dsimp [p]; ring
    rw [hpeq]
    have hprod : 0 < (∏ i, Real.Gamma (p i)) * mixedMass v (fun i => -p i) := hmel.symm ▸ hZ
    exact pos_of_mul_pos_right hprod hG.le

lemma rayLog_analyticOnNhd [Nonempty I] [Nonempty E] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {α : I → ℝ} (hα : ∀ i, 0 < α i) :
    AnalyticOnNhd ℝ (rayLog v α) (Set.Ioi (-tStar v α)) := by
  have hopen : IsOpen {w : ℂ | -tStar v α < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hanaC : AnalyticOnNhd ℂ (rayQC v α) {w : ℂ | -tStar v α < w.re} :=
    (rayQC_differentiableOn v hv hd hα).analyticOnNhd hopen
  intro t ht
  have htC : (t : ℂ) ∈ {w : ℂ | -tStar v α < w.re} := by simpa using ht
  have hana_at : AnalyticAt ℝ (fun s : ℝ => (rayQC v α (s : ℂ)).re) t :=
    analyticAt_re_of_holo (hanaC (t : ℂ) htC)
  have hQ_pos : 0 < (rayQC v α (t : ℂ)).re := by
    rw [rayQC_ofReal v hv hd α t, Complex.ofReal_re]
    have hmass := rayMass_pos_of_gt v hv hd hα ht
    have hgam : 0 < ∏ i, Real.Gamma (1 + t * α i) := by
      refine Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos ?_
      have hts := (le_div_iff₀ (hα i)).mp (tStar_le_inv_alpha v hv hd α i)
      have h1 : -tStar v α * α i < t * α i := mul_lt_mul_of_pos_right ht (hα i)
      linarith
    exact div_pos hmass hgam
  have hlog_ana : AnalyticAt ℝ (fun s : ℝ => Real.log (rayQC v α (s : ℂ)).re) t :=
    AnalyticAt.comp (g := Real.log) (f := fun s : ℝ => (rayQC v α (s : ℂ)).re)
      (analyticAt_log_pos hQ_pos) hana_at
  have heq : rayLog v α = fun s : ℝ => Real.log (rayQC v α (s : ℂ)).re := by
    funext s
    unfold rayLog
    rw [ray_weight_eq, rayQC_ofReal v hv hd α s, Complex.ofReal_re]
    rfl
  rwa [heq]

end ComplexHolomorphic

section OriginFormula

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]

omit [Fintype I] [DecidableEq I] [DecidableEq E] in
private lemma herm_cs' (u w : E → ℂ) : ‖herm u w‖ ^ 2 ≤ radiusSq u * radiusSq w := by
  unfold herm radiusSq dotProduct
  have htri : ‖∑ k, star (u k) * w k‖ ≤ ∑ k, ‖u k‖ * ‖w k‖ := by
    calc ‖∑ k, star (u k) * w k‖ ≤ ∑ k, ‖star (u k) * w k‖ := norm_sum_le _ _
      _ = ∑ k, ‖u k‖ * ‖w k‖ := by simp_rw [norm_mul, norm_star]
  calc ‖∑ k, star (u k) * w k‖ ^ 2 ≤ (∑ k, ‖u k‖ * ‖w k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ k, ‖u k‖ ^ 2) * (∑ k, ‖w k‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

omit [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] in
/-- Frullani truncated logarithm `∫_{ε}^{R} (e^{-x} - e^{-xu}) / x dx`. -/
def frul (ε R u : ℝ) : ℝ :=
  ∫ x in ε..R, (Real.exp (-x) - Real.exp (-x * u)) / x

omit [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] in
lemma continuousOn_frul {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    ContinuousOn (frul ε R) (Set.Ici 0) := by
  have heq : frul ε R = fun u => ∫ x in Set.Ioc ε R, (Real.exp (-x) - Real.exp (-x * u)) / x := by
    funext u; unfold frul; exact intervalIntegral.integral_of_le hεR
  rw [heq]
  have hcont_sub : Continuous (fun u : {u : ℝ // 0 ≤ u} =>
      ∫ x in Set.Ioc ε R, (Real.exp (-x) - Real.exp (-x * u.1)) / x) := by
    refine continuous_of_dominated (bound := fun _ => 2 / ε) ?_ ?_ ?_ ?_
    · intro u
      have hc : ContinuousOn (fun x : ℝ => (Real.exp (-x) - Real.exp (-x * u.1)) / x) (Set.Icc ε R) :=
        ContinuousOn.div (by fun_prop) continuousOn_id fun x hx => (lt_of_lt_of_le hε hx.1).ne'
      exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro u
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hxp : 0 < x := hε.trans hx.1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hxp]
      have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : Real.exp (-x * u.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [u.2])
      have hnum : |Real.exp (-x) - Real.exp (-x * u.1)| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [Real.exp_pos (-x), Real.exp_pos (-x * u.1)]
      exact (div_le_div_of_nonneg_right hnum hxp.le).trans
        (div_le_div_of_nonneg_left (by norm_num) hε hx.1.le)
    · have : IsFiniteMeasure (volume.restrict (Set.Ioc ε R)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      exact integrable_const _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
      exact ((continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val))).div_const x)
  exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub

omit [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] in
lemma frul_split {ε R u : ℝ} (hε : 0 < ε) (hR : 0 < R) (hu : 0 < u) :
    frul ε R u = (∫ t in ε..(ε * u), Real.exp (-t) / t) -
                 (∫ t in R..(R * u), Real.exp (-t) / t) := by
  unfold frul
  have hcont1 : ContinuousOn (fun x : ℝ => Real.exp (-x) / x) (Set.uIcc ε R) :=
    ContinuousOn.div (by fun_prop) continuousOn_id fun x hx =>
      (lt_of_lt_of_le (lt_min hε hR) hx.1).ne'
  have hcont2 : ContinuousOn (fun x : ℝ => Real.exp (-x * u) / x) (Set.uIcc ε R) :=
    ContinuousOn.div (by fun_prop) continuousOn_id fun x hx =>
      (lt_of_lt_of_le (lt_min hε hR) hx.1).ne'
  have hsub : (fun x : ℝ => (Real.exp (-x) - Real.exp (-x * u)) / x) =
      fun x => Real.exp (-x) / x - Real.exp (-x * u) / x := by funext x; ring
  rw [hsub, intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable]
  have hcov : (∫ x in ε..R, Real.exp (-x * u) / x) =
      ∫ t in (ε * u)..(R * u), Real.exp (-t) / t := by
    have h1 := intervalIntegral.integral_comp_mul_right (fun t : ℝ => Real.exp (-t) / t) hu.ne'
      (a := ε) (b := R)
    simp only [smul_eq_mul] at h1
    have hmul : (∫ x in ε..R, Real.exp (-x * u) / x) =
        u * ∫ x in ε..R, Real.exp (-(x * u)) / (x * u) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext x
      have : Real.exp (-(x * u)) = Real.exp (-x * u) := by ring_nf
      rw [this]; field_simp [hu.ne']
    rw [hmul, h1, ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]
  rw [hcov]
  have hpos_all (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      IntervalIntegrable (fun t : ℝ => Real.exp (-t) / t) volume a b :=
    (ContinuousOn.div (by fun_prop) continuousOn_id fun t ht =>
      (lt_of_lt_of_le (lt_min ha hb) ht.1).ne').intervalIntegrable
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hpos_all ε (ε * u) hε (mul_pos hε hu)) (hpos_all (ε * u) R (mul_pos hε hu) hR)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hpos_all (ε * u) R (mul_pos hε hu) hR) (hpos_all R (R * u) hR (mul_pos hR hu))
  linarith

omit [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] in
lemma abs_integral_exp_div_le {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    |∫ t in a..(a * u), Real.exp (-t) / t| ≤ |Real.log u| := by
  have hlog : (∫ t in a..(a * u), (1 : ℝ) / t) = Real.log u := by
    have h1 := integral_one_div_of_pos ha (mul_pos ha hu)
    rwa [mul_div_cancel_left₀ u ha.ne'] at h1
  by_cases hle : a ≤ a * u
  · have hnn : 0 ≤ ∫ t in a..(a * u), Real.exp (-t) / t :=
      intervalIntegral.integral_nonneg hle fun t ht =>
        div_nonneg (Real.exp_pos _).le (lt_of_lt_of_le ha ht.1).le
    rw [abs_of_nonneg hnn]
    have hbound : (∫ t in a..(a * u), Real.exp (-t) / t) ≤ ∫ t in a..(a * u), (1 : ℝ) / t := by
      refine intervalIntegral.integral_mono_on hle
        ((ContinuousOn.div (by fun_prop) continuousOn_id fun t ht =>
          (lt_of_lt_of_le ha (Set.uIcc_of_le hle ▸ ht).1).ne').intervalIntegrable)
        ((ContinuousOn.div continuousOn_const continuousOn_id fun t ht =>
          (lt_of_lt_of_le ha (Set.uIcc_of_le hle ▸ ht).1).ne').intervalIntegrable)
        fun t ht => ?_
      have htpos : 0 < t := lt_of_lt_of_le ha ht.1
      exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith)) htpos.le
    rw [hlog] at hbound
    exact hbound.trans (le_abs_self _)
  · push Not at hle
    rw [intervalIntegral.integral_symm, abs_neg]
    have hnn : 0 ≤ ∫ t in (a * u)..a, Real.exp (-t) / t :=
      intervalIntegral.integral_nonneg hle.le fun t ht =>
        div_nonneg (Real.exp_pos _).le (lt_of_lt_of_le (mul_pos ha hu) ht.1).le
    rw [abs_of_nonneg hnn]
    have hbound : (∫ t in (a * u)..a, Real.exp (-t) / t) ≤ ∫ t in (a * u)..a, (1 : ℝ) / t := by
      refine intervalIntegral.integral_mono_on hle.le
        ((ContinuousOn.div (by fun_prop) continuousOn_id fun t ht =>
          (lt_of_lt_of_le (mul_pos ha hu) (Set.uIcc_of_le hle.le ▸ ht).1).ne').intervalIntegrable)
        ((ContinuousOn.div continuousOn_const continuousOn_id fun t ht =>
          (lt_of_lt_of_le (mul_pos ha hu) (Set.uIcc_of_le hle.le ▸ ht).1).ne').intervalIntegrable)
        fun t ht => ?_
      have htpos : 0 < t := lt_of_lt_of_le (mul_pos ha hu) ht.1
      exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith)) htpos.le
    have hlog' : (∫ t in (a * u)..a, (1 : ℝ) / t) = -Real.log u := by
      rw [intervalIntegral.integral_symm, hlog]
    rw [hlog'] at hbound
    exact hbound.trans (neg_le_abs _)

omit [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] in
lemma abs_frul_le {ε R u : ℝ} (hε : 0 < ε) (hR : 0 < R) (hu : 0 < u) :
    |frul ε R u| ≤ 2 * |Real.log u| := by
  rw [frul_split hε hR hu]
  calc |(∫ t in ε..(ε * u), Real.exp (-t) / t) - (∫ t in R..(R * u), Real.exp (-t) / t)|
      ≤ |∫ t in ε..(ε * u), Real.exp (-t) / t| + |∫ t in R..(R * u), Real.exp (-t) / t| :=
        abs_sub _ _
    _ ≤ |Real.log u| + |Real.log u| :=
        add_le_add (abs_integral_exp_div_le hε hu) (abs_integral_exp_div_le hR hu)
    _ = 2 * |Real.log u| := by ring

omit [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] in
lemma tendsto_frul {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ => frul (1 / (n + 1 : ℝ)) (n + 1 : ℝ) u) atTop (𝓝 (Real.log u)) := by
  have hterm1 : Tendsto (fun n : ℕ =>
      ∫ t in (1 / (n + 1 : ℝ))..((1 / (n + 1 : ℝ)) * u), Real.exp (-t) / t)
      atTop (𝓝 (Real.log u)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hex : ∃ N : ℕ, |u - 1| / (N + 1 : ℝ) < δ := by
      obtain ⟨N, hN⟩ := exists_nat_gt (|u - 1| / δ)
      refine ⟨N, ?_⟩
      have hN1 : (0 : ℝ) < (N + 1 : ℝ) := by positivity
      rw [div_lt_iff₀ hN1]
      have h1 := (div_lt_iff₀ hδ).mp hN
      nlinarith
    obtain ⟨N, hN⟩ := hex
    refine ⟨N, fun n hn => ?_⟩
    set ε : ℝ := 1 / (n + 1 : ℝ)
    have hε : 0 < ε := by positivity
    have hlog : (∫ t in ε..(ε * u), (1 : ℝ) / t) = Real.log u := by
      have h1 := integral_one_div_of_pos hε (mul_pos hε hu)
      rwa [mul_div_cancel_left₀ u hε.ne'] at h1
    have hcont1 : ContinuousOn (fun t : ℝ => Real.exp (-t) / t) (Set.uIcc ε (ε * u)) :=
      ContinuousOn.div (by fun_prop) continuousOn_id fun t ht =>
        (lt_of_lt_of_le (lt_min hε (mul_pos hε hu)) ht.1).ne'
    have hcont2 : ContinuousOn (fun t : ℝ => (1 : ℝ) / t) (Set.uIcc ε (ε * u)) :=
      ContinuousOn.div continuousOn_const continuousOn_id fun t ht =>
        (lt_of_lt_of_le (lt_min hε (mul_pos hε hu)) ht.1).ne'
    rw [Real.dist_eq, ← hlog, ← intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable]
    have hbd : ∀ t ∈ Set.uIoc ε (ε * u), ‖Real.exp (-t) / t - 1 / t‖ ≤ 1 := by
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le (lt_min hε (mul_pos hε hu)) (Set.uIoc_subset_uIcc ht).1
      rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos htpos]
      have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      rw [abs_of_nonpos (by linarith), div_le_one htpos]
      linarith
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs] at hint_le
    calc |∫ t in ε..(ε * u), (Real.exp (-t) / t - 1 / t)|
        ≤ 1 * |ε * u - ε| := hint_le
      _ = ε * |u - 1| := by
          rw [one_mul, show ε * u - ε = ε * (u - 1) by ring, abs_mul, abs_of_pos hε]
      _ = |u - 1| / (n + 1 : ℝ) := by dsimp [ε]; ring
      _ ≤ |u - 1| / (N + 1 : ℝ) := by
          apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          exact_mod_cast Nat.add_le_add_right hn 1
      _ < δ := hN
  have hterm2 : Tendsto (fun n : ℕ =>
      ∫ t in (n + 1 : ℝ)..((n + 1 : ℝ) * u), Real.exp (-t) / t) atTop (𝓝 0) := by
    have hdom : ∀ n : ℕ, ‖∫ t in (n + 1 : ℝ)..((n + 1 : ℝ) * u), Real.exp (-t) / t‖ ≤
        Real.exp (-((n + 1 : ℝ) * min 1 u)) * |Real.log u| := by
      intro n
      set R : ℝ := n + 1
      have hR : 0 < R := by positivity
      have hlog : (∫ t in R..(R * u), (1 : ℝ) / t) = Real.log u := by
        have h1 := integral_one_div_of_pos hR (mul_pos hR hu)
        rwa [mul_div_cancel_left₀ u hR.ne'] at h1
      rw [Real.norm_eq_abs]
      by_cases hle : R ≤ R * u
      · have hnn : 0 ≤ ∫ t in R..(R * u), Real.exp (-t) / t :=
          intervalIntegral.integral_nonneg hle fun t ht =>
            div_nonneg (Real.exp_pos _).le (lt_of_lt_of_le hR ht.1).le
        rw [abs_of_nonneg hnn]
        have hbd : (∫ t in R..(R * u), Real.exp (-t) / t) ≤
            ∫ t in R..(R * u), Real.exp (-(R * min 1 u)) * ((1 : ℝ) / t) := by
          refine intervalIntegral.integral_mono_on hle
            ((ContinuousOn.div (by fun_prop) continuousOn_id fun t ht =>
              (lt_of_lt_of_le hR (Set.uIcc_of_le hle ▸ ht).1).ne').intervalIntegrable)
            (((ContinuousOn.div continuousOn_const continuousOn_id fun t ht =>
              (lt_of_lt_of_le hR (Set.uIcc_of_le hle ▸ ht).1).ne').const_mul _).intervalIntegrable)
            fun t ht => ?_
          have htpos : 0 < t := lt_of_lt_of_le hR ht.1
          have htge : R * min 1 u ≤ t :=
            le_trans (mul_le_of_le_one_right hR.le (min_le_left 1 u)) ht.1
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) htpos.le
        rw [intervalIntegral.integral_const_mul, hlog] at hbd
        exact hbd.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le)
      · push Not at hle
        rw [intervalIntegral.integral_symm, abs_neg]
        have hnn : 0 ≤ ∫ t in (R * u)..R, Real.exp (-t) / t :=
          intervalIntegral.integral_nonneg hle.le fun t ht =>
            div_nonneg (Real.exp_pos _).le (lt_of_lt_of_le (mul_pos hR hu) ht.1).le
        rw [abs_of_nonneg hnn]
        have hbd : (∫ t in (R * u)..R, Real.exp (-t) / t) ≤
            ∫ t in (R * u)..R, Real.exp (-(R * min 1 u)) * ((1 : ℝ) / t) := by
          refine intervalIntegral.integral_mono_on hle.le
            ((ContinuousOn.div (by fun_prop) continuousOn_id fun t ht =>
              (lt_of_lt_of_le (mul_pos hR hu) (Set.uIcc_of_le hle.le ▸ ht).1).ne').intervalIntegrable)
            (((ContinuousOn.div continuousOn_const continuousOn_id fun t ht =>
              (lt_of_lt_of_le (mul_pos hR hu) (Set.uIcc_of_le hle.le ▸ ht).1).ne').const_mul _).intervalIntegrable)
            fun t ht => ?_
          have htpos : 0 < t := lt_of_lt_of_le (mul_pos hR hu) ht.1
          have htge : R * min 1 u ≤ t :=
            le_trans (mul_le_mul_of_nonneg_left (min_le_right 1 u) hR.le) ht.1
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) htpos.le
        have hlog' : (∫ t in (R * u)..R, (1 : ℝ) / t) = -Real.log u := by
          rw [intervalIntegral.integral_symm, hlog]
        rw [intervalIntegral.integral_const_mul, hlog'] at hbd
        exact hbd.trans (mul_le_mul_of_nonneg_left (neg_le_abs _) (Real.exp_pos _).le)
    refine squeeze_zero_norm hdom ?_
    have hlim : Tendsto (fun n : ℕ => Real.exp (-((n + 1 : ℝ) * min 1 u))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
      exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
        (lt_min zero_lt_one hu)
    simpa using hlim.mul_const |Real.log u|
  have hsub := hterm1.sub hterm2
  rw [sub_zero] at hsub
  refine hsub.congr fun n => (frul_split (by positivity) (by positivity) hu).symm

omit [Fintype I] [DecidableEq I] in
/-- Joint Laplace transform of two unit complex Gaussian linear forms. -/
lemma joint_laplace_pair (u₁ u₂ : E → ℂ) (hu₁ : radiusSq u₁ = 1) (hu₂ : radiusSq u₂ = 1)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∫ z : E → ℂ, gauss z * Real.exp (-(x * ‖herm u₁ z‖ ^ 2 + y * ‖herm u₂ z‖ ^ 2))) =
      ((1 + x) * (1 + y) - ‖herm u₁ u₂‖ ^ 2 * x * y)⁻¹ := by
  let v : Fin 2 → E → ℂ := ![u₁, u₂]
  let M : Matrix (Fin 2) (Fin 2) ℂ := fun i j => herm (v i) (v j)
  have hv : ∀ i j, M i j = ∑ k, star (v i k) * v j k := fun _ _ => rfl
  let yvec : Fin 2 → ℝ := ![Real.log x, Real.log y]
  have hgauss := (posDef_gaussian_integral (Hmat_posDef v yvec)).2
  have hfun : (fun z : E → ℂ => gauss z * Real.exp (-(x * ‖herm u₁ z‖ ^ 2 + y * ‖herm u₂ z‖ ^ 2))) =
      fun z : E → ℂ => Real.exp (-(herm z (Hmat v yvec *ᵥ z)).re) / π ^ Fintype.card E := by
    funext z
    rw [Hmat_quad v yvec z, Fin.sum_univ_two]
    dsimp [v, yvec]
    rw [Real.exp_log hx, Real.exp_log hy, gauss_radius, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2; ring
  rw [hfun, hgauss]
  change (Hdet v yvec)⁻¹ = _
  congr 1
  rw [Hdet_eq_gram v hv yvec, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Fin.sum_univ_two, Fin.isValue, mul_ite, mul_zero,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
    add_zero, zero_add, yvec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.exp_log hx, Real.exp_log hy]
  have hM00 : M 0 0 = 1 := by
    change herm u₁ u₁ = 1; rw [herm_self, hu₁, Complex.ofReal_one]
  have hM11 : M 1 1 = 1 := by
    change herm u₂ u₂ = 1; rw [herm_self, hu₂, Complex.ofReal_one]
  have hM01 : M 0 1 * M 1 0 = ((‖herm u₁ u₂‖ ^ 2 : ℝ) : ℂ) := by
    change herm u₁ u₂ * herm u₂ u₁ = _
    rw [← herm_star u₁ u₂, mul_comm, norm_square]
  rw [hM00, hM11, one_mul, one_mul]
  have hprod : (M 0 1 * (y : ℂ)) * (M 1 0 * (x : ℂ)) =
      ((‖herm u₁ u₂‖ ^ 2 * x * y : ℝ) : ℂ) := by
    calc (M 0 1 * (y : ℂ)) * (M 1 0 * (x : ℂ))
        = (M 0 1 * M 1 0) * ((x : ℂ) * (y : ℂ)) := by ring
      _ = ((‖herm u₁ u₂‖ ^ 2 : ℝ) : ℂ) * ((x : ℂ) * (y : ℂ)) := by rw [hM01]
      _ = ((‖herm u₁ u₂‖ ^ 2 * x * y : ℝ) : ℂ) := by push_cast; ring
  rw [hprod]
  have h1 : ((1 : ℂ) + (x : ℂ)) * ((1 : ℂ) + (y : ℂ)) - ((‖herm u₁ u₂‖ ^ 2 * x * y : ℝ) : ℂ) =
      (((1 + x) * (1 + y) - ‖herm u₁ u₂‖ ^ 2 * x * y : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.ofReal_re]

omit [Fintype I] [DecidableEq I] in
/-- Marginal Laplace transform of one unit complex Gaussian linear form. -/
lemma single_laplace (u : E → ℂ) (hu : radiusSq u = 1) {x : ℝ} (hx : 0 < x) :
    (∫ z : E → ℂ, gauss z * Real.exp (-(x * ‖herm u z‖ ^ 2))) = (1 + x)⁻¹ := by
  let v : Unit → E → ℂ := fun _ => u
  let M : Matrix Unit Unit ℂ := fun _ _ => 1
  have hv : ∀ i j : Unit, M i j = ∑ k, star (v i k) * v j k := by
    intro i j; change (1 : ℂ) = herm u u; rw [herm_self, hu, Complex.ofReal_one]
  let yvec : Unit → ℝ := fun _ => Real.log x
  have hgauss := (posDef_gaussian_integral (Hmat_posDef v yvec)).2
  have hfun : (fun z : E → ℂ => gauss z * Real.exp (-(x * ‖herm u z‖ ^ 2))) =
      fun z : E → ℂ => Real.exp (-(herm z (Hmat v yvec *ᵥ z)).re) / π ^ Fintype.card E := by
    funext z
    rw [Hmat_quad v yvec z, Fintype.sum_unique]
    dsimp [v, yvec]
    rw [Real.exp_log hx, gauss_radius, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2; ring
  rw [hfun, hgauss]
  change (Hdet v yvec)⁻¹ = _
  congr 1
  rw [Hdet_eq_gram v hv yvec, Matrix.det_unique]
  rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_diagonal]
  simp [M, yvec, Real.exp_log hx]

omit [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] in
/-- Exact elementary integral `∫_ε^R x^k / (1 + x)^(k+2) dx = ((R/(1+R))^(k+1) - (ε/(1+ε))^(k+1)) / (k+1)`. -/
lemma integral_rat_pow_exact {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (k : ℕ) :
    (∫ x in ε..R, x ^ k / (1 + x) ^ (k + 2)) =
      ((R / (1 + R)) ^ (k + 1) - (ε / (1 + ε)) ^ (k + 1)) / (k + 1 : ℝ) := by
  let F : ℝ → ℝ := fun x => (x / (1 + x)) ^ (k + 1) / (k + 1 : ℝ)
  have hderiv : ∀ x ∈ Set.uIcc ε R, HasDerivAt F (x ^ k / (1 + x) ^ (k + 2)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le (lt_min hε hR) hx.1
    have h1x : 1 + x ≠ 0 := by linarith
    have hq : HasDerivAt (fun t : ℝ => t / (1 + t)) (1 / (1 + x) ^ 2) x := by
      have h := (hasDerivAt_id' x).fun_div ((hasDerivAt_id' x).const_add 1) h1x
      convert h using 1; field_simp [h1x]; ring
    have hp : HasDerivAt (fun t : ℝ => (t / (1 + t)) ^ (k + 1))
        ((k + 1 : ℝ) * (x / (1 + x)) ^ k * (1 / (1 + x) ^ 2)) x := by
      simpa using hq.fun_pow (k + 1)
    have hdiv := hp.div_const (k + 1 : ℝ)
    convert hdiv using 1
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    rw [div_pow, pow_add]
    field_simp [hk1, h1x]
  have hcont : ContinuousOn (fun x : ℝ => x ^ k / (1 + x) ^ (k + 2)) (Set.uIcc ε R) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    have hxpos : 0 < x := lt_of_lt_of_le (lt_min hε hR) hx.1
    positivity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hftc]; dsimp [F]; ring

omit [Fintype I] [DecidableEq I] in
lemma integrable_gauss_log_pow (u : E → ℂ) (hu : radiusSq u = 1) (k : ℕ) :
    Integrable (fun z : E → ℂ => gauss z * |Real.log (‖herm u z‖ ^ 2)| ^ k) := by
  let v : Unit → E → ℂ := fun _ => u
  let M : Matrix Unit Unit ℂ := fun _ _ => 1
  have hv : ∀ i j : Unit, M i j = ∑ x, star (v i x) * v j x := by
    intro i j; change (1 : ℂ) = herm u u; rw [herm_self, hu, Complex.ofReal_one]
  have hd : PositiveDiag M := fun _ => by simp [M]
  have hts : tStar v (fun _ : Unit => (1 : ℝ)) = 1 := tStar_unit_one hu
  have hint_neg : Integrable (fun z : E → ℂ => gauss z * (‖herm u z‖ ^ 2) ^ (-(1 / 2 : ℝ))) := by
    have h := (ray_integrable_iff v hv hd (α := fun _ => 1) (fun _ => zero_lt_one) (-(1 / 2 : ℝ))).mpr
      (by rw [hts]; norm_num)
    have hfun : productWeight v (fun _ => -(1 / 2 : ℝ) * (1 : ℝ)) =
        fun z => gauss z * (‖herm u z‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
      funext z; unfold productWeight; simp [v]
    rwa [hfun] at h
  have hint_pos : Integrable (fun z : E → ℂ => gauss z * (‖herm u z‖ ^ 2) ^ ((1 / 2 : ℝ))) := by
    have h := (ray_integrable_iff v hv hd (α := fun _ => 1) (fun _ => zero_lt_one) (1 / 2 : ℝ)).mpr
      (by rw [hts]; norm_num)
    have hfun : productWeight v (fun _ => (1 / 2 : ℝ) * (1 : ℝ)) =
        fun z => gauss z * (‖herm u z‖ ^ 2) ^ ((1 / 2 : ℝ)) := by
      funext z; unfold productWeight; simp [v]
    rwa [hfun] at h
  obtain ⟨K, _, hK⟩ := abs_pow_mul_exp_neg_bound (c := 1 / 2) (by norm_num) k
  have hmeas : AEStronglyMeasurable
      (fun z : E → ℂ => gauss z * |Real.log (‖herm u z‖ ^ 2)| ^ k) volume := by
    have hcont_h : Continuous (fun z : E → ℂ => ‖herm u z‖ ^ 2) := by
      unfold herm; fun_prop
    exact ((gauss_continuous' (E := E)).measurable.mul
      (((Real.measurable_log.comp hcont_h.measurable).abs).pow_const k)).aestronglyMeasurable
  refine ((hint_neg.add hint_pos).const_mul (K * 2 ^ k)).mono' hmeas ?_
  have hae : ∀ᵐ z : E → ℂ ∂volume, herm u z ≠ 0 := by
    have := all_nonzero v hv hd
    filter_upwards [this] with z hz; exact hz ()
  filter_upwards [hae] with z hz
  have hx : 0 < ‖herm u z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  rw [Real.norm_of_nonneg (mul_nonneg (gauss_nonneg z) (pow_nonneg (abs_nonneg _) k))]
  dsimp only [Pi.add_apply]
  rw [← mul_add, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (gauss_nonneg z)
  set t := Real.log (‖herm u z‖ ^ 2)
  have hbd := hK (t / 2)
  have h1 : |t| ^ k ≤ 2 ^ k * K * Real.exp (1 / 2 * |t| / 2) := by
    have hrew : |t / 2| = |t| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hrew, div_pow] at hbd
    have h2 : |t| ^ k * Real.exp (-(1 / 2) * (|t| / 2)) ≤ 2 ^ k * K * Real.exp (-(1 / 2 / 2) * (|t| / 2)) := by
      have := mul_le_mul_of_nonneg_left hbd (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k)
      have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      calc |t| ^ k * Real.exp (-(1 / 2) * (|t| / 2))
          = 2 ^ k * (|t| ^ k / 2 ^ k * Real.exp (-(1 / 2) * (|t| / 2))) := by field_simp [h2ne]
        _ ≤ 2 ^ k * (K * Real.exp (-(1 / 2 / 2) * (|t| / 2))) := this
        _ = 2 ^ k * K * Real.exp (-(1 / 2 / 2) * (|t| / 2)) := by ring
    have hexp_pos : 0 < Real.exp (1 / 2 * (|t| / 2)) := Real.exp_pos _
    have h3 := mul_le_mul_of_nonneg_right h2 hexp_pos.le
    rw [mul_assoc, ← Real.exp_add] at h3
    have hzero : -(1 / 2) * (|t| / 2) + 1 / 2 * (|t| / 2) = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one, mul_assoc, ← Real.exp_add] at h3
    have hle_exp : Real.exp (-(1 / 2 / 2) * (|t| / 2) + 1 / 2 * (|t| / 2)) ≤ Real.exp (1 / 2 * |t| / 2) := by
      apply Real.exp_le_exp.mpr; linarith [abs_nonneg t]
    exact h3.trans (mul_le_mul_of_nonneg_left hle_exp (by positivity))
  have hexp_le : Real.exp (1 / 2 * |t| / 2) ≤ (‖herm u z‖ ^ 2) ^ (-(1 / 2 : ℝ)) + (‖herm u z‖ ^ 2) ^ ((1 / 2 : ℝ)) := by
    rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx]
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht]
      have : Real.exp (1 / 2 * t / 2) ≤ Real.exp (t * (1 / 2)) := Real.exp_le_exp.mpr (by linarith)
      linarith [Real.exp_pos (t * -(1 / 2))]
    · push Not at ht
      rw [abs_of_neg ht]
      have : Real.exp (1 / 2 * -t / 2) ≤ Real.exp (t * -(1 / 2)) := Real.exp_le_exp.mpr (by linarith)
      linarith [Real.exp_pos (t * (1 / 2))]
  calc |t| ^ k ≤ 2 ^ k * K * Real.exp (1 / 2 * |t| / 2) := h1
    _ ≤ 2 ^ k * K * ((‖herm u z‖ ^ 2) ^ (-(1 / 2 : ℝ)) + (‖herm u z‖ ^ 2) ^ ((1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = K * 2 ^ k * ((‖herm u z‖ ^ 2) ^ (-(1 / 2 : ℝ)) + (‖herm u z‖ ^ 2) ^ ((1 / 2 : ℝ))) := by ring

omit [Fintype I] [DecidableEq I] [DecidableEq E] in
/-- Exact dilogarithm covariance of logarithms of two unit complex Gaussian forms (`eq:origin`). -/
theorem cov_log_pair [Nonempty E] (u₁ u₂ : E → ℂ) (hu₁ : radiusSq u₁ = 1) (hu₂ : radiusSq u₂ = 1) :
    let μ₁ := ∫ z : E → ℂ, gauss z * Real.log (‖herm u₁ z‖ ^ 2)
    let μ₂ := ∫ z : E → ℂ, gauss z * Real.log (‖herm u₂ z‖ ^ 2)
    let q := ‖herm u₁ u₂‖ ^ 2
    (∫ z : E → ℂ, gauss z * ((Real.log (‖herm u₁ z‖ ^ 2) - μ₁) * (Real.log (‖herm u₂ z‖ ^ 2) - μ₂))) =
      ∑' k : ℕ, q ^ (k + 1) / ((k + 1 : ℝ) ^ 2) := by
  intro μ₁ μ₂ q
  have hq_nn : 0 ≤ q := sq_nonneg _
  have hq_le1 : q ≤ 1 := by
    have := herm_cs' u₁ u₂; rw [hu₁, hu₂, mul_one] at this; exact this
  have hmeas_l1 : Measurable (fun z : E → ℂ => Real.log (‖herm u₁ z‖ ^ 2)) :=
    Real.measurable_log.comp (by unfold herm; fun_prop : Continuous fun z : E → ℂ => ‖herm u₁ z‖ ^ 2).measurable
  have hmeas_l2 : Measurable (fun z : E → ℂ => Real.log (‖herm u₂ z‖ ^ 2)) :=
    Real.measurable_log.comp (by unfold herm; fun_prop : Continuous fun z : E → ℂ => ‖herm u₂ z‖ ^ 2).measurable
  have hint_l1l2_abs : Integrable (fun z : E → ℂ =>
      gauss z * (|Real.log (‖herm u₁ z‖ ^ 2)| * |Real.log (‖herm u₂ z‖ ^ 2)|)) := by
    refine (((integrable_gauss_log_pow u₁ hu₁ 2).add (integrable_gauss_log_pow u₂ hu₂ 2)).const_mul (1 / 2 : ℝ)).mono'
      ((gauss_continuous' (E := E)).measurable.mul (hmeas_l1.abs.mul hmeas_l2.abs)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gauss_nonneg z) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))]
    dsimp only [Pi.add_apply]
    have hab := two_mul_le_add_sq |Real.log (‖herm u₁ z‖ ^ 2)| |Real.log (‖herm u₂ z‖ ^ 2)|
    nlinarith [gauss_nonneg z]
  have htrunc (ε R : ℝ) (hε : 0 < ε) (hεR : ε < R) :
      let f₁ (z : E → ℂ) := frul ε R (‖herm u₁ z‖ ^ 2)
      let f₂ (z : E → ℂ) := frul ε R (‖herm u₂ z‖ ^ 2)
      let m₁ := ∫ z : E → ℂ, gauss z * f₁ z
      let m₂ := ∫ z : E → ℂ, gauss z * f₂ z
      (∫ z : E → ℂ, gauss z * ((f₁ z - m₁) * (f₂ z - m₂))) =
        ∑' k : ℕ, q ^ (k + 1) * (((R / (1 + R)) ^ (k + 1) - (ε / (1 + ε)) ^ (k + 1)) / (k + 1 : ℝ)) ^ 2 := by
    intro f₁ f₂ m₁ m₂
    have hR : 0 < R := hε.trans hεR
    have hcentered (u : E → ℂ) (hu : radiusSq u = 1) :
        let f (z : E → ℂ) := frul ε R (‖herm u z‖ ^ 2)
        let m := ∫ z : E → ℂ, gauss z * f z
        ∀ z : E → ℂ, f z - m =
          ∫ x in Set.Ioo ε R, ((1 + x)⁻¹ - Real.exp (-x * ‖herm u z‖ ^ 2)) / x := by
      intro f m z
      have hfu (z' : E → ℂ) : f z' =
          ∫ x in Set.Ioo ε R, (Real.exp (-x) - Real.exp (-x * ‖herm u z'‖ ^ 2)) / x := by
        dsimp [f, frul]
        rw [intervalIntegral.integral_of_le hεR.le, ← integral_Ioc_eq_integral_Ioo]
      have hint_2d : Integrable (fun p : (E → ℂ) × ℝ =>
          gauss p.1 * ((Real.exp (-p.2) - Real.exp (-p.2 * ‖herm u p.1‖ ^ 2)) / p.2))
          (volume.prod (volume.restrict (Set.Ioo ε R))) := by
        have hdom : Integrable (fun p : (E → ℂ) × ℝ => (2 / ε) * gauss p.1)
            (volume.prod (volume.restrict (Set.Ioo ε R))) := by
          have hg : Integrable (fun z' : E → ℂ => (2 / ε) * gauss z') volume :=
            (gauss_integrable' (E := E)).const_mul (2 / ε)
          have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioo ε R)) := by
            have : IsFiniteMeasure (volume.restrict (Set.Ioo ε R)) :=
              ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
            exact integrable_const _
          simpa using hg.mul_prod h1
        refine hdom.mono' ?_ ?_
        · have hcont : ContinuousOn (fun p : (E → ℂ) × ℝ =>
              gauss p.1 * ((Real.exp (-p.2) - Real.exp (-p.2 * ‖herm u p.1‖ ^ 2)) / p.2))
              (Set.univ ×ˢ Set.Ioo ε R) := by
            refine ((gauss_continuous' (E := E)).comp continuous_fst).continuousOn.mul ?_
            refine ContinuousOn.div ?_ continuous_snd.continuousOn fun p hp => (hε.trans hp.2.1).ne'
            have h1 : Continuous (fun p : (E → ℂ) × ℝ => Real.exp (-p.2)) := by fun_prop
            have h2 : Continuous (fun p : (E → ℂ) × ℝ => Real.exp (-p.2 * ‖herm u p.1‖ ^ 2)) := by
              unfold herm; fun_prop
            exact (h1.sub h2).continuousOn
          have hmeas := hcont.aestronglyMeasurable (μ := volume.prod volume)
            (MeasurableSet.univ.prod measurableSet_Ioo)
          rw [← Measure.prod_restrict, Measure.restrict_univ] at hmeas
          exact hmeas
        · have hae : ∀ᵐ p : (E → ℂ) × ℝ ∂(volume.prod (volume.restrict (Set.Ioo ε R))), p.2 ∈ Set.Ioo ε R := by
            rw [← Measure.restrict_univ (μ := (volume : Measure (E → ℂ))), Measure.prod_restrict]
            exact (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)).mono fun p hp => hp.2
          filter_upwards [hae] with p hp
          have hxpos : 0 < p.2 := hε.trans hp.1
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss_nonneg p.1), abs_div, abs_of_pos hxpos]
          have hnum : |Real.exp (-p.2) - Real.exp (-p.2 * ‖herm u p.1‖ ^ 2)| ≤ 2 := by
            have h1 : Real.exp (-p.2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have h2 : Real.exp (-p.2 * ‖herm u p.1‖ ^ 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖herm u p.1‖])
            rw [abs_le]; constructor <;> linarith [Real.exp_pos (-p.2), Real.exp_pos (-p.2 * ‖herm u p.1‖ ^ 2)]
          calc gauss p.1 * (|Real.exp (-p.2) - Real.exp (-p.2 * ‖herm u p.1‖ ^ 2)| / p.2)
              ≤ gauss p.1 * (2 / ε) := by
                apply mul_le_mul_of_nonneg_left _ (gauss_nonneg p.1)
                exact (div_le_div_of_nonneg_right hnum hxpos.le).trans
                  (div_le_div_of_nonneg_left (by norm_num) hε hp.1.le)
            _ = (2 / ε) * gauss p.1 := by ring
      have hm_eq : m = ∫ x in Set.Ioo ε R, (Real.exp (-x) - (1 + x)⁻¹) / x := by
        dsimp [m]
        simp_rw [hfu, ← integral_const_mul]
        rw [← integral_prod _ hint_2d, integral_prod_symm _ hint_2d]
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
        have hxpos : 0 < x := hε.trans hx.1
        have hrew : (fun z' : E → ℂ => gauss z' * ((Real.exp (-x) - Real.exp (-x * ‖herm u z'‖ ^ 2)) / x)) =
            fun z' => (Real.exp (-x) / x) * gauss z' - (1 / x) * (gauss z' * Real.exp (-(x * ‖herm u z'‖ ^ 2))) := by
          funext z'; have : -x * ‖herm u z'‖ ^ 2 = -(x * ‖herm u z'‖ ^ 2) := by ring
          rw [this]; ring
        have hint_g2 : Integrable (fun z' : E → ℂ => gauss z' * Real.exp (-(x * ‖herm u z'‖ ^ 2))) := by
          refine (gauss_integrable' (E := E)).mono' ((gauss_continuous' (E := E)).mul (by unfold herm; fun_prop)).aestronglyMeasurable
            (Eventually.of_forall fun z' => ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (gauss_nonneg z') (Real.exp_pos _).le)]
          nlinarith [gauss_nonneg z', Real.exp_le_one_iff.mpr (show -(x * ‖herm u z'‖ ^ 2) ≤ 0 by nlinarith [sq_nonneg ‖herm u z'‖])]
        rw [hrew, integral_sub ((gauss_integrable' (E := E)).const_mul _) (hint_g2.const_mul _),
          integral_const_mul, integral_const_mul, gauss_total E, single_laplace u hu hxpos]
        ring
      rw [hfu z, hm_eq]
      have hint_a : IntegrableOn (fun x : ℝ => (Real.exp (-x) - Real.exp (-x * ‖herm u z‖ ^ 2)) / x) (Set.Ioo ε R) :=
        (ContinuousOn.div (by fun_prop) continuousOn_id fun x hx => (lt_of_lt_of_le hε hx.1).ne').integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hint_b : IntegrableOn (fun x : ℝ => (Real.exp (-x) - (1 + x)⁻¹) / x) (Set.Ioo ε R) :=
        (ContinuousOn.div (ContinuousOn.sub (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) fun x hx => by linarith [hx.1]))
          continuousOn_id fun x hx => (lt_of_lt_of_le hε hx.1).ne').integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      rw [← integral_sub hint_a hint_b]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ => by ring
    let μI : Measure ℝ := volume.restrict (Set.Ioo ε R)
    have hμI_fin : IsFiniteMeasure μI :=
      ⟨by rw [show μI Set.univ = volume (Set.Ioo ε R) from Measure.restrict_apply_univ (Set.Ioo ε R), Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    let K3 : (E → ℂ) × (ℝ × ℝ) → ℝ := fun p =>
      gauss p.1 * (((1 + p.2.1)⁻¹ - Real.exp (-p.2.1 * ‖herm u₁ p.1‖ ^ 2)) / p.2.1 *
        (((1 + p.2.2)⁻¹ - Real.exp (-p.2.2 * ‖herm u₂ p.1‖ ^ 2)) / p.2.2))
    have hint_K3 : Integrable K3 (volume.prod (μI.prod μI)) := by
      have hdom : Integrable (fun p : (E → ℂ) × (ℝ × ℝ) => (4 / ε ^ 2) * gauss p.1)
          (volume.prod (μI.prod μI)) := by
        have hg : Integrable (fun z : E → ℂ => (4 / ε ^ 2) * gauss z) volume :=
          (gauss_integrable' (E := E)).const_mul _
        have h1 : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) (μI.prod μI) := integrable_const 1
        simpa using hg.mul_prod h1
      refine hdom.mono' ?_ ?_
      · have hcont : ContinuousOn K3 (Set.univ ×ˢ (Set.Ioo ε R ×ˢ Set.Ioo ε R)) := by
          dsimp [K3]
          refine ((gauss_continuous' (E := E)).comp continuous_fst).continuousOn.mul (ContinuousOn.mul ?_ ?_)
          · refine ContinuousOn.div ?_ (continuous_fst.comp continuous_snd).continuousOn fun p hp => (hε.trans hp.2.1.1).ne'
            have h1 : ContinuousOn (fun p : (E → ℂ) × (ℝ × ℝ) => (1 + p.2.1)⁻¹) (Set.univ ×ˢ (Set.Ioo ε R ×ˢ Set.Ioo ε R)) :=
              ContinuousOn.inv₀ (by fun_prop) fun p hp => by linarith [hp.2.1.1]
            have h2 : Continuous (fun p : (E → ℂ) × (ℝ × ℝ) => Real.exp (-p.2.1 * ‖herm u₁ p.1‖ ^ 2)) := by
              unfold herm; fun_prop
            exact h1.sub h2.continuousOn
          · refine ContinuousOn.div ?_ (continuous_snd.comp continuous_snd).continuousOn fun p hp => (hε.trans hp.2.2.1).ne'
            have h1 : ContinuousOn (fun p : (E → ℂ) × (ℝ × ℝ) => (1 + p.2.2)⁻¹) (Set.univ ×ˢ (Set.Ioo ε R ×ˢ Set.Ioo ε R)) :=
              ContinuousOn.inv₀ (by fun_prop) fun p hp => by linarith [hp.2.2.1]
            have h2 : Continuous (fun p : (E → ℂ) × (ℝ × ℝ) => Real.exp (-p.2.2 * ‖herm u₂ p.1‖ ^ 2)) := by
              unfold herm; fun_prop
            exact h1.sub h2.continuousOn
        have hmeas := hcont.aestronglyMeasurable (μ := volume.prod (volume.prod volume))
          (MeasurableSet.univ.prod (measurableSet_Ioo.prod measurableSet_Ioo))
        rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ] at hmeas
        exact hmeas
      · have hae : ∀ᵐ p : (E → ℂ) × (ℝ × ℝ) ∂(volume.prod (μI.prod μI)),
            p.2.1 ∈ Set.Ioo ε R ∧ p.2.2 ∈ Set.Ioo ε R := by
          rw [← Measure.restrict_univ (μ := (volume : Measure (E → ℂ))),
            show μI.prod μI = (volume.prod volume).restrict (Set.Ioo ε R ×ˢ Set.Ioo ε R) from
              Measure.prod_restrict (Set.Ioo ε R) (Set.Ioo ε R),
            Measure.prod_restrict]
          exact (ae_restrict_mem (MeasurableSet.univ.prod (measurableSet_Ioo.prod measurableSet_Ioo))).mono fun p hp => hp.2
        filter_upwards [hae] with p ⟨hx, hy⟩
        have hxp : 0 < p.2.1 := hε.trans hx.1
        have hyp : 0 < p.2.2 := hε.trans hy.1
        dsimp [K3]
        rw [abs_mul, abs_of_nonneg (gauss_nonneg p.1), abs_mul,
          abs_div, abs_div, abs_of_pos hxp, abs_of_pos hyp]
        have hb1 : |(1 + p.2.1)⁻¹ - Real.exp (-p.2.1 * ‖herm u₁ p.1‖ ^ 2)| ≤ 2 := by
          have h1 : (1 + p.2.1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          have h2 : Real.exp (-p.2.1 * ‖herm u₁ p.1‖ ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖herm u₁ p.1‖])
          rw [abs_le]; constructor <;> linarith [inv_pos.mpr (show 0 < 1 + p.2.1 by linarith), Real.exp_pos (-p.2.1 * ‖herm u₁ p.1‖ ^ 2)]
        have hb2 : |(1 + p.2.2)⁻¹ - Real.exp (-p.2.2 * ‖herm u₂ p.1‖ ^ 2)| ≤ 2 := by
          have h1 : (1 + p.2.2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          have h2 : Real.exp (-p.2.2 * ‖herm u₂ p.1‖ ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖herm u₂ p.1‖])
          rw [abs_le]; constructor <;> linarith [inv_pos.mpr (show 0 < 1 + p.2.2 by linarith), Real.exp_pos (-p.2.2 * ‖herm u₂ p.1‖ ^ 2)]
        have hd1 : |(1 + p.2.1)⁻¹ - Real.exp (-p.2.1 * ‖herm u₁ p.1‖ ^ 2)| / p.2.1 ≤ 2 / ε :=
          (div_le_div_of_nonneg_right hb1 hxp.le).trans (div_le_div_of_nonneg_left (by norm_num) hε hx.1.le)
        have hd2 : |(1 + p.2.2)⁻¹ - Real.exp (-p.2.2 * ‖herm u₂ p.1‖ ^ 2)| / p.2.2 ≤ 2 / ε :=
          (div_le_div_of_nonneg_right hb2 hyp.le).trans (div_le_div_of_nonneg_left (by norm_num) hε hy.1.le)
        calc gauss p.1 * (_ * _) ≤ gauss p.1 * ((2 / ε) * (2 / ε)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hd1 hd2 (by positivity) (by positivity)) (gauss_nonneg p.1)
          _ = (4 / ε ^ 2) * gauss p.1 := by ring
    have hcov_eq : (∫ z : E → ℂ, gauss z * ((f₁ z - m₁) * (f₂ z - m₂))) =
        ∫ xy : ℝ × ℝ,
          ((((1 + xy.1) * (1 + xy.2) - q * xy.1 * xy.2)⁻¹ - ((1 + xy.1) * (1 + xy.2))⁻¹) / (xy.1 * xy.2))
          ∂(μI.prod μI) := by
      have h1 : (∫ z : E → ℂ, gauss z * ((f₁ z - m₁) * (f₂ z - m₂))) =
          ∫ z : E → ℂ, ∫ xy : ℝ × ℝ, K3 (z, xy) ∂(μI.prod μI) := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only [f₁, f₂, m₁, m₂]
        rw [hcentered u₁ hu₁ z, hcentered u₂ hu₂ z]
        dsimp [K3, μI]
        rw [integral_const_mul]
        congr 1
        exact (integral_prod_mul (μ := volume.restrict (Set.Ioo ε R)) (ν := volume.restrict (Set.Ioo ε R))
          (f := fun x : ℝ => ((1 + x)⁻¹ - Real.exp (-x * ‖herm u₁ z‖ ^ 2)) / x)
          (g := fun y : ℝ => ((1 + y)⁻¹ - Real.exp (-y * ‖herm u₂ z‖ ^ 2)) / y)).symm
      rw [h1, ← integral_prod _ hint_K3, integral_prod_symm _ hint_K3]
      refine integral_congr_ae ?_
      have hae : ∀ᵐ xy : ℝ × ℝ ∂(μI.prod μI), xy.1 ∈ Set.Ioo ε R ∧ xy.2 ∈ Set.Ioo ε R := by
        rw [show μI.prod μI = (volume.prod volume).restrict (Set.Ioo ε R ×ˢ Set.Ioo ε R) from
          Measure.prod_restrict (Set.Ioo ε R) (Set.Ioo ε R)]
        exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      filter_upwards [hae] with ⟨x, y⟩ ⟨hx, hy⟩
      have hxp : 0 < x := hε.trans hx.1
      have hyp : 0 < y := hε.trans hy.1
      dsimp [K3]
      have hrew : (fun z : E → ℂ => gauss z *
            (((1 + x)⁻¹ - Real.exp (-x * ‖herm u₁ z‖ ^ 2)) / x *
              (((1 + y)⁻¹ - Real.exp (-y * ‖herm u₂ z‖ ^ 2)) / y))) =
          fun z =>
            (((1 + x)⁻¹ * (1 + y)⁻¹ / (x * y)) * gauss z -
             ((1 + y)⁻¹ / (x * y)) * (gauss z * Real.exp (-(x * ‖herm u₁ z‖ ^ 2)))) -
            ((1 + x)⁻¹ / (x * y)) * (gauss z * Real.exp (-(y * ‖herm u₂ z‖ ^ 2))) +
            (1 / (x * y)) * (gauss z * Real.exp (-(x * ‖herm u₁ z‖ ^ 2 + y * ‖herm u₂ z‖ ^ 2))) := by
        funext z
        have he1 : Real.exp (-x * ‖herm u₁ z‖ ^ 2) = Real.exp (-(x * ‖herm u₁ z‖ ^ 2)) := by ring_nf
        have he2 : Real.exp (-y * ‖herm u₂ z‖ ^ 2) = Real.exp (-(y * ‖herm u₂ z‖ ^ 2)) := by ring_nf
        have he12 : Real.exp (-(x * ‖herm u₁ z‖ ^ 2)) * Real.exp (-(y * ‖herm u₂ z‖ ^ 2)) =
            Real.exp (-(x * ‖herm u₁ z‖ ^ 2 + y * ‖herm u₂ z‖ ^ 2)) := by rw [← Real.exp_add]; ring_nf
        rw [he1, he2, ← he12]; ring
      have hi1 : Integrable (fun z : E → ℂ => gauss z * Real.exp (-(x * ‖herm u₁ z‖ ^ 2))) := by
        refine (gauss_integrable' (E := E)).mono' ((gauss_continuous' (E := E)).mul (by unfold herm; fun_prop)).aestronglyMeasurable
          (Eventually.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (gauss_nonneg z) (Real.exp_pos _).le)]
        nlinarith [gauss_nonneg z, Real.exp_le_one_iff.mpr (show -(x * ‖herm u₁ z‖ ^ 2) ≤ 0 by nlinarith [sq_nonneg ‖herm u₁ z‖])]
      have hi2 : Integrable (fun z : E → ℂ => gauss z * Real.exp (-(y * ‖herm u₂ z‖ ^ 2))) := by
        refine (gauss_integrable' (E := E)).mono' ((gauss_continuous' (E := E)).mul (by unfold herm; fun_prop)).aestronglyMeasurable
          (Eventually.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (gauss_nonneg z) (Real.exp_pos _).le)]
        nlinarith [gauss_nonneg z, Real.exp_le_one_iff.mpr (show -(y * ‖herm u₂ z‖ ^ 2) ≤ 0 by nlinarith [sq_nonneg ‖herm u₂ z‖])]
      have hi12 : Integrable (fun z : E → ℂ => gauss z * Real.exp (-(x * ‖herm u₁ z‖ ^ 2 + y * ‖herm u₂ z‖ ^ 2))) := by
        refine (gauss_integrable' (E := E)).mono' ((gauss_continuous' (E := E)).mul (by unfold herm; fun_prop)).aestronglyMeasurable
          (Eventually.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (gauss_nonneg z) (Real.exp_pos _).le)]
        nlinarith [gauss_nonneg z, Real.exp_le_one_iff.mpr (show -(x * ‖herm u₁ z‖ ^ 2 + y * ‖herm u₂ z‖ ^ 2) ≤ 0 by nlinarith [sq_nonneg ‖herm u₁ z‖, sq_nonneg ‖herm u₂ z‖])]
      have hsub1 : Integrable (fun z : E → ℂ =>
          ((1 + x)⁻¹ * (1 + y)⁻¹ / (x * y)) * gauss z -
          ((1 + y)⁻¹ / (x * y)) * (gauss z * Real.exp (-(x * ‖herm u₁ z‖ ^ 2)))) :=
        ((gauss_integrable' (E := E)).const_mul _).sub (hi1.const_mul _)
      have hsub2 : Integrable (fun z : E → ℂ =>
          (((1 + x)⁻¹ * (1 + y)⁻¹ / (x * y)) * gauss z -
           ((1 + y)⁻¹ / (x * y)) * (gauss z * Real.exp (-(x * ‖herm u₁ z‖ ^ 2)))) -
          ((1 + x)⁻¹ / (x * y)) * (gauss z * Real.exp (-(y * ‖herm u₂ z‖ ^ 2)))) :=
        hsub1.sub (hi2.const_mul _)
      rw [hrew, integral_add hsub2 (hi12.const_mul _), integral_sub hsub1 (hi2.const_mul _),
        integral_sub ((gauss_integrable' (E := E)).const_mul _) (hi1.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        gauss_total E, single_laplace u₁ hu₁ hxp, single_laplace u₂ hu₂ hyp,
        joint_laplace_pair u₁ u₂ hu₁ hu₂ hxp hyp]
      have h1x : 1 + x ≠ 0 := by linarith
      have h1y : 1 + y ≠ 0 := by linarith
      field_simp [hxp.ne', hyp.ne', h1x, h1y]
      ring
    rw [hcov_eq]
    let term (k : ℕ) (xy : ℝ × ℝ) : ℝ :=
      q ^ (k + 1) * (xy.1 ^ k / (1 + xy.1) ^ (k + 2)) * (xy.2 ^ k / (1 + xy.2) ^ (k + 2))
    have hgeom : ∀ᵐ xy : ℝ × ℝ ∂(μI.prod μI),
        (((1 + xy.1) * (1 + xy.2) - q * xy.1 * xy.2)⁻¹ - ((1 + xy.1) * (1 + xy.2))⁻¹) / (xy.1 * xy.2) =
          ∑' k : ℕ, term k xy := by
      rw [show μI.prod μI = (volume.prod volume).restrict (Set.Ioo ε R ×ˢ Set.Ioo ε R) from
        Measure.prod_restrict (Set.Ioo ε R) (Set.Ioo ε R)]
      refine (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono fun ⟨x, y⟩ ⟨hx, hy⟩ => ?_
      have hxp : 0 < x := hε.trans hx.1
      have hyp : 0 < y := hε.trans hy.1
      have h1x : 0 < 1 + x := by linarith
      have h1y : 0 < 1 + y := by linarith
      let r : ℝ := q * (x / (1 + x)) * (y / (1 + y))
      have hr_nn : 0 ≤ r := by dsimp [r]; positivity
      have hrx : x / (1 + x) < 1 := (div_lt_one h1x).mpr (by linarith)
      have hry : y / (1 + y) < 1 := (div_lt_one h1y).mpr (by linarith)
      have hr_lt : r < 1 := by
        dsimp [r]
        have hxy_lt : x / (1 + x) * (y / (1 + y)) < 1 := by nlinarith [div_pos hxp h1x, div_pos hyp h1y]
        rw [mul_assoc]
        calc q * (x / (1 + x) * (y / (1 + y)))
            ≤ 1 * (x / (1 + x) * (y / (1 + y))) := mul_le_mul_of_nonneg_right hq_le1 (by positivity)
          _ < 1 := by linarith
      have htsum_r : (∑' k : ℕ, r ^ k) = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr_nn hr_lt
      have hshift : (∑' k : ℕ, r ^ (k + 1)) = r * (1 - r)⁻¹ := by
        simp_rw [pow_succ', tsum_mul_left, htsum_r]
      have hterm_eq (k : ℕ) : term k (x, y) = ((1 + x) * (1 + y) * (x * y))⁻¹ * r ^ (k + 1) := by
        dsimp [term, r]
        rw [mul_pow, mul_pow, div_pow, div_pow, pow_succ, pow_succ, pow_add, pow_add]
        field_simp [hxp.ne', hyp.ne', h1x.ne', h1y.ne']
        ring
      simp_rw [hterm_eq, tsum_mul_left, hshift]
      have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
      set D := (1 + x) * (1 + y) - q * x * y
      have h1mr_eq : 1 - r = D / ((1 + x) * (1 + y)) := by
        dsimp [r, D]; field_simp [h1x.ne', h1y.ne']
      have hD_ne : D ≠ 0 := by
        have : 0 < D := by
          have h := mul_pos (mul_pos h1x h1y) h1mr
          rw [h1mr_eq, mul_div_cancel₀ _ (mul_pos h1x h1y).ne'] at h
          exact h
        exact this.ne'
      rw [h1mr_eq]; dsimp [r]
      have hD_def : D = (1 + x) * (1 + y) - q * x * y := rfl
      field_simp [hxp.ne', hyp.ne', h1x.ne', h1y.ne', hD_ne]
      rw [hD_def]; ring
    rw [integral_congr_ae hgeom]
    have hterm_int (k : ℕ) : Integrable (term k) (μI.prod μI) := by
      have hf1 : Integrable (fun x : ℝ => x ^ k / (1 + x) ^ (k + 2)) μI := by
        have hcont : ContinuousOn (fun x : ℝ => x ^ k / (1 + x) ^ (k + 2)) (Set.Icc ε R) :=
          ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => by
            have : 0 < 1 + x := by linarith [hx.1]
            positivity
        exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      exact ((hf1.mul_prod hf1).const_mul (q ^ (k + 1))).congr
        (Eventually.of_forall fun p => by dsimp [term]; ring)
    have hsum_norm : Summable (fun k : ℕ => ∫ xy : ℝ × ℝ, ‖term k xy‖ ∂(μI.prod μI)) := by
      let ρ : ℝ := (R / (1 + R)) ^ 2
      have hρ_nn : 0 ≤ ρ := sq_nonneg _
      have hρ_lt : ρ < 1 := by
        have h1 : R / (1 + R) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        dsimp [ρ]; nlinarith [div_pos hR (show 0 < 1 + R by linarith)]
      have hmaj : Summable (fun k : ℕ => (μI.real Set.univ) ^ 2 * ρ ^ k) :=
        (summable_geometric_of_lt_one hρ_nn hρ_lt).mul_left _
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_) hmaj
      have hle : ∀ᵐ xy : ℝ × ℝ ∂(μI.prod μI), ‖term k xy‖ ≤ ρ ^ k := by
        rw [show μI.prod μI = (volume.prod volume).restrict (Set.Ioo ε R ×ˢ Set.Ioo ε R) from
          Measure.prod_restrict (Set.Ioo ε R) (Set.Ioo ε R)]
        refine (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono fun ⟨x, y⟩ ⟨hx, hy⟩ => ?_
        have hxp : 0 < x := hε.trans hx.1
        have hyp : 0 < y := hε.trans hy.1
        have h1x : 0 < 1 + x := by linarith
        have h1y : 0 < 1 + y := by linarith
        dsimp [term]
        rw [abs_of_nonneg (by positivity)]
        have hqpow : q ^ (k + 1) ≤ 1 := pow_le_one₀ hq_nn hq_le1
        have hbx : x ^ k / (1 + x) ^ (k + 2) ≤ (R / (1 + R)) ^ k := by
          have h1 : x / (1 + x) ≤ R / (1 + R) := by
            rw [div_le_div_iff₀ h1x (by linarith)]; nlinarith [hx.2]
          have h2 : (1 : ℝ) ≤ (1 + x) ^ 2 := by nlinarith
          calc x ^ k / (1 + x) ^ (k + 2) = (x / (1 + x)) ^ k / (1 + x) ^ 2 := by
                rw [div_pow, pow_add, div_div]
            _ ≤ (x / (1 + x)) ^ k / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one h2
            _ = (x / (1 + x)) ^ k := div_one _
            _ ≤ (R / (1 + R)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
        have hby : y ^ k / (1 + y) ^ (k + 2) ≤ (R / (1 + R)) ^ k := by
          have h1 : y / (1 + y) ≤ R / (1 + R) := by
            rw [div_le_div_iff₀ h1y (by linarith)]; nlinarith [hy.2]
          have h2 : (1 : ℝ) ≤ (1 + y) ^ 2 := by nlinarith
          calc y ^ k / (1 + y) ^ (k + 2) = (y / (1 + y)) ^ k / (1 + y) ^ 2 := by
                rw [div_pow, pow_add, div_div]
            _ ≤ (y / (1 + y)) ^ k / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one h2
            _ = (y / (1 + y)) ^ k := div_one _
            _ ≤ (R / (1 + R)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
        calc q ^ (k + 1) * (x ^ k / (1 + x) ^ (k + 2)) * (y ^ k / (1 + y) ^ (k + 2))
            ≤ 1 * (R / (1 + R)) ^ k * (R / (1 + R)) ^ k :=
              mul_le_mul (mul_le_mul hqpow hbx (by positivity) zero_le_one) hby (by positivity) (by positivity)
          _ = ρ ^ k := by dsimp [ρ]; rw [one_mul, ← mul_pow, sq]
      calc (∫ xy : ℝ × ℝ, ‖term k xy‖ ∂(μI.prod μI))
          ≤ ∫ _ : ℝ × ℝ, ρ ^ k ∂(μI.prod μI) :=
            integral_mono_ae (hterm_int k).norm (integrable_const _) hle
        _ = (μI.real Set.univ) ^ 2 * ρ ^ k := by
            rw [integral_const, smul_eq_mul, Measure.real_def, Measure.real_def,
              show (Set.univ : Set (ℝ × ℝ)) = Set.univ ×ˢ Set.univ from Set.univ_prod_univ.symm,
              Measure.prod_prod, ENNReal.toReal_mul, sq]
    have hsum_lint : (∑' k : ℕ, ∫⁻ xy : ℝ × ℝ, ‖term k xy‖ₑ ∂(μI.prod μI)) ≠ ⊤ := by
      have hterm_eq (k : ℕ) : (∫⁻ xy : ℝ × ℝ, ‖term k xy‖ₑ ∂(μI.prod μI)) =
          ENNReal.ofReal (∫ xy : ℝ × ℝ, ‖term k xy‖ ∂(μI.prod μI)) :=
        (ofReal_integral_norm_eq_lintegral_enorm (hterm_int k)).symm
      simp_rw [hterm_eq]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg fun _ => norm_nonneg _) hsum_norm]
      exact ENNReal.ofReal_ne_top
    rw [integral_tsum (fun k => (hterm_int k).aestronglyMeasurable) hsum_lint]
    congr 1; funext k
    have hfac : (∫ xy : ℝ × ℝ, term k xy ∂(μI.prod μI)) =
        q ^ (k + 1) * (∫ x in Set.Ioo ε R, x ^ k / (1 + x) ^ (k + 2)) ^ 2 := by
      have hrew : term k = fun xy : ℝ × ℝ =>
          q ^ (k + 1) * ((xy.1 ^ k / (1 + xy.1) ^ (k + 2)) * (xy.2 ^ k / (1 + xy.2) ^ (k + 2))) := by
        funext xy; dsimp [term]; ring
      rw [hrew, integral_const_mul,
        integral_prod_mul (μ := μI) (ν := μI)
          (f := fun x : ℝ => x ^ k / (1 + x) ^ (k + 2))
          (g := fun y : ℝ => y ^ k / (1 + y) ^ (k + 2)), sq]
    rw [hfac, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hεR.le,
      integral_rat_pow_exact hε hR k]
  -- Pass to limit along ε_n = 1/(n+1), R_n = n+1
  let ε (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  let R (n : ℕ) : ℝ := n + 1
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hR_pos (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hεR_le (n : ℕ) : ε n ≤ R n := by
    dsimp [ε, R]
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hεR_lt (n : ℕ) (hn : 1 ≤ n) : ε n < R n := by
    dsimp [ε, R]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (2 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hn 1
    nlinarith
  have hae1 : ∀ᵐ z : E → ℂ ∂volume, herm u₁ z ≠ 0 := by
    refine line_ae u₁ ?_; rw [herm_self, hu₁, Complex.ofReal_one]; exact one_ne_zero
  have hae2 : ∀ᵐ z : E → ℂ ∂volume, herm u₂ z ≠ 0 := by
    refine line_ae u₂ ?_; rw [herm_self, hu₂, Complex.ofReal_one]; exact one_ne_zero
  have hcont_f1 (n : ℕ) : Continuous (fun z : E → ℂ => frul (ε n) (R n) (‖herm u₁ z‖ ^ 2)) :=
    (continuousOn_frul (hε_pos n) (hεR_le n)).comp_continuous (by unfold herm; fun_prop) (fun z => sq_nonneg _)
  have hcont_f2 (n : ℕ) : Continuous (fun z : E → ℂ => frul (ε n) (R n) (‖herm u₂ z‖ ^ 2)) :=
    (continuousOn_frul (hε_pos n) (hεR_le n)).comp_continuous (by unfold herm; fun_prop) (fun z => sq_nonneg _)
  let m1 (n : ℕ) : ℝ := ∫ z : E → ℂ, gauss z * frul (ε n) (R n) (‖herm u₁ z‖ ^ 2)
  let m2 (n : ℕ) : ℝ := ∫ z : E → ℂ, gauss z * frul (ε n) (R n) (‖herm u₂ z‖ ^ 2)
  have hm1_lim : Tendsto m1 atTop (𝓝 μ₁) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => 2 * (gauss z * |Real.log (‖herm u₁ z‖ ^ 2)| ^ 1))
      (fun n => ((gauss_continuous' (E := E)).mul (hcont_f1 n)).aestronglyMeasurable)
      ((integrable_gauss_log_pow u₁ hu₁ 1).const_mul 2) (fun n => ?_) ?_
    · filter_upwards [hae1] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss_nonneg z), pow_one]
      have := abs_frul_le (hε_pos n) (hR_pos n) (sq_pos_of_pos (norm_pos_iff.mpr hz))
      nlinarith [gauss_nonneg z]
    · filter_upwards [hae1] with z hz
      exact (tendsto_frul (sq_pos_of_pos (norm_pos_iff.mpr hz))).const_mul (gauss z)
  have hm2_lim : Tendsto m2 atTop (𝓝 μ₂) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => 2 * (gauss z * |Real.log (‖herm u₂ z‖ ^ 2)| ^ 1))
      (fun n => ((gauss_continuous' (E := E)).mul (hcont_f2 n)).aestronglyMeasurable)
      ((integrable_gauss_log_pow u₂ hu₂ 1).const_mul 2) (fun n => ?_) ?_
    · filter_upwards [hae2] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss_nonneg z), pow_one]
      have := abs_frul_le (hε_pos n) (hR_pos n) (sq_pos_of_pos (norm_pos_iff.mpr hz))
      nlinarith [gauss_nonneg z]
    · filter_upwards [hae2] with z hz
      exact (tendsto_frul (sq_pos_of_pos (norm_pos_iff.mpr hz))).const_mul (gauss z)
  -- Uniform bound on m1 n and m2 n
  have hm1_bd (n : ℕ) : |m1 n| ≤ 2 * ∫ z : E → ℂ, gauss z * |Real.log (‖herm u₁ z‖ ^ 2)| ^ 1 := by
    have hint_n : Integrable (fun z : E → ℂ => gauss z * frul (ε n) (R n) (‖herm u₁ z‖ ^ 2)) := by
      refine ((integrable_gauss_log_pow u₁ hu₁ 1).const_mul 2).mono'
        ((gauss_continuous' (E := E)).mul (hcont_f1 n)).aestronglyMeasurable ?_
      filter_upwards [hae1] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss_nonneg z), pow_one]
      have := abs_frul_le (hε_pos n) (hR_pos n) (sq_pos_of_pos (norm_pos_iff.mpr hz))
      nlinarith [gauss_nonneg z]
    calc |m1 n| = ‖m1 n‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ z : E → ℂ, ‖gauss z * frul (ε n) (R n) (‖herm u₁ z‖ ^ 2)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z : E → ℂ, 2 * (gauss z * |Real.log (‖herm u₁ z‖ ^ 2)| ^ 1) := by
          refine integral_mono_ae hint_n.norm ((integrable_gauss_log_pow u₁ hu₁ 1).const_mul 2) ?_
          filter_upwards [hae1] with z hz
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss_nonneg z), pow_one]
          have := abs_frul_le (hε_pos n) (hR_pos n) (sq_pos_of_pos (norm_pos_iff.mpr hz))
          nlinarith [gauss_nonneg z]
      _ = 2 * ∫ z : E → ℂ, gauss z * |Real.log (‖herm u₁ z‖ ^ 2)| ^ 1 := integral_const_mul _ _
  have hm2_bd (n : ℕ) : |m2 n| ≤ 2 * ∫ z : E → ℂ, gauss z * |Real.log (‖herm u₂ z‖ ^ 2)| ^ 1 := by
    have hint_n : Integrable (fun z : E → ℂ => gauss z * frul (ε n) (R n) (‖herm u₂ z‖ ^ 2)) := by
      refine ((integrable_gauss_log_pow u₂ hu₂ 1).const_mul 2).mono'
        ((gauss_continuous' (E := E)).mul (hcont_f2 n)).aestronglyMeasurable ?_
      filter_upwards [hae2] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss_nonneg z), pow_one]
      have := abs_frul_le (hε_pos n) (hR_pos n) (sq_pos_of_pos (norm_pos_iff.mpr hz))
      nlinarith [gauss_nonneg z]
    calc |m2 n| = ‖m2 n‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ z : E → ℂ, ‖gauss z * frul (ε n) (R n) (‖herm u₂ z‖ ^ 2)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z : E → ℂ, 2 * (gauss z * |Real.log (‖herm u₂ z‖ ^ 2)| ^ 1) := by
          refine integral_mono_ae hint_n.norm ((integrable_gauss_log_pow u₂ hu₂ 1).const_mul 2) ?_
          filter_upwards [hae2] with z hz
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss_nonneg z), pow_one]
          have := abs_frul_le (hε_pos n) (hR_pos n) (sq_pos_of_pos (norm_pos_iff.mpr hz))
          nlinarith [gauss_nonneg z]
      _ = 2 * ∫ z : E → ℂ, gauss z * |Real.log (‖herm u₂ z‖ ^ 2)| ^ 1 := integral_const_mul _ _
  -- LHS limit via dominated convergence
  set B1 := 2 * ∫ z : E → ℂ, gauss z * |Real.log (‖herm u₁ z‖ ^ 2)| ^ 1
  set B2 := 2 * ∫ z : E → ℂ, gauss z * |Real.log (‖herm u₂ z‖ ^ 2)| ^ 1
  have hB1_nn : 0 ≤ B1 := mul_nonneg (by norm_num) (integral_nonneg fun z => mul_nonneg (gauss_nonneg z) (pow_nonneg (abs_nonneg _) 1))
  have hB2_nn : 0 ≤ B2 := mul_nonneg (by norm_num) (integral_nonneg fun z => mul_nonneg (gauss_nonneg z) (pow_nonneg (abs_nonneg _) 1))
  have hbound_cov_int : Integrable (fun z : E → ℂ =>
      4 * (gauss z * (|Real.log (‖herm u₁ z‖ ^ 2)| * |Real.log (‖herm u₂ z‖ ^ 2)|)) +
      (2 * B2) * (gauss z * |Real.log (‖herm u₁ z‖ ^ 2)| ^ 1) +
      (2 * B1) * (gauss z * |Real.log (‖herm u₂ z‖ ^ 2)| ^ 1) +
      (B1 * B2) * gauss z) :=
    (((hint_l1l2_abs.const_mul 4).add ((integrable_gauss_log_pow u₁ hu₁ 1).const_mul (2 * B2))).add
      ((integrable_gauss_log_pow u₂ hu₂ 1).const_mul (2 * B1))).add ((gauss_integrable' (E := E)).const_mul (B1 * B2))
  have hlhs_lim : Tendsto (fun n : ℕ =>
      ∫ z : E → ℂ, gauss z * ((frul (ε n) (R n) (‖herm u₁ z‖ ^ 2) - m1 n) *
        (frul (ε n) (R n) (‖herm u₂ z‖ ^ 2) - m2 n)))
      atTop (𝓝 (∫ z : E → ℂ, gauss z * ((Real.log (‖herm u₁ z‖ ^ 2) - μ₁) *
        (Real.log (‖herm u₂ z‖ ^ 2) - μ₂)))) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => ((gauss_continuous' (E := E)).mul (((hcont_f1 n).sub continuous_const).mul
        ((hcont_f2 n).sub continuous_const))).aestronglyMeasurable)
      hbound_cov_int (fun n => ?_) ?_
    · filter_upwards [hae1, hae2] with z hz1 hz2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss_nonneg z), abs_mul]
      have h1 : |frul (ε n) (R n) (‖herm u₁ z‖ ^ 2) - m1 n| ≤ 2 * |Real.log (‖herm u₁ z‖ ^ 2)| + B1 :=
        (abs_sub _ _).trans (add_le_add (abs_frul_le (hε_pos n) (hR_pos n) (sq_pos_of_pos (norm_pos_iff.mpr hz1))) (hm1_bd n))
      have h2 : |frul (ε n) (R n) (‖herm u₂ z‖ ^ 2) - m2 n| ≤ 2 * |Real.log (‖herm u₂ z‖ ^ 2)| + B2 :=
        (abs_sub _ _).trans (add_le_add (abs_frul_le (hε_pos n) (hR_pos n) (sq_pos_of_pos (norm_pos_iff.mpr hz2))) (hm2_bd n))
      have hprod := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hprod (gauss_nonneg z)
      simp only [pow_one]
      linarith
    · filter_upwards [hae1, hae2] with z hz1 hz2
      have h1 := (tendsto_frul (sq_pos_of_pos (norm_pos_iff.mpr hz1))).sub hm1_lim
      have h2 := (tendsto_frul (sq_pos_of_pos (norm_pos_iff.mpr hz2))).sub hm2_lim
      exact (h1.mul h2).const_mul (gauss z)
  -- RHS limit via dominated convergence for tsum
  have hsumm_p2 : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  have hrhs_lim : Tendsto (fun n : ℕ =>
      ∑' k : ℕ, q ^ (k + 1) * (((R n / (1 + R n)) ^ (k + 1) - (ε n / (1 + ε n)) ^ (k + 1)) / (k + 1 : ℝ)) ^ 2)
      atTop (𝓝 (∑' k : ℕ, q ^ (k + 1) / ((k + 1 : ℝ) ^ 2))) := by
    refine tendsto_tsum_of_dominated_convergence hsumm_p2 (fun k => ?_) ?_
    · have hR_lim : Tendsto (fun n : ℕ => R n / (1 + R n)) atTop (𝓝 1) := by
        have hrew : (fun n : ℕ => R n / (1 + R n)) = fun n : ℕ => 1 - (1 + (n + 1 : ℝ))⁻¹ := by
          funext n; dsimp [R]; have : 1 + (n + 1 : ℝ) ≠ 0 := by positivity
          field_simp [this]; ring
        rw [hrew]
        have hinv : Tendsto (fun n : ℕ => (1 + (n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa using tendsto_const_nhds.sub hinv
      have hε_lim : Tendsto (fun n : ℕ => ε n / (1 + ε n)) atTop (𝓝 0) := by
        have h0 : Tendsto ε atTop (𝓝 0) := by
          have h := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
          exact h.congr fun n => by dsimp [ε, Function.comp_def]; rw [one_div]
        have hd : Tendsto (fun n : ℕ => ε n / (1 + ε n)) atTop (𝓝 (0 / (1 + 0))) :=
          h0.div (tendsto_const_nhds.add h0) (by norm_num : (1 : ℝ) + 0 ≠ 0)
        simpa using hd
      have hpow : Tendsto (fun n : ℕ => ((R n / (1 + R n)) ^ (k + 1) - (ε n / (1 + ε n)) ^ (k + 1)) / (k + 1 : ℝ))
          atTop (𝓝 ((1 ^ (k + 1) - 0 ^ (k + 1)) / (k + 1 : ℝ))) :=
        ((hR_lim.pow (k + 1)).sub (hε_lim.pow (k + 1))).div_const _
      have hsq := (hpow.pow 2).const_mul (q ^ (k + 1))
      convert hsq using 2
      simp only [one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, div_pow, mul_one_div]
    · refine Eventually.of_forall fun n k => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      have hqpow : q ^ (k + 1) ≤ 1 := pow_le_one₀ hq_nn hq_le1
      have hR1 : R n / (1 + R n) ≤ 1 := (div_le_one (by linarith [hR_pos n])).mpr (by linarith)
      have hε0 : 0 ≤ ε n / (1 + ε n) := by positivity
      have hε1 : ε n / (1 + ε n) ≤ R n / (1 + R n) := by
        rw [div_le_div_iff₀ (by linarith [hε_pos n]) (by linarith [hR_pos n])]
        nlinarith [hεR_le n]
      have hdiff_nn : 0 ≤ (R n / (1 + R n)) ^ (k + 1) - (ε n / (1 + ε n)) ^ (k + 1) :=
        sub_nonneg.mpr (pow_le_pow_left₀ hε0 hε1 (k + 1))
      have hdiff_le1 : (R n / (1 + R n)) ^ (k + 1) - (ε n / (1 + ε n)) ^ (k + 1) ≤ 1 := by
        have h1 : (R n / (1 + R n)) ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) hR1
        have h2 : 0 ≤ (ε n / (1 + ε n)) ^ (k + 1) := by positivity
        linarith
      have hsq_le : (((R n / (1 + R n)) ^ (k + 1) - (ε n / (1 + ε n)) ^ (k + 1)) / (k + 1 : ℝ)) ^ 2 ≤
          1 / ((k + 1 : ℝ) ^ 2) := by
        rw [div_pow]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      calc q ^ (k + 1) * (((R n / (1 + R n)) ^ (k + 1) - (ε n / (1 + ε n)) ^ (k + 1)) / (k + 1 : ℝ)) ^ 2
          ≤ 1 * (1 / ((k + 1 : ℝ) ^ 2)) :=
            mul_le_mul hqpow hsq_le (sq_nonneg _) zero_le_one
        _ = 1 / ((k + 1 : ℝ) ^ 2) := one_mul _
  have hev_eq : (fun n : ℕ =>
      ∫ z : E → ℂ, gauss z * ((frul (ε n) (R n) (‖herm u₁ z‖ ^ 2) - m1 n) *
        (frul (ε n) (R n) (‖herm u₂ z‖ ^ 2) - m2 n))) =ᶠ[atTop]
      fun n : ℕ => ∑' k : ℕ, q ^ (k + 1) *
        (((R n / (1 + R n)) ^ (k + 1) - (ε n / (1 + ε n)) ^ (k + 1)) / (k + 1 : ℝ)) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact htrunc (ε n) (R n) (hε_pos n) (hεR_lt n hn)
  exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr' hev_eq.symm)

omit [Fintype I] [DecidableEq I] in
/-- Moment of a single unit Gaussian linear form equals `Γ(1 + t)` for all `t > -1`. -/
lemma single_unit_moment_eq_gamma [Nonempty E] (u : E → ℂ) (hu : radiusSq u = 1) {t : ℝ} (ht : -1 < t) :
    (∫ z : E → ℂ, gauss z * (‖herm u z‖ ^ 2) ^ t) = Real.Gamma (1 + t) := by
  let v : Unit → E → ℂ := fun _ => u
  let M : Matrix Unit Unit ℂ := fun _ _ => 1
  have hv : ∀ i j : Unit, M i j = ∑ x, star (v i x) * v j x := by
    intro i j; change (1 : ℂ) = herm u u; rw [herm_self, hu, Complex.ofReal_one]
  have hd : PositiveDiag M := fun _ => by simp [M]
  have hts : tStar v (fun _ : Unit => (1 : ℝ)) = 1 := tStar_unit_one hu
  have hana := rayLog_analyticOnNhd v hv hd (α := fun _ => 1) (fun _ => zero_lt_one)
  rw [hts] at hana
  have hdiag : Diag M := fun i j hij => (hij (Subsingleton.elim i j)).elim
  have heq_pos : ∀ s : ℝ, 0 < s → rayLog v (fun _ => 1) s = 0 := by
    intro s hs
    rw [ray_diagonal v hv hd (fun _ => 1) hdiag (fun _ => zero_lt_one) hs.le]
    simp [M]
  have hfreq : ∃ᶠ s in 𝓝[≠] (1 : ℝ), rayLog v (fun _ => 1) s = (fun _ => (0 : ℝ)) s := by
    have h1 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), 0 < s :=
      nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
    exact (h1.mono fun s hs => heq_pos s hs).frequently
  have hall : Set.EqOn (rayLog v (fun _ => 1)) (fun _ => (0 : ℝ)) (Set.Ioi (-1 : ℝ)) :=
    hana.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const isPreconnected_Ioi
      (by norm_num : (1 : ℝ) ∈ Set.Ioi (-1 : ℝ)) hfreq
  have ht0 := hall ht
  unfold rayLog at ht0
  rw [ray_weight_eq] at ht0
  simp only [mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_unit, pow_one] at ht0
  have hmass_pos : 0 < ∫ z : E → ℂ, productWeight v (fun _ => t) z := by
    have := rayMass_pos_of_gt v hv hd (α := fun _ => 1) (fun _ => zero_lt_one) (t := t) (by rw [hts]; exact ht)
    simpa [mixedMass] using this
  have hgam_pos : 0 < Real.Gamma (1 + t) := Real.Gamma_pos_of_pos (by linarith)
  have hdiv_pos : 0 < (∫ z : E → ℂ, productWeight v (fun _ => t) z) / Real.Gamma (1 + t) :=
    div_pos hmass_pos hgam_pos
  have hdiv_one : (∫ z : E → ℂ, productWeight v (fun _ => t) z) / Real.Gamma (1 + t) = 1 := by
    rw [← Real.exp_log hdiv_pos, ht0, Real.exp_zero]
  have heq : (∫ z : E → ℂ, productWeight v (fun _ => t) z) = Real.Gamma (1 + t) :=
    (div_eq_one_iff_eq hgam_pos.ne').mp hdiv_one
  simpa [productWeight, v] using heq

omit [DecidableEq E] in
/-- First and second derivatives of `rayLog v α` at `t = 0` (`eq:origin`), including strict positivity for nondiagonal `M`. -/
theorem origin_curvature [Nonempty I] [Nonempty E] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {α : I → ℝ} (hα : ∀ i, 0 < α i) :
    deriv (rayLog v α) 0 = ∑ i, α i * Real.log (M i i).re ∧
    iteratedDeriv 2 (rayLog v α) 0 =
      ∑ i, ∑ j ∈ Finset.univ.erase i, α i * α j *
        ∑' k : ℕ, (‖M i j‖ ^ 2 / ((M i i).re * (M j j).re)) ^ (k + 1) / ((k + 1 : ℝ) ^ 2) ∧
    0 ≤ iteratedDeriv 2 (rayLog v α) 0 ∧
    (¬Diag M → 0 < iteratedDeriv 2 (rayLog v α) 0) := by
  -- Normalized unit vectors u_i = v_i / √(M i i).re
  let normFac (i : I) : ℝ := Real.sqrt (M i i).re
  have hnf_pos (i : I) : 0 < normFac i := Real.sqrt_pos.mpr (hd i)
  let u (i : I) : E → ℂ := fun k => ((normFac i)⁻¹ : ℂ) * v i k
  have hu_rad (i : I) : radiusSq (u i) = 1 := by
    unfold radiusSq u
    have hMii : radiusSq (v i) = (M i i).re := by
      have h := hv i i
      change M i i = herm (v i) (v i) at h
      rw [herm_self] at h
      have := congrArg Complex.re h
      simpa using this.symm
    have hsq : ∑ k, ‖((normFac i)⁻¹ : ℂ) * v i k‖ ^ 2 = (normFac i)⁻¹ ^ 2 * radiusSq (v i) := by
      simp_rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hnf_pos i).le,
        mul_pow, ← Finset.mul_sum]; rfl
    rw [hsq, hMii, inv_pow, Real.sq_sqrt (hd i).le, inv_mul_cancel₀ (hd i).ne']
  have hu_herm (i : I) (z : E → ℂ) : ‖herm (u i) z‖ ^ 2 = ‖herm (v i) z‖ ^ 2 / (M i i).re := by
    have h : herm (u i) z = ((normFac i)⁻¹ : ℂ) * herm (v i) z := by
      unfold herm u dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [mul_assoc]
    rw [h, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hnf_pos i).le,
      mul_pow, inv_pow, Real.sq_sqrt (hd i).le, inv_mul_eq_div]
  have hu_corr (i j : I) : ‖herm (u i) (u j)‖ ^ 2 = ‖M i j‖ ^ 2 / ((M i i).re * (M j j).re) := by
    have h : herm (u i) (u j) = (((normFac i)⁻¹ * (normFac j)⁻¹ : ℝ) : ℂ) * M i j := by
      rw [hv i j]
      unfold herm u dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.star_apply, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal,
        Complex.ofReal_mul, Complex.ofReal_inv]
      ring
    rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      mul_pow, inv_pow, inv_pow, Real.sq_sqrt (hd i).le, Real.sq_sqrt (hd j).le]
    ring
  -- Real derivatives of mixedMass along α at 0 via rayMassC
  have hts_pos : 0 < tStar v α := tStar_pos v hv hd hα
  have hmass_d1 : HasDerivAt (fun t : ℝ => mixedMass v (fun i => t * α i))
      (∫ z : E → ℂ, gauss z * Real.log (rayProd v α z)) 0 := by
    have hc := rayMassC_hasDerivAt v hv hd hα (w₀ := (0 : ℂ)) (by simpa using hts_pos)
    have hreal : HasDerivAt (fun t : ℝ => (rayMassC v α (t : ℂ)).re)
        (∫ z : E → ℂ, if 0 < rayProd v α z then
          (gauss z : ℂ) * (Real.log (rayProd v α z) : ℂ) * Complex.exp 0 else 0).re 0 := by
      simpa using hasDerivAt_re_comp_ofReal hc
    have hfun : (fun t : ℝ => (rayMassC v α (t : ℂ)).re) = fun t => mixedMass v (fun i => t * α i) := by
      funext t; rw [rayMassC_ofReal v hv hd α t, Complex.ofReal_re]
    have hval : (∫ z : E → ℂ, if 0 < rayProd v α z then
          (gauss z : ℂ) * (Real.log (rayProd v α z) : ℂ) * Complex.exp 0 else 0).re =
        ∫ z : E → ℂ, gauss z * Real.log (rayProd v α z) := by
      have hae : ∀ᵐ z : E → ℂ ∂volume,
          (if 0 < rayProd v α z then (gauss z : ℂ) * (Real.log (rayProd v α z) : ℂ) * Complex.exp 0 else 0) =
          ((gauss z * Real.log (rayProd v α z) : ℝ) : ℂ) := by
        filter_upwards [rayProd_pos_ae v hv hd α] with z hz
        simp only [hz, ↓reduceIte, Complex.exp_zero, mul_one, Complex.ofReal_mul]
      rw [integral_congr_ae hae,
        show (∫ a : E → ℂ, ((gauss a * Real.log (rayProd v α a) : ℝ) : ℂ)) =
          ((∫ a : E → ℂ, gauss a * Real.log (rayProd v α a) : ℝ) : ℂ) from integral_ofReal,
        Complex.ofReal_re]
    rwa [hfun, hval] at hreal
  -- Second derivative of rayMassC at 0
  have hmass_d2 : HasDerivAt (deriv (fun t : ℝ => mixedMass v (fun i => t * α i)))
      (∫ z : E → ℂ, gauss z * (Real.log (rayProd v α z)) ^ 2) 0 := by
    -- Real derivative of t ↦ ∫ g * log(W) * W^t at 0
    let δ : ℝ := tStar v α / 4
    have hδ : 0 < δ := by positivity
    let a' : ℝ := -3 * δ
    let a : ℝ := -2 * δ
    let b : ℝ := 2 * δ
    let b' : ℝ := 3 * δ
    have ha'_gt : -tStar v α < a' := by dsimp [a', δ]; linarith
    have hb'_gt : -tStar v α < b' := by dsimp [b', δ]; linarith
    have hint_a' : Integrable (productWeight v (fun i => a' * α i)) :=
      (ray_integrable_iff v hv hd hα a').mpr ha'_gt
    have hint_b' : Integrable (productWeight v (fun i => b' * α i)) :=
      (ray_integrable_iff v hv hd hα b').mpr hb'_gt
    -- On [-δ, δ], |log W|^2 * W^t ≤ C * (W^a' + W^b')
    have hlog2_le : ∃ C > 0, ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ x : ℝ, 0 < x →
        |Real.log x| ^ 2 * x ^ t ≤ C * (x ^ a' + x ^ b') := by
      let c1 : ℝ := (a - a') / 2
      let c2 : ℝ := (b' - b) / 2
      have hc1 : 0 < c1 := by dsimp [c1, a, a']; linarith
      have hc2 : 0 < c2 := by dsimp [c2, b', b]; linarith
      set K1 := max (1 / c1) (1 / c2)
      refine ⟨K1 ^ 2 * 2, by positivity, fun t ht x hx => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
      have hstep1 := abs_log_mul_rpow_le (a' := a' + c1) (a := a) (b := b) (b' := b' - c2)
        (t := t) (x := x) (by dsimp [c1, a, a']; linarith) (by dsimp [c2, b', b]; linarith)
        (by dsimp [a, δ] at *; linarith) (by dsimp [b, δ] at *; linarith) hx
      have hstep2a := abs_log_mul_rpow_le (a' := a') (a := a' + c1) (b := b' - c2) (b' := b')
        (t := a' + c1) (x := x) (by linarith) (by linarith) le_rfl (by dsimp [a', b', c1, c2, a, b, δ]; linarith) hx
      have hstep2b := abs_log_mul_rpow_le (a' := a') (a := a' + c1) (b := b' - c2) (b' := b')
        (t := b' - c2) (x := x) (by linarith) (by linarith) (by dsimp [a', b', c1, c2, a, b, δ]; linarith) le_rfl hx
      have hK_eq1 : max (1 / (a - (a' + c1))) (1 / (b' - c2 - b)) = K1 := by
        dsimp [K1, c1, c2]; congr 1 <;> congr 1 <;> ring
      have hK_eq2 : max (1 / (a' + c1 - a')) (1 / (b' - (b' - c2))) = K1 := by
        dsimp [K1, c1, c2]; congr 1 <;> congr 1 <;> ring
      rw [hK_eq1] at hstep1
      rw [hK_eq2] at hstep2a hstep2b
      calc |Real.log x| ^ 2 * x ^ t = |Real.log x| * (|Real.log x| * x ^ t) := by ring
        _ ≤ |Real.log x| * (K1 * (x ^ (a' + c1) + x ^ (b' - c2))) :=
            mul_le_mul_of_nonneg_left hstep1 (abs_nonneg _)
        _ = K1 * (|Real.log x| * x ^ (a' + c1) + |Real.log x| * x ^ (b' - c2)) := by ring
        _ ≤ K1 * (K1 * (x ^ a' + x ^ b') + K1 * (x ^ a' + x ^ b')) := by
            apply mul_le_mul_of_nonneg_left (add_le_add hstep2a hstep2b)
            exact le_trans (by positivity : 0 ≤ 1 / c1) (le_max_left _ _)
        _ = K1 ^ 2 * 2 * (x ^ a' + x ^ b') := by ring
    obtain ⟨C2, _, hC2⟩ := hlog2_le
    let F1 (t : ℝ) (z : E → ℂ) : ℝ :=
      if 0 < rayProd v α z then gauss z * Real.log (rayProd v α z) * (rayProd v α z) ^ t else 0
    have hderiv_near : ∀ᶠ t in 𝓝 (0 : ℝ),
        deriv (fun s : ℝ => mixedMass v (fun i => s * α i)) t = ∫ z : E → ℂ, F1 t z := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
      have hgt : -tStar v α < t := by dsimp [δ] at *; linarith
      have hc := rayMassC_hasDerivAt v hv hd hα (w₀ := (t : ℂ)) (by simpa using hgt)
      have hreal : HasDerivAt (fun s : ℝ => (rayMassC v α (s : ℂ)).re)
          (∫ z : E → ℂ, if 0 < rayProd v α z then
            (gauss z : ℂ) * (Real.log (rayProd v α z) : ℂ) *
              Complex.exp ((t : ℂ) * (Real.log (rayProd v α z) : ℂ)) else 0).re t :=
        hasDerivAt_re_comp_ofReal hc
      have hfun : (fun s : ℝ => (rayMassC v α (s : ℂ)).re) = fun s => mixedMass v (fun i => s * α i) := by
        funext s; rw [rayMassC_ofReal v hv hd α s, Complex.ofReal_re]
      rw [hfun] at hreal
      rw [hreal.deriv]
      have hae : ∀ᵐ z : E → ℂ ∂volume,
          (if 0 < rayProd v α z then
            (gauss z : ℂ) * (Real.log (rayProd v α z) : ℂ) *
              Complex.exp ((t : ℂ) * (Real.log (rayProd v α z) : ℂ)) else 0) =
          ((F1 t z : ℝ) : ℂ) := by
        filter_upwards [rayProd_pos_ae v hv hd α] with z hz
        dsimp [F1]; simp only [hz, ↓reduceIte]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
          ← Complex.ofReal_mul, mul_comm t, ← Real.rpow_def_of_pos hz]
      rw [integral_congr_ae hae,
        show (∫ a : E → ℂ, ((F1 t a : ℝ) : ℂ)) = ((∫ a : E → ℂ, F1 t a : ℝ) : ℂ) from integral_ofReal,
        Complex.ofReal_re]
    have hcont_p : Continuous (rayProd v α) := rayProd_continuous v α hα
    have hmeas_set : MeasurableSet {z : E → ℂ | 0 < rayProd v α z} :=
      (isOpen_lt continuous_const hcont_p).measurableSet
    have hF1_meas (t : ℝ) : AEStronglyMeasurable (F1 t) volume := by
      dsimp [F1]
      exact ((((gauss_continuous' (E := E)).measurable.mul
        (Real.measurable_log.comp hcont_p.measurable)).mul
        (hcont_p.measurable.pow_const t)).ite hmeas_set measurable_const).aestronglyMeasurable
    have hF1_int0 : Integrable (F1 0) := by
      refine ((hint_a'.add hint_b').const_mul (max (1 / (a - a')) (1 / (b' - b)))).mono' (hF1_meas 0) ?_
      filter_upwards [all_nonzero v hv hd] with z hz
      have hpos : 0 < rayProd v α z :=
        Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr (hz i))) _
      dsimp [F1]
      simp only [hpos, ↓reduceIte]
      rw [Real.rpow_zero, mul_one, abs_mul,
        abs_of_nonneg (gauss_nonneg z)]
      have heq_a : productWeight v (fun i => a' * α i) z = gauss z * (rayProd v α z) ^ a' := by
        unfold productWeight; rw [rayProd_rpow_eq hz]
      have heq_b : productWeight v (fun i => b' * α i) z = gauss z * (rayProd v α z) ^ b' := by
        unfold productWeight; rw [rayProd_rpow_eq hz]
      rw [heq_a, heq_b, ← mul_add, mul_left_comm]
      have h0 := abs_log_mul_rpow_le (a' := a') (a := a) (b := b) (b' := b') (t := 0) (x := rayProd v α z)
        (by dsimp [a, a']; linarith) (by dsimp [b, b']; linarith)
        (by dsimp [a, δ]; linarith) (by dsimp [b, δ]; linarith) hpos
      rw [Real.rpow_zero, mul_one] at h0
      exact mul_le_mul_of_nonneg_left h0 (gauss_nonneg z)
    have hF2_meas : AEStronglyMeasurable
        (fun z : E → ℂ => if 0 < rayProd v α z then
          gauss z * (Real.log (rayProd v α z)) ^ 2 * (rayProd v α z) ^ (0 : ℝ) else 0) volume :=
      ((((gauss_continuous' (E := E)).measurable.mul
        ((Real.measurable_log.comp hcont_p.measurable).pow_const 2)).mul
        (hcont_p.measurable.pow_const 0)).ite hmeas_set measurable_const).aestronglyMeasurable
    have hF1_deriv : ∀ z : E → ℂ, ∀ t ∈ Metric.ball (0 : ℝ) δ,
        HasDerivAt (fun s : ℝ => F1 s z)
          (if 0 < rayProd v α z then gauss z * (Real.log (rayProd v α z)) ^ 2 * (rayProd v α z) ^ t else 0) t := by
      intro z t _
      dsimp [F1]
      split_ifs with h
      · have h1 := (hasDerivAt_const_rpow' h t).const_mul (gauss z * Real.log (rayProd v α z))
        convert h1 using 1; ring
      · exact hasDerivAt_const t (0 : ℝ)
    have hF1_dom : ∀ᵐ z : E → ℂ ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) δ,
        ‖if 0 < rayProd v α z then gauss z * (Real.log (rayProd v α z)) ^ 2 * (rayProd v α z) ^ t else 0‖ ≤
          C2 * (productWeight v (fun i => a' * α i) z + productWeight v (fun i => b' * α i) z) := by
      filter_upwards [all_nonzero v hv hd] with z hz t ht
      have hpos : 0 < rayProd v α z :=
        Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr (hz i))) _
      simp only [hpos, ↓reduceIte]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (gauss_nonneg z) (sq_nonneg _)) (Real.rpow_pos_of_pos hpos _).le)]
      have heq_a : productWeight v (fun i => a' * α i) z = gauss z * (rayProd v α z) ^ a' := by
        unfold productWeight; rw [rayProd_rpow_eq hz]
      have heq_b : productWeight v (fun i => b' * α i) z = gauss z * (rayProd v α z) ^ b' := by
        unfold productWeight; rw [rayProd_rpow_eq hz]
      rw [heq_a, heq_b, ← mul_add, mul_left_comm, mul_assoc, ← sq_abs]
      exact mul_le_mul_of_nonneg_left (hC2 t ht (rayProd v α z) hpos) (gauss_nonneg z)
    have hd_F1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds (0 : ℝ) hδ)
      (Eventually.of_forall hF1_meas) hF1_int0 hF2_meas hF1_dom ((hint_a'.add hint_b').const_mul C2)
      (Eventually.of_forall hF1_deriv)).2
    have hval2 : (∫ z : E → ℂ, if 0 < rayProd v α z then
          gauss z * (Real.log (rayProd v α z)) ^ 2 * (rayProd v α z) ^ (0 : ℝ) else 0) =
        ∫ z : E → ℂ, gauss z * (Real.log (rayProd v α z)) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [rayProd_pos_ae v hv hd α] with z hz
      simp only [hz, ↓reduceIte, Real.rpow_zero, mul_one]
    rw [hval2] at hd_F1
    exact hd_F1.congr_of_eventuallyEq hderiv_near
  -- Compute log(rayProd v α z) = ∑ α_i log(M_ii) + ∑ α_i log(|X_i|^2) a.e.
  let c₀ : ℝ := ∑ i, α i * Real.log (M i i).re
  let X (i : I) (z : E → ℂ) : ℝ := Real.log (‖herm (u i) z‖ ^ 2)
  have hlog_split : ∀ᵐ z : E → ℂ ∂volume,
      Real.log (rayProd v α z) = c₀ + ∑ i, α i * X i z := by
    filter_upwards [all_nonzero v hv hd] with z hz
    unfold rayProd
    rw [Real.log_prod fun i _ => (Real.rpow_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr (hz i))) _).ne']
    have hterm (i : I) : Real.log ((‖herm (v i) z‖ ^ 2) ^ (α i)) =
        α i * Real.log (M i i).re + α i * X i z := by
      have hvz : 0 < ‖herm (v i) z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hz i))
      rw [Real.log_rpow hvz]
      dsimp [X]
      rw [hu_herm i z, Real.log_div hvz.ne' (hd i).ne']
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    rfl
  -- Marginal moments of X_i from single_unit_moment_eq_gamma
  have hmarg_moments (i : I) :
      (∫ z : E → ℂ, gauss z * X i z) = deriv Real.Gamma 1 ∧
      (∫ z : E → ℂ, gauss z * (X i z - deriv Real.Gamma 1) ^ 2) =
        iteratedDeriv 2 (fun t : ℝ => Real.log (Real.Gamma (1 + t))) 0 := by
    let v1 : Unit → E → ℂ := fun _ => u i
    let M1 : Matrix Unit Unit ℂ := fun _ _ => 1
    have hv1 : ∀ a b : Unit, M1 a b = ∑ x, star (v1 a x) * v1 b x := by
      intro a b; change (1 : ℂ) = herm (u i) (u i); rw [herm_self, hu_rad i, Complex.ofReal_one]
    have hd1 : PositiveDiag M1 := fun _ => by simp [M1]
    have hmass_eq (t : ℝ) (ht : -1 < t) :
        mixedMass v1 (fun _ => t * (1 : ℝ)) = Real.Gamma (1 + t) := by
      have := single_unit_moment_eq_gamma (u i) (hu_rad i) ht
      simpa [mixedMass, productWeight, v1] using this
    -- Apply rayMassC_hasDerivAt to v1
    have hts1 : tStar v1 (fun _ : Unit => (1 : ℝ)) = 1 := tStar_unit_one (hu_rad i)
    have h1 : HasDerivAt (fun t : ℝ => Real.Gamma (1 + t)) (∫ z : E → ℂ, gauss z * X i z) 0 := by
      have hc := rayMassC_hasDerivAt v1 hv1 hd1 (α := fun _ => 1) (fun _ => zero_lt_one) (w₀ := (0 : ℂ)) (by rw [hts1]; norm_num)
      have hreal := hasDerivAt_re_comp_ofReal hc
      have hev : (fun t : ℝ => Real.Gamma (1 + t)) =ᶠ[𝓝 (0 : ℝ)] fun t => (rayMassC v1 (fun _ => 1) (t : ℂ)).re := by
        filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
        rw [Set.mem_Ioi] at ht
        rw [rayMassC_ofReal v1 hv1 hd1 _ t, Complex.ofReal_re, hmass_eq t ht]
      have hval : (∫ z : E → ℂ, if 0 < rayProd v1 (fun _ => 1) z then
            (gauss z : ℂ) * (Real.log (rayProd v1 (fun _ => 1) z) : ℂ) * Complex.exp (0 * (Real.log (rayProd v1 (fun _ => 1) z) : ℂ)) else 0).re =
          ∫ z : E → ℂ, gauss z * X i z := by
        have hae : ∀ᵐ z : E → ℂ ∂volume,
            (if 0 < rayProd v1 (fun _ => 1) z then
              (gauss z : ℂ) * (Real.log (rayProd v1 (fun _ => 1) z) : ℂ) * Complex.exp (0 * (Real.log (rayProd v1 (fun _ => 1) z) : ℂ)) else 0) =
            ((gauss z * X i z : ℝ) : ℂ) := by
          filter_upwards [rayProd_pos_ae v1 hv1 hd1 (fun _ => 1)] with z hz
          simp only [hz, ↓reduceIte, zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_mul]
          congr 2; unfold rayProd X; simp [v1]
        rw [integral_congr_ae hae,
          show (∫ a : E → ℂ, ((gauss a * X i a : ℝ) : ℂ)) = ((∫ a : E → ℂ, gauss a * X i a : ℝ) : ℂ) from integral_ofReal,
          Complex.ofReal_re]
      have hreal' := hreal.congr_of_eventuallyEq hev
      rwa [hval] at hreal'
    have hG1 : deriv Real.Gamma 1 = ∫ z : E → ℂ, gauss z * X i z := by
      have hdG : HasDerivAt (fun t : ℝ => Real.Gamma (1 + t)) (deriv Real.Gamma 1) 0 := by
        have hdiff : DifferentiableAt ℝ Real.Gamma 1 :=
          Real.differentiableAt_Gamma (fun m => by intro h; linarith [Nat.cast_nonneg (α := ℝ) m])
        have hdiff' : HasDerivAt Real.Gamma (deriv Real.Gamma 1) (1 + (0 : ℝ)) := by
          simpa using hdiff.hasDerivAt
        have h := hdiff'.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add 1)
        dsimp only [Function.comp_def] at h
        simpa using h
      exact hdG.unique h1
    refine ⟨hG1.symm, ?_⟩
    -- Use iteratedDeriv 2 of log (Γ(1 + t)) = 0's variance identity from rayMass of v1
    have hlogG_eq : (fun t : ℝ => Real.log (Real.Gamma (1 + t))) =ᶠ[𝓝 (0 : ℝ)]
        fun t => Real.log (mixedMass v1 (fun _ => t * (1 : ℝ))) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
      rw [Set.mem_Ioi] at ht
      rw [hmass_eq t ht]
    -- Second derivative of mixedMass v1 at 0 via rayMassC analyticity & dominated deriv (same as above)
    have h1_near : ∀ᶠ t in 𝓝 (0 : ℝ),
        deriv (fun s : ℝ => Real.Gamma (1 + s)) t = ∫ z : E → ℂ, gauss z * X i z * (‖herm (u i) z‖ ^ 2) ^ t := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
      have hc := rayMassC_hasDerivAt v1 hv1 hd1 (α := fun _ => 1) (fun _ => zero_lt_one) (w₀ := (t : ℂ))
        (by rw [hts1]; simp; linarith)
      have hreal := hasDerivAt_re_comp_ofReal hc
      have hev : (fun s : ℝ => Real.Gamma (1 + s)) =ᶠ[𝓝 t] fun s => (rayMassC v1 (fun _ => 1) (s : ℂ)).re := by
        filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < t)] with s hs
        rw [Set.mem_Ioi] at hs
        rw [rayMassC_ofReal v1 hv1 hd1 _ s, Complex.ofReal_re, hmass_eq s hs]
      have hreal' := hreal.congr_of_eventuallyEq hev
      rw [hreal'.deriv]
      have hae : ∀ᵐ z : E → ℂ ∂volume,
          (if 0 < rayProd v1 (fun _ => 1) z then
            (gauss z : ℂ) * (Real.log (rayProd v1 (fun _ => 1) z) : ℂ) *
              Complex.exp ((t : ℂ) * (Real.log (rayProd v1 (fun _ => 1) z) : ℂ)) else 0) =
          ((gauss z * X i z * (‖herm (u i) z‖ ^ 2) ^ t : ℝ) : ℂ) := by
        filter_upwards [rayProd_pos_ae v1 hv1 hd1 (fun _ => 1)] with z hz
        have hpos_u : 0 < ‖herm (u i) z‖ ^ 2 := by
          unfold rayProd at hz; simpa [v1] using hz
        simp only [hz, ↓reduceIte]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
        congr 1; unfold rayProd X; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_unit,
          pow_one, Real.rpow_one, v1]
        rw [mul_comm t, ← Real.rpow_def_of_pos hpos_u]
      rw [integral_congr_ae hae,
        show (∫ a : E → ℂ, ((gauss a * X i a * (‖herm (u i) a‖ ^ 2) ^ t : ℝ) : ℂ)) =
          ((∫ a : E → ℂ, gauss a * X i a * (‖herm (u i) a‖ ^ 2) ^ t : ℝ) : ℂ) from integral_ofReal,
        Complex.ofReal_re]
    -- Apply hmass_d2-like bound to v1 directly
    have h2 : HasDerivAt (deriv (fun s : ℝ => Real.Gamma (1 + s)))
        (∫ z : E → ℂ, gauss z * (X i z) ^ 2) 0 := by
      have hint_a : Integrable (fun z : E → ℂ => gauss z * (‖herm (u i) z‖ ^ 2) ^ (-(3 / 4 : ℝ))) := by
        have h := (ray_integrable_iff v1 hv1 hd1 (α := fun _ => 1) (fun _ => zero_lt_one) (-(3 / 4 : ℝ))).mpr
          (by rw [hts1]; norm_num)
        have hfun : productWeight v1 (fun _ => -(3 / 4 : ℝ) * (1 : ℝ)) =
            fun z => gauss z * (‖herm (u i) z‖ ^ 2) ^ (-(3 / 4 : ℝ)) := by
          funext z; unfold productWeight; simp [v1]
        rwa [hfun] at h
      have hint_b : Integrable (fun z : E → ℂ => gauss z * (‖herm (u i) z‖ ^ 2) ^ ((3 / 4 : ℝ))) := by
        have h := (ray_integrable_iff v1 hv1 hd1 (α := fun _ => 1) (fun _ => zero_lt_one) (3 / 4 : ℝ)).mpr
          (by rw [hts1]; norm_num)
        have hfun : productWeight v1 (fun _ => (3 / 4 : ℝ) * (1 : ℝ)) =
            fun z => gauss z * (‖herm (u i) z‖ ^ 2) ^ ((3 / 4 : ℝ)) := by
          funext z; unfold productWeight; simp [v1]
        rwa [hfun] at h
      have hlog2 : ∃ C > 0, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4 : ℝ), ∀ x : ℝ, 0 < x →
          |Real.log x| ^ 2 * x ^ t ≤ C * (x ^ (-(3 / 4 : ℝ)) + x ^ (3 / 4 : ℝ)) := by
        refine ⟨(4 : ℝ) ^ 2 * 2, by positivity, fun t ht x hx => ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
        have h1 := abs_log_mul_rpow_le (a' := -(1 / 2 : ℝ)) (a := -(1 / 4 : ℝ)) (b := 1 / 4) (b' := 1 / 2)
          (t := t) (x := x) (by norm_num) (by norm_num) (by linarith) (by linarith) hx
        have h2a := abs_log_mul_rpow_le (a' := -(3 / 4 : ℝ)) (a := -(1 / 2 : ℝ)) (b := 1 / 2) (b' := 3 / 4)
          (t := -(1 / 2 : ℝ)) (x := x) (by norm_num) (by norm_num) le_rfl (by norm_num) hx
        have h2b := abs_log_mul_rpow_le (a' := -(3 / 4 : ℝ)) (a := -(1 / 2 : ℝ)) (b := 1 / 2) (b' := 3 / 4)
          (t := 1 / 2) (x := x) (by norm_num) (by norm_num) (by norm_num) le_rfl hx
        have hm1 : max (1 / (-(1 / 4 : ℝ) - -(1 / 2 : ℝ))) (1 / (1 / 2 - 1 / 4 : ℝ)) = 4 := by norm_num
        have hm2 : max (1 / (-(1 / 2 : ℝ) - -(3 / 4 : ℝ))) (1 / (3 / 4 - 1 / 2 : ℝ)) = 4 := by norm_num
        rw [hm1] at h1; rw [hm2] at h2a h2b
        calc |Real.log x| ^ 2 * x ^ t = |Real.log x| * (|Real.log x| * x ^ t) := by ring
          _ ≤ |Real.log x| * (4 * (x ^ (-(1 / 2 : ℝ)) + x ^ (1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = 4 * (|Real.log x| * x ^ (-(1 / 2 : ℝ)) + |Real.log x| * x ^ (1 / 2 : ℝ)) := by ring
          _ ≤ 4 * (4 * (x ^ (-(3 / 4 : ℝ)) + x ^ (3 / 4 : ℝ)) + 4 * (x ^ (-(3 / 4 : ℝ)) + x ^ (3 / 4 : ℝ))) := by
              nlinarith [h2a, h2b]
          _ = 4 ^ 2 * 2 * (x ^ (-(3 / 4 : ℝ)) + x ^ (3 / 4 : ℝ)) := by ring
      obtain ⟨C, _, hC⟩ := hlog2
      have hcont_h : Continuous (fun z : E → ℂ => ‖herm (u i) z‖ ^ 2) := by unfold herm; fun_prop
      have hmeas_X : Measurable (X i) := Real.measurable_log.comp hcont_h.measurable
      have hae_u : ∀ᵐ z : E → ℂ ∂volume, herm (u i) z ≠ 0 :=
        line_ae (u i) (by rw [herm_self, hu_rad i, Complex.ofReal_one]; exact one_ne_zero)
      have h_int0 : Integrable (fun z : E → ℂ => gauss z * X i z * (‖herm (u i) z‖ ^ 2) ^ (0 : ℝ)) := by
        refine (integrable_gauss_log_pow (u i) (hu_rad i) 1).mono'
          (((gauss_continuous' (E := E)).measurable.mul hmeas_X).mul (hcont_h.measurable.pow_const 0)).aestronglyMeasurable
          (Eventually.of_forall fun z => ?_)
        rw [Real.rpow_zero, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss_nonneg z), pow_one]
      have hmeas_F (t : ℝ) : AEStronglyMeasurable (fun z : E → ℂ => gauss z * X i z * (‖herm (u i) z‖ ^ 2) ^ t) volume :=
        (((gauss_continuous' (E := E)).measurable.mul hmeas_X).mul (hcont_h.measurable.pow_const t)).aestronglyMeasurable
      have hmeas_F' : AEStronglyMeasurable (fun z : E → ℂ => gauss z * (X i z) ^ 2 * (‖herm (u i) z‖ ^ 2) ^ (0 : ℝ)) volume :=
        (((gauss_continuous' (E := E)).measurable.mul (hmeas_X.pow_const 2)).mul (hcont_h.measurable.pow_const 0)).aestronglyMeasurable
      have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun t z => gauss z * X i z * (‖herm (u i) z‖ ^ 2) ^ t)
        (F' := fun t z => gauss z * (X i z) ^ 2 * (‖herm (u i) z‖ ^ 2) ^ t)
        (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4))
        (Eventually.of_forall hmeas_F)
        h_int0
        hmeas_F'
        (by
          filter_upwards [hae_u] with z hz t ht
          have hpos : 0 < ‖herm (u i) z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (gauss_nonneg z) (sq_nonneg _)) (Real.rpow_pos_of_pos hpos _).le)]
          dsimp only [Pi.add_apply]
          rw [← mul_add, mul_left_comm, mul_assoc, ← sq_abs]
          exact mul_le_mul_of_nonneg_left (hC t ht _ hpos) (gauss_nonneg z))
        ((hint_a.add hint_b).const_mul C)
        (by
          filter_upwards [hae_u] with z hz t _
          have hpos : 0 < ‖herm (u i) z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
          have h := (hasDerivAt_const_rpow' hpos t).const_mul (gauss z * X i z)
          convert h using 1; dsimp [X]; ring)).2
      simp only [Real.rpow_zero, mul_one] at hd
      exact hd.congr_of_eventuallyEq h1_near
    -- Now compute iteratedDeriv 2 (log Γ(1 + t)) at 0 from h1 and h2
    have hlog_d1_near : deriv (fun s : ℝ => Real.log (Real.Gamma (1 + s))) =ᶠ[𝓝 (0 : ℝ)]
        fun s => deriv (fun t : ℝ => Real.Gamma (1 + t)) s / Real.Gamma (1 + s) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with s hs
      rw [Set.mem_Ioi] at hs
      have hGpos : 0 < Real.Gamma (1 + s) := Real.Gamma_pos_of_pos (by linarith)
      have hdiff : DifferentiableAt ℝ (fun t : ℝ => Real.Gamma (1 + t)) s :=
        (Real.differentiableAt_Gamma (fun m => by intro h; linarith [Nat.cast_nonneg (α := ℝ) m])).comp s
          ((differentiableAt_id).const_add 1)
      exact (hdiff.hasDerivAt.log hGpos.ne').deriv
    have hdiv := h2.fun_div h1 (by simp : Real.Gamma (1 + (0 : ℝ)) ≠ 0)
    have hlog_d2 := hdiv.congr_of_eventuallyEq hlog_d1_near
    rw [iteratedDeriv_succ, iteratedDeriv_one, hlog_d2.deriv]
    simp only [add_zero, Real.Gamma_one, mul_one, one_pow, div_one, ← hG1]
    have hintX1 : Integrable (fun z : E → ℂ => gauss z * X i z) := by
      refine (integrable_gauss_log_pow (u i) (hu_rad i) 1).mono'
        ((gauss_continuous' (E := E)).measurable.mul
          (Real.measurable_log.comp (by unfold herm; fun_prop : Continuous fun z : E → ℂ => ‖herm (u i) z‖ ^ 2).measurable)).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss_nonneg z), pow_one]
    have hintX2 : Integrable (fun z : E → ℂ => gauss z * (X i z) ^ 2) :=
      (integrable_gauss_log_pow (u i) (hu_rad i) 2).congr (Eventually.of_forall fun z => by dsimp [X]; rw [sq_abs])
    have hint21 : Integrable (fun z : E → ℂ =>
        gauss z * (X i z) ^ 2 - (2 * deriv Real.Gamma 1) * (gauss z * X i z)) :=
      hintX2.sub (hintX1.const_mul _)
    have hfun : (fun z : E → ℂ => gauss z * (X i z - deriv Real.Gamma 1) ^ 2) =
        fun z => (gauss z * (X i z) ^ 2 - (2 * deriv Real.Gamma 1) * (gauss z * X i z)) +
          (deriv Real.Gamma 1) ^ 2 * gauss z := by funext z; ring
    rw [hfun, integral_add hint21 ((gauss_integrable' (E := E)).const_mul _),
      integral_sub hintX2 (hintX1.const_mul _), integral_const_mul, integral_const_mul,
      gauss_total E, h1.deriv, ← hG1]
    ring
  -- Now compute deriv (rayLog v α) 0 and iteratedDeriv 2 (rayLog v α) 0
  have hlogM_d1_near : deriv (fun s : ℝ => Real.log (mixedMass v (fun i => s * α i))) =ᶠ[𝓝 (0 : ℝ)]
      fun s => deriv (fun t : ℝ => mixedMass v (fun i => t * α i)) s / mixedMass v (fun i => s * α i) := by
    filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hts_pos)] with s hs
    rw [Set.mem_Ioi] at hs
    have hpos := rayMass_pos_of_gt v hv hd hα hs
    have hc := rayMassC_hasDerivAt v hv hd hα (w₀ := (s : ℂ)) (by simpa using hs)
    have hdiff : DifferentiableAt ℝ (fun t : ℝ => mixedMass v (fun i => t * α i)) s := by
      have h := (hasDerivAt_re_comp_ofReal hc).differentiableAt
      have hfun : (fun t : ℝ => (rayMassC v α (t : ℂ)).re) = fun t => mixedMass v (fun i => t * α i) := by
        funext t; rw [rayMassC_ofReal v hv hd α t, Complex.ofReal_re]
      rwa [hfun] at h
    exact (hdiff.hasDerivAt.log hpos.ne').deriv
  have hmass0 : mixedMass v (fun i => (0 : ℝ) * α i) = 1 := by
    unfold mixedMass productWeight; simp [gauss_total E]
  have hmass0' : mixedMass v (fun _ => (0 : ℝ)) = 1 := by simpa only [zero_mul] using hmass0
  have hlogM_d1 : HasDerivAt (fun t : ℝ => Real.log (mixedMass v (fun i => t * α i)))
      (∫ z : E → ℂ, gauss z * Real.log (rayProd v α z)) 0 := by
    simpa [hmass0'] using hmass_d1.log (by rw [hmass0]; exact one_ne_zero)
  have hlogM_d2 : HasDerivAt (deriv (fun t : ℝ => Real.log (mixedMass v (fun i => t * α i))))
      ((∫ z : E → ℂ, gauss z * (Real.log (rayProd v α z)) ^ 2) -
        (∫ z : E → ℂ, gauss z * Real.log (rayProd v α z)) ^ 2) 0 := by
    have hdiv := hmass_d2.fun_div hmass_d1 (by rw [hmass0]; exact one_ne_zero)
    have hres := hdiv.congr_of_eventuallyEq hlogM_d1_near
    simpa [hmass0', hmass_d1.deriv, sq] using hres
  have hG_d1 (i : I) : HasDerivAt (fun t : ℝ => Real.log (Real.Gamma (1 + t * α i)))
      (α i * deriv Real.Gamma 1) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => 1 + t * α i) (α i) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (α i)).const_add 1
    have hdiff : DifferentiableAt ℝ Real.Gamma (1 + (0 : ℝ) * α i) :=
      Real.differentiableAt_Gamma (fun m => by intro h; simp at h; linarith [Nat.cast_nonneg (α := ℝ) m])
    have hg := (hdiff.hasDerivAt.comp (0 : ℝ) hlin).log (by simp)
    dsimp only [Function.comp_def] at hg
    simpa [mul_comm] using hg
  have hG_d2 (i : I) : HasDerivAt (deriv (fun t : ℝ => Real.log (Real.Gamma (1 + t * α i))))
      ((α i) ^ 2 * iteratedDeriv 2 (fun t : ℝ => Real.log (Real.Gamma (1 + t))) 0) 0 := by
    have hnear : deriv (fun t : ℝ => Real.log (Real.Gamma (1 + t * α i))) =ᶠ[𝓝 (0 : ℝ)]
        fun t => deriv (fun s : ℝ => Real.log (Real.Gamma (1 + s))) (t * α i) * α i := by
      filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr (div_pos zero_lt_one (hα i)))] with t ht
      rw [Set.mem_Ioi] at ht
      have hpos : 0 < 1 + t * α i := by
        have h1 : -(1 / α i) * α i < t * α i := mul_lt_mul_of_pos_right ht (hα i)
        have h2 : -(1 / α i) * α i = -1 := by field_simp [(hα i).ne']
        linarith
      have hdiff : DifferentiableAt ℝ (fun s : ℝ => Real.log (Real.Gamma (1 + s))) (t * α i) :=
        ((Real.differentiableAt_Gamma (fun m => by intro h; dsimp at h; linarith [Nat.cast_nonneg (α := ℝ) m])).comp (t * α i)
          ((differentiableAt_id).const_add 1)).log (Real.Gamma_pos_of_pos hpos).ne'
      have h := hdiff.hasDerivAt.comp t ((hasDerivAt_id' t).mul_const (α i))
      simpa [Function.comp_def] using h.deriv
    have hana_G : AnalyticAt ℝ (fun s : ℝ => Real.log (Real.Gamma (1 + s))) 0 := by
      have hdiff : DifferentiableOn ℂ (fun w : ℂ => Complex.Gamma (1 + w)) {w : ℂ | -1 < w.re} := by
        intro w hw
        have hw' : -1 < w.re := hw
        have hne : ∀ m : ℕ, 1 + w ≠ -(m : ℂ) := by
          intro m heq; have hre := congrArg Complex.re heq
          simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) m]
        exact ((Complex.differentiableAt_Gamma _ hne).comp w (differentiableAt_id.const_add 1)).differentiableWithinAt
      have hanaC := hdiff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
      have hanaR : AnalyticAt ℝ (fun s : ℝ => (Complex.Gamma (1 + (s : ℂ))).re) 0 :=
        analyticAt_re_of_holo (hanaC (0 : ℂ) (by simp))
      have heq : (fun s : ℝ => (Complex.Gamma (1 + (s : ℂ))).re) = fun s => Real.Gamma (1 + s) := by
        funext s; rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.ofReal_re]
      rw [heq] at hanaR
      exact AnalyticAt.comp (g := Real.log) (f := fun s : ℝ => Real.Gamma (1 + s))
        (analyticAt_log_pos (by simp : 0 < Real.Gamma (1 + (0 : ℝ)))) hanaR
    have hd_diff : DifferentiableAt ℝ (deriv (fun s : ℝ => Real.log (Real.Gamma (1 + s)))) 0 :=
      hana_G.deriv.differentiableAt
    have hd_diff' : HasDerivAt (deriv (fun s : ℝ => Real.log (Real.Gamma (1 + s))))
        (deriv (deriv (fun s : ℝ => Real.log (Real.Gamma (1 + s)))) 0) ((0 : ℝ) * α i) := by
      simpa using hd_diff.hasDerivAt
    have hcomp := (hd_diff'.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).mul_const (α i))).mul_const (α i)
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hcomp' : HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => Real.log (Real.Gamma (1 + s))) (t * α i) * α i)
        ((α i) ^ 2 * deriv (deriv (fun s : ℝ => Real.log (Real.Gamma (1 + s)))) 0) 0 := by
      convert hcomp using 1
      · funext t; simp
      · simp [sq]; ring
    exact hcomp'.congr_of_eventuallyEq hnear
  -- Connect rayLog to log(mixedMass) - ∑ log(Gamma(1 + t*α_i)) near 0
  have hrayLog_near : rayLog v α =ᶠ[𝓝 (0 : ℝ)]
      fun t => Real.log (mixedMass v (fun i => t * α i)) - ∑ i, Real.log (Real.Gamma (1 + t * α i)) := by
    filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hts_pos)] with t ht
    rw [Set.mem_Ioi] at ht
    unfold rayLog
    rw [ray_weight_eq]
    have hmass_p := rayMass_pos_of_gt v hv hd hα ht
    have hgam_p (i : I) : 0 < Real.Gamma (1 + t * α i) := by
      apply Real.Gamma_pos_of_pos
      have hts := (le_div_iff₀ (hα i)).mp (tStar_le_inv_alpha v hv hd α i)
      have h1 : -tStar v α * α i < t * α i := mul_lt_mul_of_pos_right ht (hα i)
      linarith
    have hprod_p : 0 < ∏ i, Real.Gamma (1 + t * α i) := Finset.prod_pos fun i _ => hgam_p i
    change Real.log (mixedMass v (fun i => t * α i) / ∏ i, Real.Gamma (1 + t * α i)) = _
    rw [Real.log_div hmass_p.ne' hprod_p.ne', Real.log_prod fun i _ => (hgam_p i).ne']
  -- Integrability of gauss * X_i and gauss * X_i * X_j
  have hint_X (i : I) : Integrable (fun z : E → ℂ => gauss z * X i z) := by
    refine (integrable_gauss_log_pow (u i) (hu_rad i) 1).mono'
      ((gauss_continuous' (E := E)).measurable.mul
        (Real.measurable_log.comp (by unfold herm; fun_prop : Continuous fun z : E → ℂ => ‖herm (u i) z‖ ^ 2).measurable)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss_nonneg z), pow_one]
  have hint_XX (i j : I) : Integrable (fun z : E → ℂ => gauss z * ((X i z - deriv Real.Gamma 1) * (X j z - deriv Real.Gamma 1))) := by
    have h1 : Integrable (fun z : E → ℂ => gauss z * (X i z - deriv Real.Gamma 1) ^ 2) := by
      have h2 := integrable_gauss_log_pow (u i) (hu_rad i) 2
      have h1' := integrable_gauss_log_pow (u i) (hu_rad i) 1
      refine ((h2.add ((h1'.const_mul (2 * |deriv Real.Gamma 1|)).add ((gauss_integrable' (E := E)).const_mul ((deriv Real.Gamma 1) ^ 2))))).mono'
        ((gauss_continuous' (E := E)).measurable.mul
          (((Real.measurable_log.comp (by unfold herm; fun_prop : Continuous fun z : E → ℂ => ‖herm (u i) z‖ ^ 2).measurable).sub measurable_const).pow_const 2)).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (gauss_nonneg z) (sq_nonneg _))]
      dsimp only [Pi.add_apply]; rw [pow_one]
      have htri : |X i z - deriv Real.Gamma 1| ≤ |X i z| + |deriv Real.Gamma 1| := abs_sub _ _
      have hsq : (X i z - deriv Real.Gamma 1) ^ 2 ≤ (|X i z| + |deriv Real.Gamma 1|) ^ 2 := by
        rw [← sq_abs (X i z - deriv Real.Gamma 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) htri 2
      have hexp : (|X i z| + |deriv Real.Gamma 1|) ^ 2 = |X i z| ^ 2 + 2 * |deriv Real.Gamma 1| * |X i z| + (deriv Real.Gamma 1) ^ 2 := by
        calc (|X i z| + |deriv Real.Gamma 1|) ^ 2
            = |X i z| ^ 2 + 2 * |deriv Real.Gamma 1| * |X i z| + |deriv Real.Gamma 1| ^ 2 := by ring
          _ = |X i z| ^ 2 + 2 * |deriv Real.Gamma 1| * |X i z| + (deriv Real.Gamma 1) ^ 2 := by rw [sq_abs (deriv Real.Gamma 1)]
      nlinarith [gauss_nonneg z]
    have h2 : Integrable (fun z : E → ℂ => gauss z * (X j z - deriv Real.Gamma 1) ^ 2) := by
      have h2' := integrable_gauss_log_pow (u j) (hu_rad j) 2
      have h1' := integrable_gauss_log_pow (u j) (hu_rad j) 1
      refine ((h2'.add ((h1'.const_mul (2 * |deriv Real.Gamma 1|)).add ((gauss_integrable' (E := E)).const_mul ((deriv Real.Gamma 1) ^ 2))))).mono'
        ((gauss_continuous' (E := E)).measurable.mul
          (((Real.measurable_log.comp (by unfold herm; fun_prop : Continuous fun z : E → ℂ => ‖herm (u j) z‖ ^ 2).measurable).sub measurable_const).pow_const 2)).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (gauss_nonneg z) (sq_nonneg _))]
      dsimp only [Pi.add_apply]; rw [pow_one]
      have htri : |X j z - deriv Real.Gamma 1| ≤ |X j z| + |deriv Real.Gamma 1| := abs_sub _ _
      have hsq : (X j z - deriv Real.Gamma 1) ^ 2 ≤ (|X j z| + |deriv Real.Gamma 1|) ^ 2 := by
        rw [← sq_abs (X j z - deriv Real.Gamma 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) htri 2
      have hexp : (|X j z| + |deriv Real.Gamma 1|) ^ 2 = |X j z| ^ 2 + 2 * |deriv Real.Gamma 1| * |X j z| + (deriv Real.Gamma 1) ^ 2 := by
        calc (|X j z| + |deriv Real.Gamma 1|) ^ 2
            = |X j z| ^ 2 + 2 * |deriv Real.Gamma 1| * |X j z| + |deriv Real.Gamma 1| ^ 2 := by ring
          _ = |X j z| ^ 2 + 2 * |deriv Real.Gamma 1| * |X j z| + (deriv Real.Gamma 1) ^ 2 := by rw [sq_abs (deriv Real.Gamma 1)]
      nlinarith [gauss_nonneg z]
    refine ((h1.add h2).const_mul (1 / 2 : ℝ)).mono'
      ((gauss_continuous' (E := E)).measurable.mul
        (((Real.measurable_log.comp (by unfold herm; fun_prop : Continuous fun z : E → ℂ => ‖herm (u i) z‖ ^ 2).measurable).sub measurable_const).mul
         ((Real.measurable_log.comp (by unfold herm; fun_prop : Continuous fun z : E → ℂ => ‖herm (u j) z‖ ^ 2).measurable).sub measurable_const))).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss_nonneg z), abs_mul]
    dsimp only [Pi.add_apply]
    have hab := two_mul_le_add_sq |X i z - deriv Real.Gamma 1| |X j z - deriv Real.Gamma 1|
    simp only [sq_abs] at hab
    nlinarith [gauss_nonneg z]
  -- Evaluate μ_W = ∫ g * log W
  have hmean_W : (∫ z : E → ℂ, gauss z * Real.log (rayProd v α z)) =
      c₀ + ∑ i, α i * deriv Real.Gamma 1 := by
    have hae : ∀ᵐ z : E → ℂ ∂volume,
        gauss z * Real.log (rayProd v α z) =
          c₀ * gauss z + ∑ i, α i * (gauss z * X i z) := by
      filter_upwards [hlog_split] with z hz
      rw [hz, mul_add, mul_comm (gauss z) c₀, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [integral_congr_ae hae, integral_add ((gauss_integrable' (E := E)).const_mul c₀)
      (integrable_finsetSum _ fun i _ => (hint_X i).const_mul _),
      integral_const_mul, gauss_total E, mul_one,
      integral_finsetSum _ fun i _ => (hint_X i).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, (hmarg_moments i).1]
  -- Part 1: deriv (rayLog v α) 0 = c₀
  have hd1_ray : deriv (rayLog v α) 0 = c₀ := by
    have hd_sub := hlogM_d1.fun_sub (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hG_d1 i)
    rw [(hd_sub.congr_of_eventuallyEq hrayLog_near).deriv, hmean_W]
    ring
  -- Part 2: iteratedDeriv 2 (rayLog v α) 0
  have hd2_ray : iteratedDeriv 2 (rayLog v α) 0 =
      ∑ i, ∑ j ∈ Finset.univ.erase i, α i * α j *
        ∑' k : ℕ, (‖M i j‖ ^ 2 / ((M i i).re * (M j j).re)) ^ (k + 1) / ((k + 1 : ℝ) ^ 2) := by
    have hd1_near : deriv (rayLog v α) =ᶠ[𝓝 (0 : ℝ)]
        fun t => deriv (fun s => Real.log (mixedMass v (fun i => s * α i))) t -
          ∑ i, deriv (fun s => Real.log (Real.Gamma (1 + s * α i))) t := by
      filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hts_pos)] with t ht
      rw [Set.mem_Ioi] at ht
      have hev_t : rayLog v α =ᶠ[𝓝 t]
          fun s => Real.log (mixedMass v (fun i => s * α i)) - ∑ i, Real.log (Real.Gamma (1 + s * α i)) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        rw [Set.mem_Ioi] at hs
        unfold rayLog; rw [ray_weight_eq]
        have hmass_p := rayMass_pos_of_gt v hv hd hα hs
        have hgam_p (i : I) : 0 < Real.Gamma (1 + s * α i) := by
          apply Real.Gamma_pos_of_pos
          have hts := (le_div_iff₀ (hα i)).mp (tStar_le_inv_alpha v hv hd α i)
          have h1 : -tStar v α * α i < s * α i := mul_lt_mul_of_pos_right hs (hα i)
          linarith
        change Real.log (mixedMass v (fun i => s * α i) / ∏ i, Real.Gamma (1 + s * α i)) = _
        rw [Real.log_div hmass_p.ne' (Finset.prod_pos fun i _ => hgam_p i).ne',
          Real.log_prod fun i _ => (hgam_p i).ne']
      rw [Filter.EventuallyEq.deriv_eq hev_t]
      have hdiff1 : DifferentiableAt ℝ (fun s => Real.log (mixedMass v (fun i => s * α i))) t := by
        have hpos := rayMass_pos_of_gt v hv hd hα ht
        have hc := rayMassC_hasDerivAt v hv hd hα (w₀ := (t : ℂ)) (by simpa using ht)
        have h := (hasDerivAt_re_comp_ofReal hc).differentiableAt
        have hfun : (fun s : ℝ => (rayMassC v α (s : ℂ)).re) = fun s => mixedMass v (fun i => s * α i) := by
          funext s; rw [rayMassC_ofReal v hv hd α s, Complex.ofReal_re]
        rw [hfun] at h
        exact h.log hpos.ne'
      have hdiff2 (i : I) : DifferentiableAt ℝ (fun s => Real.log (Real.Gamma (1 + s * α i))) t := by
        have hpos : 0 < 1 + t * α i := by
          have hts := (le_div_iff₀ (hα i)).mp (tStar_le_inv_alpha v hv hd α i)
          have h1 : -tStar v α * α i < t * α i := mul_lt_mul_of_pos_right ht (hα i)
          linarith
        exact ((Real.differentiableAt_Gamma (fun m => by intro h; linarith [Nat.cast_nonneg (α := ℝ) m])).comp t
          ((differentiableAt_id.mul_const (α i)).const_add 1)).log (Real.Gamma_pos_of_pos hpos).ne'
      rw [deriv_fun_sub hdiff1 (DifferentiableAt.fun_sum fun i _ => hdiff2 i),
        deriv_fun_sum fun i _ => hdiff2 i]
    have hd2_at := (hlogM_d2.fun_sub (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hG_d2 i)).congr_of_eventuallyEq hd1_near
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2_at.deriv]
    -- Expand variance of log(rayProd v α z) = ∑_i α_i (X_i - μ_0)
    have hvar_eq : (∫ z : E → ℂ, gauss z * (Real.log (rayProd v α z)) ^ 2) -
        (∫ z : E → ℂ, gauss z * Real.log (rayProd v α z)) ^ 2 =
        ∫ z : E → ℂ, gauss z * (∑ i, α i * (X i z - deriv Real.Gamma 1)) ^ 2 := by
      set μW := ∫ z : E → ℂ, gauss z * Real.log (rayProd v α z)
      have hae_diff : ∀ᵐ z : E → ℂ ∂volume,
          Real.log (rayProd v α z) - μW = ∑ i, α i * (X i z - deriv Real.Gamma 1) := by
        filter_upwards [hlog_split] with z hz
        rw [hz, show μW = c₀ + ∑ i, α i * deriv Real.Gamma 1 from hmean_W]
        simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
      have hae_sq : ∀ᵐ z : E → ℂ ∂volume,
          gauss z * (∑ i, α i * (X i z - deriv Real.Gamma 1)) ^ 2 =
            gauss z * (Real.log (rayProd v α z) - μW) ^ 2 := by
        filter_upwards [hae_diff] with z hz; rw [hz]
      rw [integral_congr_ae hae_sq]
      have hint_W2 : Integrable (fun z : E → ℂ => gauss z * (Real.log (rayProd v α z)) ^ 2) := by
        have hsum_int : Integrable (fun z : E → ℂ =>
            gauss z * (∑ i, α i * (X i z - deriv Real.Gamma 1)) ^ 2) := by
          have hrew : (fun z : E → ℂ => gauss z * (∑ i, α i * (X i z - deriv Real.Gamma 1)) ^ 2) =
              fun z => ∑ i, ∑ j, (α i * α j) * (gauss z * ((X i z - deriv Real.Gamma 1) * (X j z - deriv Real.Gamma 1))) := by
            funext z; rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hrew]
          exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint_XX i j).const_mul _
        have hint_W1 : Integrable (fun z : E → ℂ => gauss z * Real.log (rayProd v α z)) := by
          have hae : ∀ᵐ z : E → ℂ ∂volume,
              c₀ * gauss z + ∑ i, α i * (gauss z * X i z) = gauss z * Real.log (rayProd v α z) := by
            filter_upwards [hlog_split] with z hz
            rw [hz, mul_add, mul_comm (gauss z) c₀, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun i _ => by ring
          exact (((gauss_integrable' (E := E)).const_mul c₀).add
            (integrable_finsetSum _ fun i _ => (hint_X i).const_mul _)).congr hae
        have hae2 : ∀ᵐ z : E → ℂ ∂volume,
            gauss z * (∑ i, α i * (X i z - deriv Real.Gamma 1)) ^ 2 +
              (2 * μW) * (gauss z * Real.log (rayProd v α z)) - μW ^ 2 * gauss z =
            gauss z * (Real.log (rayProd v α z)) ^ 2 := by
          filter_upwards [hae_diff] with z hz; rw [← hz]; ring
        exact ((hsum_int.add (hint_W1.const_mul (2 * μW))).sub ((gauss_integrable' (E := E)).const_mul (μW ^ 2))).congr hae2
      have hint_W1 : Integrable (fun z : E → ℂ => gauss z * Real.log (rayProd v α z)) := by
        have hae : ∀ᵐ z : E → ℂ ∂volume,
            c₀ * gauss z + ∑ i, α i * (gauss z * X i z) = gauss z * Real.log (rayProd v α z) := by
          filter_upwards [hlog_split] with z hz
          rw [hz, mul_add, mul_comm (gauss z) c₀, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        exact (((gauss_integrable' (E := E)).const_mul c₀).add
          (integrable_finsetSum _ fun i _ => (hint_X i).const_mul _)).congr hae
      have hint21 : Integrable (fun z : E → ℂ =>
          gauss z * (Real.log (rayProd v α z)) ^ 2 - (2 * μW) * (gauss z * Real.log (rayProd v α z))) :=
        hint_W2.sub (hint_W1.const_mul _)
      have hfun : (fun z : E → ℂ => gauss z * (Real.log (rayProd v α z) - μW) ^ 2) =
          fun z => (gauss z * (Real.log (rayProd v α z)) ^ 2 -
            (2 * μW) * (gauss z * Real.log (rayProd v α z))) + μW ^ 2 * gauss z := by funext z; ring
      rw [hfun, integral_add hint21 ((gauss_integrable' (E := E)).const_mul _),
        integral_sub hint_W2 (hint_W1.const_mul _), integral_const_mul, integral_const_mul, gauss_total E]
      dsimp [μW]; ring
    rw [hvar_eq]
    have hexpand : (fun z : E → ℂ => gauss z * (∑ i, α i * (X i z - deriv Real.Gamma 1)) ^ 2) =
        fun z => ∑ i, ∑ j, (α i * α j) * (gauss z * ((X i z - deriv Real.Gamma 1) * (X j z - deriv Real.Gamma 1))) := by
      funext z; rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hexpand, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint_XX i j).const_mul _]
    have hsplit_i (i : I) :
        (∫ z : E → ℂ, ∑ j, (α i * α j) * (gauss z * ((X i z - deriv Real.Gamma 1) * (X j z - deriv Real.Gamma 1)))) =
        (α i) ^ 2 * iteratedDeriv 2 (fun t : ℝ => Real.log (Real.Gamma (1 + t))) 0 +
        ∑ j ∈ Finset.univ.erase i, (α i * α j) *
          ∑' k : ℕ, (‖M i j‖ ^ 2 / ((M i i).re * (M j j).re)) ^ (k + 1) / ((k + 1 : ℝ) ^ 2) := by
      rw [integral_finsetSum _ fun j _ => (hint_XX i j).const_mul _,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), integral_const_mul]
      congr 1
      · simp_rw [← sq]; rw [(hmarg_moments i).2]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul]
        congr 1
        have hcov := cov_log_pair (u i) (u j) (hu_rad i) (hu_rad j)
        have hsub : (∫ z : E → ℂ, gauss z * ((X i z - deriv Real.Gamma 1) * (X j z - deriv Real.Gamma 1))) =
            ∫ z : E → ℂ, gauss z * ((X i z - ∫ z' : E → ℂ, gauss z' * X i z') *
              (X j z - ∫ z' : E → ℂ, gauss z' * X j z')) := by
          rw [(hmarg_moments i).1, (hmarg_moments j).1]
        rw [hsub]
        simpa only [X, hu_corr i j] using hcov
    simp_rw [hsplit_i, Finset.sum_add_distrib, add_sub_cancel_left]
  refine ⟨hd1_ray, hd2_ray, ?_, ?_⟩
  · rw [hd2_ray]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hα i).le (hα j).le)
        (tsum_nonneg fun k => div_nonneg (pow_nonneg (div_nonneg (sq_nonneg _) (mul_pos (hd i) (hd j)).le) _) (by positivity))
  · intro hnd
    rw [hd2_ray]
    unfold Diag at hnd; push Not at hnd
    obtain ⟨i₀, j₀, hij₀, hM₀⟩ := hnd
    have hj₀_mem : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hij₀.symm, Finset.mem_univ j₀⟩
    have hq_pos : 0 < ‖M i₀ j₀‖ ^ 2 / ((M i₀ i₀).re * (M j₀ j₀).re) :=
      div_pos (sq_pos_of_pos (norm_pos_iff.mpr hM₀)) (mul_pos (hd i₀) (hd j₀))
    have hq_le1 : ‖M i₀ j₀‖ ^ 2 / ((M i₀ i₀).re * (M j₀ j₀).re) ≤ 1 := by
      rw [← hu_corr i₀ j₀]; have := herm_cs' (u i₀) (u j₀); rw [hu_rad i₀, hu_rad j₀, mul_one] at this; exact this
    have hsumm : Summable (fun k : ℕ => (‖M i₀ j₀‖ ^ 2 / ((M i₀ i₀).re * (M j₀ j₀).re)) ^ (k + 1) / ((k + 1 : ℝ) ^ 2)) := by
      have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      have h1 : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) := by
        simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
      refine Summable.of_nonneg_of_le (fun k => div_nonneg (pow_nonneg hq_pos.le _) (by positivity)) (fun k => ?_) h1
      exact div_le_div_of_nonneg_right (pow_le_one₀ hq_pos.le hq_le1) (by positivity)
    have htsum_pos : 0 < ∑' k : ℕ, (‖M i₀ j₀‖ ^ 2 / ((M i₀ i₀).re * (M j₀ j₀).re)) ^ (k + 1) / ((k + 1 : ℝ) ^ 2) := by
      have hle := hsumm.le_tsum 0 (fun k _ => div_nonneg (pow_nonneg hq_pos.le _) (by positivity))
      have h0 : 0 < (‖M i₀ j₀‖ ^ 2 / ((M i₀ i₀).re * (M j₀ j₀).re)) ^ (0 + 1) / (((0 : ℕ) + 1 : ℝ) ^ 2) := by
        simpa using hq_pos
      exact lt_of_lt_of_le h0 hle
    exact Finset.sum_pos'
      (fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hα i).le (hα j).le)
          (tsum_nonneg fun k => div_nonneg (pow_nonneg (div_nonneg (sq_nonneg _) (mul_pos (hd i) (hd j)).le) _) (by positivity)))
      ⟨i₀, Finset.mem_univ i₀,
        Finset.sum_pos'
          (fun j _ => mul_nonneg (mul_nonneg (hα i₀).le (hα j).le)
            (tsum_nonneg fun k => div_nonneg (pow_nonneg (div_nonneg (sq_nonneg _) (mul_pos (hd i₀) (hd j)).le) _) (by positivity)))
          ⟨j₀, hj₀_mem, mul_pos (mul_pos (hα i₀) (hα j₀)) htsum_pos⟩⟩

/-- Theorem 5 (`th:dual`), Part 1: Full domain, real analyticity, convexity, strictness, and
diagonal affinity of `rayLog v α` on `(-t_*, ∞)`. -/
theorem ray_negative_theorem [Nonempty I] [Nonempty E] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {α : I → ℝ} (hα : ∀ i, 0 < α i) :
    (∀ t : ℝ, Integrable (rayWeight v α t) ↔ -tStar v α < t) ∧
    AnalyticOnNhd ℝ (rayLog v α) (Set.Ioi (-tStar v α)) ∧
    ConvexOn ℝ (Set.Ioi (-tStar v α)) (rayLog v α) ∧
    (∀ t : ℝ, -tStar v α < t →
      0 ≤ iteratedDeriv 2 (rayLog v α) t ∧ (¬Diag M → 0 < iteratedDeriv 2 (rayLog v α) t)) ∧
    (Diag M → ∀ t : ℝ, -tStar v α < t → rayLog v α t = t * ∑ i, α i * Real.log (M i i).re) := by
  have hana := rayLog_analyticOnNhd v hv hd hα
  have hcurv : ∀ t : ℝ, -tStar v α < t →
      0 ≤ iteratedDeriv 2 (rayLog v α) t ∧ (¬Diag M → 0 < iteratedDeriv 2 (rayLog v α) t) := by
    intro t ht
    rcases lt_trichotomy t 0 with hneg | rfl | hpos
    · exact rayLog_neg_curvature v hv hd hα ht hneg
    · exact ⟨(origin_curvature v hv hd hα).2.2.1, (origin_curvature v hv hd hα).2.2.2⟩
    · have hu := (unified_ray_theorem v hv hd α hα).2.2.2.2 t hpos
      exact ⟨hu.2.1.trans hu.2.2.1, fun hnd => (hu.2.2.2 hnd).1.trans (hu.2.2.2 hnd).2⟩
  have hcont : ContinuousOn (rayLog v α) (Set.Ioi (-tStar v α)) := hana.continuousOn
  have hdiff1 : DifferentiableOn ℝ (rayLog v α) (interior (Set.Ioi (-tStar v α))) := by
    rw [interior_Ioi]; exact hana.differentiableOn
  have hdiff2 : DifferentiableOn ℝ (deriv (rayLog v α)) (interior (Set.Ioi (-tStar v α))) := by
    rw [interior_Ioi]; exact hana.deriv.differentiableOn
  have hconv : ConvexOn ℝ (Set.Ioi (-tStar v α)) (rayLog v α) := by
    refine convexOn_of_deriv2_nonneg (convex_Ioi _) hcont hdiff1 hdiff2 fun t ht => ?_
    rw [interior_Ioi] at ht
    have h2 := (hcurv t ht).1
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2
  refine ⟨fun t => by rw [ray_weight_eq]; exact ray_integrable_iff v hv hd hα t,
    hana, hconv, hcurv, fun hdiag t ht => ?_⟩
  have hts_pos : 0 < tStar v α := tStar_pos v hv hd hα
  have haff_ana : AnalyticOnNhd ℝ (fun s : ℝ => s * ∑ i, α i * Real.log (M i i).re) (Set.Ioi (-tStar v α)) :=
    analyticOnNhd_id.mul analyticOnNhd_const
  have hfreq : ∃ᶠ s in 𝓝[≠] (1 : ℝ),
      rayLog v α s = (fun s : ℝ => s * ∑ i, α i * Real.log (M i i).re) s := by
    have h1 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), 0 ≤ s :=
      nhdsWithin_le_nhds (Ici_mem_nhds zero_lt_one)
    exact (h1.mono fun s hs => ray_diagonal v hv hd α hdiag hα hs).frequently
  exact hana.eqOn_of_preconnected_of_frequently_eq haff_ana isPreconnected_Ioi
    (by simp only [Set.mem_Ioi]; linarith) hfreq ht

end OriginFormula

section ReciprocityAndEntireExtension

variable {I E F : Type} [Fintype I] [Fintype E] [Fintype F]
    [DecidableEq I] [DecidableEq E] [DecidableEq F]

omit [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F] in
lemma posDef_inv_diag_iff {M : Matrix I I ℂ} (hM : M.PosDef) : Diag M⁻¹ ↔ Diag M := by
  have hfwd : ∀ {A : Matrix I I ℂ}, A.PosDef → Diag A → Diag A⁻¹ := by
    intro A hA hdiag
    have hA_eq : A = Matrix.diagonal (fun i => A i i) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, hdiag i j hij]
    have hdet_ne : ∀ i, A i i ≠ 0 := by
      have hdet : A.det ≠ 0 := by
        intro h0; exact (posDef_det_real_pos hA).1.ne' (by simp [h0])
      rw [hA_eq, Matrix.det_diagonal] at hdet
      exact fun i => Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ i)
    have hinv_eq : A⁻¹ = Matrix.diagonal (fun i => (A i i)⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hA_eq, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [hdet_ne i]
      · simp [hij]
    intro i j hij; rw [hinv_eq]; simp [hij]
  constructor
  · intro h
    have h1 := hfwd hM.inv h
    have hM_unit : IsUnit M.det :=
      isUnit_iff_ne_zero.mpr (fun h0 => (posDef_det_real_pos hM).1.ne' (by simp [h0]))
    have hinv_inv : (M⁻¹)⁻¹ = M := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul M hM_unit)
    rwa [hinv_inv] at h1
  · exact hfwd hM

omit [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F] in
lemma posDef_positiveDiag {M : Matrix I I ℂ} (hM : M.PosDef) : PositiveDiag M := by
  intro i
  obtain ⟨v, hv⟩ := gram_vectors hM.posSemidef
  have hMii : M i i = (radiusSq (v i) : ℂ) := by
    rw [hv i i]; change herm (v i) (v i) = _; exact herm_self _
  have hre : (M i i).re = radiusSq (v i) := by rw [hMii, Complex.ofReal_re]
  rw [hre]
  rcases (Finset.sum_nonneg fun k _ => sq_nonneg ‖v i k‖ : 0 ≤ radiusSq (v i)).eq_or_lt with h0 | hpos
  · exfalso
    have hvi : v i = 0 := by
      funext k
      have hle : ‖v i k‖ ^ 2 ≤ radiusSq (v i) :=
        Finset.single_le_sum (fun x _ => sq_nonneg ‖v i x‖) (Finset.mem_univ k)
      unfold radiusSq at hle
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    have hrow : ∀ j, M i j = 0 := fun j => by rw [hv i j]; simp [hvi]
    have hdet0 : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i hrow
    exact (posDef_det_real_pos hM).1.ne' (by simp [hdet0])
  · exact hpos

/-- Determinant reciprocity: `H_M(y) = det(M) · exp(∑ y_i) · H_{M⁻¹}(-y)` for `M > 0`. -/
lemma Hdet_reciprocal {M : Matrix I I ℂ} (hM : M.PosDef)
    (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (w : I → F → ℂ) (hw : ∀ i j, M⁻¹ i j = ∑ x, star (w i x) * w j x)
    (y : I → ℝ) :
    Hdet v y = (M.det).re * Real.exp (∑ i, y i) * Hdet w (-y) := by
  have hM_unit : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr (fun h0 => (posDef_det_real_pos hM).1.ne' (by simp [h0]))
  have hdet_real : M.det = ((M.det).re : ℂ) := Complex.ext rfl (by simp [(posDef_det_real_pos hM).2])
  rw [Hdet_eq_gram v hv y, Hdet_eq_gram w hw (-y)]
  let Dy : Matrix I I ℂ := Matrix.diagonal (fun i => (Real.exp (y i) : ℂ))
  let Dny : Matrix I I ℂ := Matrix.diagonal (fun i => (Real.exp (-y i) : ℂ))
  have hDmul : Dny * Dy = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    · simp [hij]
  have hfac : (1 : Matrix I I ℂ) + M * Dy = M * (1 + M⁻¹ * Dny) * Dy := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc M M⁻¹,
      Matrix.mul_nonsing_inv _ hM_unit, Matrix.one_mul, Matrix.add_mul,
      hDmul, add_comm]
  have hdetDy : Dy.det = ((Real.exp (∑ i, y i) : ℝ) : ℂ) := by
    rw [Matrix.det_diagonal, Real.exp_sum, Complex.ofReal_prod]
  have hdet_eq : ((1 : Matrix I I ℂ) + M * Dy).det =
      M.det * ((1 : Matrix I I ℂ) + M⁻¹ * Dny).det * ((Real.exp (∑ i, y i) : ℝ) : ℂ) := by
    rw [hfac, Matrix.det_mul, Matrix.det_mul, hdetDy]
  -- Both (1 + M * Dy).det and (1 + M⁻¹ * Dny).det are real (equal to Hmat.det)
  have hD_im_zero : ((1 : Matrix I I ℂ) + M⁻¹ * Dny).det.im = 0 := by
    have hV : ((1 : Matrix I I ℂ) + M⁻¹ * Dny).det = (Hmat w (-y)).det := by
      let W : Matrix F I ℂ := fun x i => w i x
      have hM' : M⁻¹ = Wᴴ * W := by
        ext i j; rw [Matrix.mul_apply]; exact hw i j
      have hH' : Hmat w (-y) = 1 + (W * Dny) * Wᴴ := by
        unfold Hmat; congr 1
        ext a b
        rw [Matrix.sum_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
        simp only [Matrix.smul_apply, Matrix.vecMulVec_apply,
          Pi.star_apply, smul_eq_mul, W, Pi.neg_apply]
        ring
      rw [hH', Matrix.det_one_add_mul_comm (W * Dny) Wᴴ, ← Matrix.mul_assoc Wᴴ W Dny, ← hM']
    rw [hV]
    exact (posDef_det_real_pos (Hmat_posDef w (-y))).2
  have hdet_re := congrArg Complex.re hdet_eq
  rw [hdet_real] at hdet_re
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_im, hD_im_zero, mul_zero, add_zero] at hdet_re
  change ((1 : Matrix I I ℂ) + M * Dy).det.re =
    (M.det).re * Real.exp (∑ i, y i) * ((1 : Matrix I I ℂ) + M⁻¹ * Dny).det.re
  rw [hdet_re]
  ring

/-- `detZ` reciprocity on `(-1, 0)` for `M > 0`. -/
lemma detZ_reciprocal [Nonempty I] {M : Matrix I I ℂ} (hM : M.PosDef)
    (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (w : I → F → ℂ) (hw : ∀ i j, M⁻¹ i j = ∑ x, star (w i x) * w j x)
    (s : ℝ) :
    detZ v (fun _ => -s) = ((M.det).re)⁻¹ * detZ w (fun _ => 1 + s) := by
  unfold detZ
  have hmp : MeasurePreserving (MeasurableEquiv.neg (I → ℝ)) volume volume :=
    Measure.measurePreserving_neg volume
  rw [← hmp.integral_comp' (g := fun y : I → ℝ => Real.exp (∑ i, (-s) * y i) / Hdet v y)]
  rw [← integral_const_mul]
  congr 1; funext u
  change Real.exp (∑ i, (-s) * (-u) i) / Hdet v (-u) = _
  rw [Hdet_reciprocal hM v hv w hw (-u), neg_neg]
  have hsum1 : ∑ i, (-s) * (-u) i = s * ∑ i, u i := by
    simp only [Pi.neg_apply, neg_mul_neg, ← Finset.mul_sum]
  have hsum2 : ∑ i, (-u) i = -(∑ i, u i) := by
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]
  have hsum3 : ∑ i, (1 + s) * u i = (∑ i, u i) + s * ∑ i, u i := by
    simp_rw [add_mul, one_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum1, hsum2, hsum3, Real.exp_add, Real.exp_neg]
  have hdet_ne : (M.det).re ≠ 0 := (posDef_det_real_pos hM).1.ne'
  have hexp_ne : Real.exp (∑ i, u i) ≠ 0 := (Real.exp_pos _).ne'
  have hH_ne : Hdet w u ≠ 0 := (posDef_det_real_pos (Hmat_posDef w u)).1.ne'
  field_simp [hdet_ne, hexp_ne, hH_ne]

/-- Reciprocity `Q_s(M) = (det M)⁻¹ Q_{-1-s}(M⁻¹)` on the overlap strip `(-1, 0)`. -/
lemma normalized_reciprocal_strip [Nonempty I] {M : Matrix I I ℂ} (hM : M.PosDef)
    (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (w : I → F → ℂ) (hw : ∀ i j, M⁻¹ i j = ∑ x, star (w i x) * w j x)
    {s : ℝ} (hs0 : -1 < s) (hs1 : s < 0) :
    normalized v s = ((M.det).re)⁻¹ * normalized w (-1 - s) := by
  have hdM : PositiveDiag M := posDef_positiveDiag hM
  have hdMinv : PositiveDiag M⁻¹ := posDef_positiveDiag hM.inv
  have htsM : tStar v (fun _ : I => (1 : ℝ)) = 1 := tStar_eq_one_of_posDef v hv hM
  have htsMinv : tStar w (fun _ : I => (1 : ℝ)) = 1 := tStar_eq_one_of_posDef w hw hM.inv
  have hdom1 : rankDomain v (fun _ : I => -s) := by
    have h := (rankDomain_ray_iff v (α := fun _ => 1) (fun _ => zero_lt_one) hs1).mpr (by rw [htsM]; exact hs0)
    simpa using h
  have hdom2 : rankDomain w (fun _ : I => 1 + s) := by
    have h := (rankDomain_ray_iff w (α := fun _ => 1) (fun _ => zero_lt_one) (by linarith : -1 - s < 0)).mpr
      (by rw [htsMinv]; linarith)
    simpa [show -(-1 - s) = 1 + s by ring] using h
  have hmel1 := (mellin_determinant_eq v hv hdM hdom1).2
  have hmel2 := (mellin_determinant_eq w hw hdMinv hdom2).2
  have hG1 : Real.Gamma (-s) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (1 + s) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hm1 : mixedMass v (fun _ => s) = detZ v (fun _ => -s) / Real.Gamma (-s) ^ Fintype.card I := by
    have h : (fun _ : I => -(-s)) = (fun _ : I => s) := by funext _; ring
    rw [Finset.prod_const, Finset.card_univ] at hmel1
    change Real.Gamma (-s) ^ Fintype.card I * mixedMass v (fun _ => -(-s)) = _ at hmel1
    rw [h] at hmel1
    rw [eq_div_iff (pow_ne_zero _ hG1), mul_comm]; exact hmel1
  have hm2 : mixedMass w (fun _ => -1 - s) = detZ w (fun _ => 1 + s) / Real.Gamma (1 + s) ^ Fintype.card I := by
    have h : (fun _ : I => -(1 + s)) = (fun _ : I => -1 - s) := by funext _; ring
    rw [Finset.prod_const, Finset.card_univ] at hmel2
    change Real.Gamma (1 + s) ^ Fintype.card I * mixedMass w (fun _ => -(1 + s)) = _ at hmel2
    rw [h] at hmel2
    rw [eq_div_iff (pow_ne_zero _ hG2), mul_comm]; exact hmel2
  have hnorm_v : normalized v s = mixedMass v (fun _ => s) / Real.Gamma (1 + s) ^ Fintype.card I :=
    normalized_eq_mixedMass v s
  have hnorm_w : normalized w (-1 - s) = mixedMass w (fun _ => -1 - s) / Real.Gamma (-s) ^ Fintype.card I := by
    rw [normalized_eq_mixedMass w (-1 - s), show 1 + (-1 - s) = -s by ring]
  rw [hnorm_v, hnorm_w, hm1, hm2, detZ_reciprocal hM v hv w hw s]
  field_simp [hG1, hG2]

/-- The entire continuation `F_M : ℂ → ℂ` of `Q_s(M)` for `M > 0`, glued across `(-1, 0)`. -/
def entireQ (v : I → E → ℂ) (w : I → F → ℂ) (M : Matrix I I ℂ) (s : ℂ) : ℂ :=
  if -1 < s.re then rayQC v (fun _ => 1) s else (M.det)⁻¹ * rayQC w (fun _ => 1) (-1 - s)

lemma entireQ_eq_on_strip [Nonempty I] {M : Matrix I I ℂ} (hM : M.PosDef)
    (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (w : I → F → ℂ) (hw : ∀ i j, M⁻¹ i j = ∑ x, star (w i x) * w j x)
    {s : ℂ} (hs0 : -1 < s.re) (hs1 : s.re < 0) :
    rayQC v (fun _ => 1) s = (M.det)⁻¹ * rayQC w (fun _ => 1) (-1 - s) := by
  have hdM : PositiveDiag M := posDef_positiveDiag hM
  have hdMinv : PositiveDiag M⁻¹ := posDef_positiveDiag hM.inv
  have htsM : tStar v (fun _ : I => (1 : ℝ)) = 1 := tStar_eq_one_of_posDef v hv hM
  have htsMinv : tStar w (fun _ : I => (1 : ℝ)) = 1 := tStar_eq_one_of_posDef w hw hM.inv
  have hdet_real : M.det = ((M.det).re : ℂ) := Complex.ext rfl (by simp [(posDef_det_real_pos hM).2])
  let U : Set ℂ := {z : ℂ | -1 < z.re ∧ z.re < 0}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hU_conv : Convex ℝ U := by
    intro a ha b hb x y hx hy hxy
    simp only [U, Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at ha hb ⊢
    rcases hx.eq_or_lt with rfl | hx'
    · have hy1 : y = 1 := by linarith
      subst hy1; simp [hb]
    · constructor <;> nlinarith
  have hU_preconn : IsPreconnected U := hU_conv.isPreconnected
  have hana1 : AnalyticOnNhd ℂ (rayQC v (fun _ => 1)) U := by
    have hd1 := rayQC_differentiableOn v hv hdM (α := fun _ => 1) (fun _ => zero_lt_one)
    rw [htsM] at hd1
    exact (hd1.mono fun z hz => hz.1).analyticOnNhd hU_open
  have hana2 : AnalyticOnNhd ℂ (fun z : ℂ => (M.det)⁻¹ * rayQC w (fun _ => 1) (-1 - z)) U := by
    have hd2 := rayQC_differentiableOn w hw hdMinv (α := fun _ => 1) (fun _ => zero_lt_one)
    rw [htsMinv] at hd2
    have hdiff : DifferentiableOn ℂ (fun z : ℂ => (M.det)⁻¹ * rayQC w (fun _ => 1) (-1 - z)) U := by
      intro z hz
      have hz' : (-1 - z) ∈ {u : ℂ | -1 < u.re} := by
        simp only [Set.mem_ofPred_eq, Complex.sub_re, Complex.neg_re, Complex.one_re]
        linarith [hz.2]
      have hopen2 : IsOpen {u : ℂ | -1 < u.re} := isOpen_lt continuous_const Complex.continuous_re
      have hcomp := (hd2.differentiableAt (hopen2.mem_nhds hz')).comp z
        ((differentiableAt_const (-1 : ℂ)).sub differentiableAt_id)
      exact (hcomp.const_mul _).differentiableWithinAt
    exact hdiff.analyticOnNhd hU_open
  have hreal_eq : ∀ t : ℝ, -1 < t → t < 0 →
      rayQC v (fun _ => 1) (t : ℂ) = (M.det)⁻¹ * rayQC w (fun _ => 1) (-1 - (t : ℂ)) := by
    intro t ht0 ht1
    have hnorm := normalized_reciprocal_strip hM v hv w hw ht0 ht1
    have hLHS : rayQC v (fun _ => 1) (t : ℂ) = (normalized v t : ℂ) := by
      rw [rayQC_ofReal v hv hdM (fun _ => 1) t, normalized_eq_mixedMass v t]
      simp only [mul_one, Finset.prod_const, Finset.card_univ]
    have hRHS : rayQC w (fun _ => 1) (-1 - (t : ℂ)) = (normalized w (-1 - t) : ℂ) := by
      have hc : -1 - (t : ℂ) = ((-1 - t : ℝ) : ℂ) := by push_cast; ring
      rw [hc, rayQC_ofReal w hw hdMinv (fun _ => 1) (-1 - t), normalized_eq_mixedMass w (-1 - t)]
      simp only [mul_one, Finset.prod_const, Finset.card_univ]
    rw [hLHS, hRHS, hnorm, Complex.ofReal_mul, Complex.ofReal_inv, ← hdet_real]
  have hz0 : (-(1 / 2 : ℝ) : ℂ) ∈ U := by simp [U]; norm_num
  have hfreq : ∃ᶠ z in 𝓝[≠] (-(1 / 2 : ℝ) : ℂ),
      rayQC v (fun _ => 1) z = (M.det)⁻¹ * rayQC w (fun _ => 1) (-1 - z) := by
    rw [Filter.frequently_iff]
    intro S hS
    rw [Metric.mem_nhdsWithin_iff] at hS
    obtain ⟨r, hr, hball⟩ := hS
    let t : ℝ := -(1 / 2 : ℝ) + min (r / 2) (1 / 4)
    have hmin_pos : 0 < min (r / 2) (1 / 4) := lt_min (half_pos hr) (by norm_num)
    have hmem : (t : ℂ) ∈ S := by
      apply hball
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, Complex.dist_eq,
          show (t : ℂ) - -((1 / 2 : ℝ) : ℂ) = ((t - -(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs]
        have : t - -(1 / 2 : ℝ) = min (r / 2) (1 / 4) := by dsimp [t]; ring
        rw [this, abs_of_pos hmin_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
      · intro heq
        have hre := congrArg Complex.re heq
        simp only [Complex.ofReal_re, Complex.neg_re, t] at hre
        linarith
    exact ⟨(t : ℂ), hmem, hreal_eq t (by dsimp [t]; linarith [min_le_right (r / 2) (1 / 4)])
      (by dsimp [t]; linarith [min_le_right (r / 2) (1 / 4)])⟩
  exact hana1.eqOn_of_preconnected_of_frequently_eq hana2 hU_preconn hz0 hfreq ⟨hs0, hs1⟩

/-- Theorem 5 (`th:dual`), Part 2: `entireQ` is entire, satisfies `F_M(s) = (det M)⁻¹ F_{M⁻¹}(-1 - s)`
for all `s ∈ ℂ`, agrees with `Q_s(M)` for real `s > -1`, is positive on `ℝ`, and its logarithm is
real analytic and convex on all of `ℝ` with strict positive curvature everywhere iff `¬Diag M`. -/
theorem entire_reciprocity_theorem [Nonempty I] [Nonempty E] [Nonempty F] {M : Matrix I I ℂ}
    (hM : M.PosDef)
    (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (w : I → F → ℂ) (hw : ∀ i j, M⁻¹ i j = ∑ x, star (w i x) * w j x) :
    Differentiable ℂ (entireQ v w M) ∧
    (∀ s : ℂ, entireQ v w M s = (M.det)⁻¹ * entireQ w v M⁻¹ (-1 - s)) ∧
    (∀ s : ℝ, -1 < s → entireQ v w M (s : ℂ) = (normalized v s : ℂ)) ∧
    (∀ s : ℝ, 0 < (entireQ v w M (s : ℂ)).re ∧ (entireQ v w M (s : ℂ)).im = 0) ∧
    (∀ s : ℝ, (entireQ v w M (s : ℂ)).re = ((M.det).re)⁻¹ * (entireQ w v M⁻¹ ((-1 - s : ℝ) : ℂ)).re) ∧
    let L_full (s : ℝ) := Real.log (entireQ v w M (s : ℂ)).re
    AnalyticOnNhd ℝ L_full Set.univ ∧
    ConvexOn ℝ Set.univ L_full ∧
    (∀ s : ℝ, 0 ≤ iteratedDeriv 2 L_full s ∧ (¬Diag M → 0 < iteratedDeriv 2 L_full s)) ∧
    (Diag M → ∀ s : ℝ, L_full s = s * Real.log (P M)) := by
  have hdM : PositiveDiag M := posDef_positiveDiag hM
  have hdMinv : PositiveDiag M⁻¹ := posDef_positiveDiag hM.inv
  have htsM : tStar v (fun _ : I => (1 : ℝ)) = 1 := tStar_eq_one_of_posDef v hv hM
  have htsMinv : tStar w (fun _ : I => (1 : ℝ)) = 1 := tStar_eq_one_of_posDef w hw hM.inv
  have hdet_real : M.det = ((M.det).re : ℂ) := Complex.ext rfl (by simp [(posDef_det_real_pos hM).2])
  -- Agreement with right branch on {re > -1} and left branch on {re < 0}
  have hright (s : ℂ) (hs : -1 < s.re) : entireQ v w M s = rayQC v (fun _ => 1) s := by
    unfold entireQ; simp only [hs, ↓reduceIte]
  have hleft (s : ℂ) (hs : s.re < 0) : entireQ v w M s = (M.det)⁻¹ * rayQC w (fun _ => 1) (-1 - s) := by
    unfold entireQ
    by_cases h1 : -1 < s.re
    · simp only [h1, ↓reduceIte]; exact entireQ_eq_on_strip hM v hv w hw h1 hs
    · simp only [h1, ↓reduceIte]
  -- 1. Entire differentiability
  have hentire : Differentiable ℂ (entireQ v w M) := by
    intro s
    by_cases hs : -1 < s.re
    · have hd1 := rayQC_differentiableOn v hv hdM (α := fun _ => 1) (fun _ => zero_lt_one)
      rw [htsM] at hd1
      have hopen : IsOpen {z : ℂ | -1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hev : entireQ v w M =ᶠ[𝓝 s] rayQC v (fun _ => 1) :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds hs) fun z hz => hright z hz
      exact (hd1.differentiableAt (hopen.mem_nhds hs)).congr_of_eventuallyEq hev
    · have hs0 : s.re < 0 := by linarith
      have hd2 := rayQC_differentiableOn w hw hdMinv (α := fun _ => 1) (fun _ => zero_lt_one)
      rw [htsMinv] at hd2
      have hopen0 : IsOpen {z : ℂ | z.re < 0} := isOpen_lt Complex.continuous_re continuous_const
      have hopen1 : IsOpen {z : ℂ | -1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hev : entireQ v w M =ᶠ[𝓝 s] fun z => (M.det)⁻¹ * rayQC w (fun _ => 1) (-1 - z) :=
        Filter.eventuallyEq_of_mem (hopen0.mem_nhds hs0) fun z hz => hleft z hz
      have hs' : -1 < (-1 - s).re := by simp; linarith
      have hcomp := ((hd2.differentiableAt (hopen1.mem_nhds hs')).comp s
        ((differentiableAt_const (-1 : ℂ)).sub differentiableAt_id)).const_mul (M.det)⁻¹
      exact hcomp.congr_of_eventuallyEq hev
  -- 2. Functional equation for all s ∈ ℂ
  have hdual : ∀ s : ℂ, entireQ v w M s = (M.det)⁻¹ * entireQ w v M⁻¹ (-1 - s) := by
    intro s
    by_cases hs : s.re < 0
    · rw [hleft s hs]
      have hs' : -1 < (-1 - s).re := by simp; linarith
      unfold entireQ; simp only [hs', ↓reduceIte]
    · push Not at hs
      have hs1 : -1 < s.re := by linarith
      have hs' : ¬(-1 < (-1 - s).re) := by simp; linarith
      rw [hright s hs1]
      unfold entireQ
      simp only [hs', ↓reduceIte, show -1 - (-1 - s) = s by ring]
      have hdet_inv : (M⁻¹).det = (M.det)⁻¹ := by
        rw [Matrix.det_nonsing_inv M, Ring.inverse_eq_inv']
      have hdet_ne : M.det ≠ 0 := by
        intro h0; exact (posDef_det_real_pos hM).1.ne' (by simp [h0])
      rw [hdet_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ hdet_ne, one_mul]
  -- 3. Agreement with normalized v s for real s > -1
  have hreal_gt : ∀ s : ℝ, -1 < s → entireQ v w M (s : ℂ) = (normalized v s : ℂ) := by
    intro s hs
    rw [hright (s : ℂ) (by simpa using hs), rayQC_ofReal v hv hdM (fun _ => 1) s, normalized_eq_mixedMass v s]
    simp only [mul_one, Finset.prod_const, Finset.card_univ]
  have hreal_gt_w : ∀ s : ℝ, -1 < s → entireQ w v M⁻¹ (s : ℂ) = (normalized w s : ℂ) := by
    intro s hs
    have hright_w : entireQ w v M⁻¹ (s : ℂ) = rayQC w (fun _ => 1) (s : ℂ) := by
      unfold entireQ; simp only [Complex.ofReal_re, hs, ↓reduceIte]
    rw [hright_w, rayQC_ofReal w hw hdMinv (fun _ => 1) s, normalized_eq_mixedMass w s]
    simp only [mul_one, Finset.prod_const, Finset.card_univ]
  -- 4. Real positivity & zero imaginary part on all of ℝ
  have hnorm_pos_v {t : ℝ} (ht : -1 < t) : 0 < normalized v t := by
    have hm := rayMass_pos_of_gt v hv hdM (α := fun _ => 1) (fun _ => zero_lt_one) (t := t) (by rw [htsM]; exact ht)
    have hg : 0 < Real.Gamma (1 + t) ^ Fintype.card I := pow_pos (Real.Gamma_pos_of_pos (by linarith)) _
    rw [normalized_eq_mixedMass v t]
    exact div_pos (by simpa [mul_one] using hm) hg
  have hnorm_pos_w {t : ℝ} (ht : -1 < t) : 0 < normalized w t := by
    have hm := rayMass_pos_of_gt w hw hdMinv (α := fun _ => 1) (fun _ => zero_lt_one) (t := t) (by rw [htsMinv]; exact ht)
    have hg : 0 < Real.Gamma (1 + t) ^ Fintype.card I := pow_pos (Real.Gamma_pos_of_pos (by linarith)) _
    rw [normalized_eq_mixedMass w t]
    exact div_pos (by simpa [mul_one] using hm) hg
  have hreal_pos : ∀ s : ℝ, 0 < (entireQ v w M (s : ℂ)).re ∧ (entireQ v w M (s : ℂ)).im = 0 := by
    intro s
    by_cases hs : -1 < s
    · rw [hreal_gt s hs, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨hnorm_pos_v hs, rfl⟩
    · have hs' : -1 < -1 - s := by linarith
      rw [hdual (s : ℂ), show -1 - (s : ℂ) = ((-1 - s : ℝ) : ℂ) by push_cast; ring,
        hreal_gt_w (-1 - s) hs', hdet_real, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨mul_pos (inv_pos.mpr (posDef_det_real_pos hM).1) (hnorm_pos_w hs'), rfl⟩
  -- 5. Real functional equation
  have hreal_dual : ∀ s : ℝ, (entireQ v w M (s : ℂ)).re =
      ((M.det).re)⁻¹ * (entireQ w v M⁻¹ ((-1 - s : ℝ) : ℂ)).re := by
    intro s
    have h := hdual (s : ℂ)
    have hre := congrArg Complex.re h
    rw [hdet_real, ← Complex.ofReal_inv,
      show -1 - (s : ℂ) = ((-1 - s : ℝ) : ℂ) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    exact hre
  -- 6. Real analyticity, convexity, strict curvature, and diagonal affinity of L_full
  let L_full : ℝ → ℝ := fun s => Real.log (entireQ v w M (s : ℂ)).re
  have hana_L : AnalyticOnNhd ℝ L_full Set.univ := by
    have hanaC : AnalyticOnNhd ℂ (entireQ v w M) Set.univ :=
      hentire.differentiableOn.analyticOnNhd isOpen_univ
    intro s _
    have hanaR : AnalyticAt ℝ (fun t : ℝ => (entireQ v w M (t : ℂ)).re) s :=
      analyticAt_re_of_holo (hanaC (s : ℂ) (Set.mem_univ _))
    exact AnalyticAt.comp (g := Real.log) (f := fun t : ℝ => (entireQ v w M (t : ℂ)).re)
      (analyticAt_log_pos (hreal_pos s).1) hanaR
  have hL_gt : ∀ s : ℝ, -1 < s → L_full s = rayLog v (fun _ => 1) s := by
    intro s hs
    dsimp [L_full]
    rw [hreal_gt s hs, Complex.ofReal_re, normalized_eq_mixedMass v s]
    unfold rayLog
    rw [ray_weight_eq]
    simp only [mul_one, Finset.prod_const, Finset.card_univ]
    rfl
  have hL_lt : ∀ s : ℝ, s < 0 → L_full s = -Real.log (M.det).re + rayLog w (fun _ => 1) (-1 - s) := by
    intro s hs
    dsimp [L_full]
    have hs' : -1 < -1 - s := by linarith
    rw [hreal_dual s, hreal_gt_w (-1 - s) hs', Complex.ofReal_re]
    have hdet_pos : 0 < (M.det).re := (posDef_det_real_pos hM).1
    have hnorm_pos : 0 < normalized w (-1 - s) := hnorm_pos_w hs'
    rw [Real.log_mul (inv_pos.mpr hdet_pos).ne' hnorm_pos.ne', Real.log_inv]
    congr 1
    rw [normalized_eq_mixedMass w (-1 - s)]
    unfold rayLog
    rw [ray_weight_eq]
    simp only [mul_one, Finset.prod_const, Finset.card_univ]
    rfl
  have hcurv_all : ∀ s : ℝ, 0 ≤ iteratedDeriv 2 L_full s ∧ (¬Diag M → 0 < iteratedDeriv 2 L_full s) := by
    intro s
    by_cases hs : -1 < s
    · have hev : L_full =ᶠ[𝓝 s] rayLog v (fun _ => 1) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun t ht => hL_gt t ht
      rw [Filter.EventuallyEq.iteratedDeriv_eq 2 hev]
      have hth := (ray_negative_theorem v hv hdM (α := fun _ => 1) (fun _ => zero_lt_one)).2.2.2.1 s
        (by rw [htsM]; exact hs)
      exact hth
    · have hs0 : s < 0 := by linarith
      have hs' : -1 < -1 - s := by linarith
      have hev : L_full =ᶠ[𝓝 s] fun t => -Real.log (M.det).re + rayLog w (fun _ => 1) (-1 - t) :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hs0) fun t ht => hL_lt t ht
      have hana_w := (ray_negative_theorem w hw hdMinv (α := fun _ => 1) (fun _ => zero_lt_one)).2.1
      rw [htsMinv] at hana_w
      have hsub_tend : Tendsto (fun t : ℝ => -1 - t) (𝓝 s) (𝓝 (-1 - s)) :=
        tendsto_const_nhds.sub tendsto_id
      have hdiff_w : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ (rayLog w (fun _ => 1)) (-1 - t) :=
        hsub_tend.eventually (Filter.mem_of_superset (Ioi_mem_nhds hs') fun u hu => (hana_w u hu).differentiableAt)
      have hd1_near : deriv (fun t : ℝ => -Real.log (M.det).re + rayLog w (fun _ => 1) (-1 - t)) =ᶠ[𝓝 s]
          fun t => -deriv (rayLog w (fun _ => 1)) (-1 - t) := by
        filter_upwards [hdiff_w] with t ht
        have hsub : HasDerivAt (fun x : ℝ => -1 - x) (-1) t := by
          simpa using (hasDerivAt_const t (-1 : ℝ)).fun_sub (hasDerivAt_id' t)
        have hc := (ht.hasDerivAt.comp t hsub).const_add (-Real.log (M.det).re)
        dsimp only [Function.comp_def] at hc
        simpa using hc.deriv
      have hd2_at : HasDerivAt (fun t : ℝ => -deriv (rayLog w (fun _ => 1)) (-1 - t))
          (iteratedDeriv 2 (rayLog w (fun _ => 1)) (-1 - s)) s := by
        have hsub : HasDerivAt (fun x : ℝ => -1 - x) (-1) s := by
          simpa using (hasDerivAt_const s (-1 : ℝ)).fun_sub (hasDerivAt_id' s)
        have hdiff2 : DifferentiableAt ℝ (deriv (rayLog w (fun _ => 1))) (-1 - s) :=
          (hana_w (-1 - s) hs').deriv.differentiableAt
        have hc := (hdiff2.hasDerivAt.comp s hsub).fun_neg
        dsimp only [Function.comp_def] at hc
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        simpa using hc
      have heq_d2 : iteratedDeriv 2 L_full s = iteratedDeriv 2 (rayLog w (fun _ => 1)) (-1 - s) := by
        rw [Filter.EventuallyEq.iteratedDeriv_eq 2 hev, iteratedDeriv_succ, iteratedDeriv_one]
        exact (hd2_at.congr_of_eventuallyEq hd1_near).deriv
      rw [heq_d2]
      have hth := (ray_negative_theorem w hw hdMinv (α := fun _ => 1) (fun _ => zero_lt_one)).2.2.2.1 (-1 - s)
        (by rw [htsMinv]; exact hs')
      exact ⟨hth.1, fun hnd => hth.2 (fun hdiag_inv => hnd ((posDef_inv_diag_iff hM).mp hdiag_inv))⟩
  have hconv_all : ConvexOn ℝ Set.univ L_full := by
    refine convexOn_of_deriv2_nonneg convex_univ hana_L.continuousOn
      (by rw [interior_univ]; exact hana_L.differentiableOn)
      (by rw [interior_univ]; exact hana_L.deriv.differentiableOn) fun s _ => ?_
    have h := (hcurv_all s).1
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at h
  refine ⟨hentire, hdual, hreal_gt, hreal_pos, hreal_dual, hana_L, hconv_all, hcurv_all, fun hdiag s => ?_⟩
  have haff_ana : AnalyticOnNhd ℝ (fun t : ℝ => t * Real.log (P M)) Set.univ :=
    analyticOnNhd_id.mul analyticOnNhd_const
  have hfreq : ∃ᶠ t in 𝓝[≠] (1 : ℝ), L_full t = (fun t : ℝ => t * Real.log (P M)) t := by
    have h1 : ∀ᶠ t in 𝓝[≠] (1 : ℝ), 0 < t := nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
    refine (h1.mono fun t ht => ?_).frequently
    have hgt : -1 < t := by linarith
    rw [hL_gt t hgt, ray_constant]
    exact (unified_curvature_theorem v hv hdM).2.2.2.1 hdiag t ht.le
  exact hana_L.eqOn_of_preconnected_of_frequently_eq haff_ana isPreconnected_univ (Set.mem_univ 1) hfreq (Set.mem_univ s)

end ReciprocityAndEntireExtension

end PateAllOrders.Fock

end

