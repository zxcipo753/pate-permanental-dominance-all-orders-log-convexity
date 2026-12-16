module

public import PateAllOrders.Moments

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open ProbabilityTheory Real

variable {I E : Type} [Fintype I] [Fintype E]

def law (E : Type) [Fintype E] : Measure (E → ℂ) :=
  volume.withDensity fun z => ENNReal.ofReal (gauss z)

def Y (v : I → E → ℂ) (z : E → ℂ) := log (‖value v z‖^2)

def logMoment (v : I → E → ℂ) (s : ℝ) := log (normalized v s)

def logGamma (s : ℝ) := log (Gamma (1+s))

theorem law_integral (f : (E → ℂ) → ℝ) :
    (∫ z, f z ∂law E) = ∫ z, gauss z * f z := by
  have h : Continuous (gauss (D := E)) := by unfold gauss density; fun_prop
  rw [law,integral_withDensity_eq_integral_toReal_smul h.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gauss_nonneg _), smul_eq_mul]

theorem line_ae (w : E → ℂ) (hw : herm w w ≠ 0) : ∀ᵐ z ∂volume, herm w z ≠ 0 := by
  let L : (E → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := herm w
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun c z => herm_smul_right c w z }
  let K := (LinearMap.ker L).restrictScalars ℝ
  have hk : K ≠ ⊤ := by
    intro hh
    have hw' : w ∈ K := hh.symm ▸ Submodule.mem_top
    exact hw hw'
  rw [ae_iff]
  simp only [ne_eq,not_not]
  exact Measure.addHaar_submodule volume K hk

variable {A : Matrix I I ℂ}

theorem form_ae (v : I → E → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    (hd : PositiveDiag A) : ∀ᵐ z ∂volume, value v z ≠ 0 := by
  have hi (i : I) := line_ae (v i)
    (show herm (v i) (v i) ≠ 0 from fun h => nonzero_diag hd i ((hv i i).trans h))
  filter_upwards [ae_all_iff.mpr hi] with z hz
  exact prod_ne_zero_iff.mpr fun i _ => hz i

theorem mgf_mass (v : I → E → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    (hd : PositiveDiag A) (s : ℝ) : mgf (Y v) (law E) s = mass v 0 s := by
  rw [mgf,law_integral,mass]
  apply integral_congr_ae
  filter_upwards [form_ae v hv hd] with z hz
  rw [Y,radialReal,pow_zero,mul_one,rpow_def_of_pos (by positivity : 0 < ‖value v z‖^2),
    mul_comm s]

-- The scalar log-gamma function is itself a cumulant of the squared complex radius.
def base : Unit → Unit → ℂ := fun _ _ => 1

theorem gamma_model {s : ℝ} (hs : 0 ≤ s) : mgf (Y base) (law Unit) s = Gamma (1+s) := by
  let B : Matrix Unit Unit ℂ := fun _ _ => 1
  have hb (i j) : B i j = ∑ x, star (base i x) * base j x := by simp [B,base]
  have hp : PositiveDiag B := by intro i; simp [B]
  rw [mgf_mass base hb hp,mass_zero_weight]
  let f (z : ℂ) := ‖z‖^(2*s) * density z
  have he : (fun z : Unit → ℂ => gauss z * ‖value base z‖^(2*s)) =
      fun z => ∏ i, f (z i) := by
    funext z
    simp [f,gauss,value,base,mul_comm]
  rw [he,integral_fintype_prod_volume_eq_prod (fun _ : Unit => f),Fintype.prod_unique]
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2*s)
    (by norm_num) (by linarith)
  simp only [Real.rpow_two] at h
  simp only [f,density, ← mul_div_assoc,integral_div,h]
  rw [show (2*s+2)/2 = 1+s by ring]
  field_simp

theorem logGamma_analytic {s : ℝ} (hs : 0 < s) : AnalyticAt ℝ logGamma s := by
  have hm : s ∈ interior (integrableExpSet (Y base) (law Unit)) := by
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (lt_mem_nhds hs) ?_)
    intro t ht
    apply Integrable.of_integral_ne_zero
    change mgf (Y base) (law Unit) t ≠ 0
    rw [gamma_model (le_of_lt ht)]
    exact (Gamma_pos_of_pos (by linarith [show 0 < t from ht])).ne'
  apply (analyticAt_cgf hm).congr
  filter_upwards [lt_mem_nhds hs] with t ht
  rw [cgf, gamma_model (le_of_lt ht), logGamma]

variable [Nonempty E] [DecidableEq I]

theorem interior_Y (v : I → E → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    (hd : PositiveDiag A) {s : ℝ} (hs : 0 < s) :
    s ∈ interior (integrableExpSet (Y v) (law E)) := by
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (lt_mem_nhds hs) ?_)
  intro t ht
  apply Integrable.of_integral_ne_zero
  change mgf (Y v) (law E) t ≠ 0
  rw [mgf_mass v hv hd]
  exact (mass_pos v hv hd 0 (le_of_lt ht)).ne'

theorem logMoment_eq (v : I → E → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    (hd : PositiveDiag A) {s : ℝ} (hs : 0 ≤ s) :
    logMoment v s = cgf (Y v) (law E) s - Fintype.card I * logGamma s := by
  rw [logMoment,normalized_mass,cgf,mgf_mass v hv hd,log_div (mass_pos v hv hd 0 hs).ne'
    (pow_ne_zero _ (Gamma_pos_of_pos (by positivity)).ne'),log_pow,logGamma]

theorem smooth_log (v : I → E → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    (hd : PositiveDiag A) {s : ℝ} (hs : 0 < s) : AnalyticAt ℝ (logMoment v) s := by
  have ha := analyticAt_cgf (interior_Y v hv hd hs)
  apply (ha.sub ((analyticAt_const (v := (Fintype.card I : ℝ))).mul
    (logGamma_analytic hs))).congr
  filter_upwards [lt_mem_nhds hs] with t ht
  exact (logMoment_eq v hv hd (le_of_lt ht)).symm

theorem curvature_identity (v : I → E → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    (hd : PositiveDiag A) {s : ℝ} (hs : 0 < s) :
    let mean := (∫ z, gauss z * (Y v z * exp (s * Y v z))) / mass v 0 s
    iteratedDeriv 2 (logMoment v) s =
      (∫ z, gauss z * ((Y v z - mean)^2 * exp (s * Y v z))) / mass v 0 s -
       Fintype.card I * iteratedDeriv 2 logGamma s := by
  dsimp only
  have hi := interior_Y v hv hd hs
  have he : logMoment v =ᶠ[𝓝 s] (fun t => cgf (Y v) (law E) t -
      (Fintype.card I:ℝ) * logGamma t) := by
    filter_upwards [lt_mem_nhds hs] with t ht
    exact logMoment_eq v hv hd (le_of_lt ht)
  rw [he.iteratedDeriv_eq 2,iteratedDeriv_fun_sub (analyticAt_cgf hi).contDiffAt
    (contDiffAt_const.mul (logGamma_analytic hs).contDiffAt),
    iteratedDeriv_const_mul_field,iteratedDeriv_two_cgf_eq_integral hi,
    deriv_cgf hi,law_integral,law_integral,mgf_mass v hv hd]

theorem continuous_log (v : I → E → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    (hd : PositiveDiag A) : ContinuousOn (logMoment v) (Set.Ici 0) := by
  intro s hs
  rcases (show 0 ≤ s from hs).eq_or_lt with h | h
  · subst s
    have hi := (radial_integrable v hv hd 0 (le_refl (0:ℝ))).add
      (radial_integrable v hv hd 0 (show (0:ℝ) ≤ 1 by norm_num))
    have hc : ContinuousWithinAt (mass v 0) (Set.Ici 0) 0 := by
      refine continuousWithinAt_of_dominated (F := radialReal v 0) ?_ ?_ hi ?_
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact (radial_continuous v 0 hx).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
          (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx hx'
        refine Eventually.of_forall fun z => ?_
        rw [Real.norm_of_nonneg (radial_nonneg v 0 x z),Pi.add_apply]
        simp only [radialReal,pow_zero,mul_one,Real.rpow_zero,Real.rpow_one]
        conv_rhs => lhs; rw [← mul_one (gauss z)]
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (gauss_nonneg _)
        rcases le_total (‖value v z‖^2) 1 with he | he
        · exact (Real.rpow_le_one (sq_nonneg _) he hx).trans
            (le_add_of_nonneg_right (sq_nonneg _))
        · have hle := Real.rpow_le_rpow_of_exponent_le he (show x ≤ 1 from le_of_lt hx')
          rw [Real.rpow_one] at hle
          exact hle.trans (le_add_of_nonneg_left zero_le_one)
      · filter_upwards [form_ae v hv hd] with z hz
        simp only [radialReal,pow_zero,mul_one]
        exact (continuousAt_const.mul ((Real.continuous_const_rpow
          (by positivity : ‖value v z‖^2 ≠ 0)).continuousAt)).continuousWithinAt
    have hg : ContinuousAt (fun t : ℝ => Gamma (1+t)) 0 :=
      (Real.differentiableAt_Gamma (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n])).continuousAt.comp
        (continuousAt_const.add continuousAt_id)
    unfold logMoment
    rw [show normalized v = fun t => mass v 0 t / Gamma (1+t)^Fintype.card I from
      funext (normalized_mass v)]
    exact (hc.div (hg.pow _).continuousWithinAt (by simp)).log
      (by simpa only [Pi.div_apply,Pi.pow_apply,normalized_mass] using (normalized_pos v hv hd (le_refl (0:ℝ))).ne')
  · exact (smooth_log v hv hd h).continuousAt.continuousWithinAt

end PateAllOrders.Fock

end
