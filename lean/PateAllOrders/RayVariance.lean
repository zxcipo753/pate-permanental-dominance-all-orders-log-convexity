module

public import PateAllOrders.MixedDeficits

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open Real ProbabilityTheory

variable {I E : Type} [Fintype E] [Fintype I] {M : Matrix I I ℂ}

def rayWeight (v : I → E → ℂ) (α : I → ℝ) (t : ℝ) (z : E → ℂ) :=
  gauss z * ∏ i, ‖herm (v i) z‖^(2*(t*α i))

def rayLog (v : I → E → ℂ) (α : I → ℝ) (t : ℝ) :=
  log ((∫ z, rayWeight v α t z) / ∏ i, Gamma (1+t*α i))

def rayY (v : I → E → ℂ) (α : I → ℝ) (z : E → ℂ) :=
  ∑ i, α i * log (‖herm (v i) z‖^2)

theorem ray_weight_eq (v : I → E → ℂ) (α : I → ℝ) (t : ℝ) :
    rayWeight v α t = productWeight v (fun i => t*α i) := by
  funext z
  simp only [rayWeight,productWeight,Real.rpow_mul (norm_nonneg _),Real.rpow_two]

theorem gamma_scale {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    iteratedDeriv 2 (fun x => logGamma (x*a)) t = a^2*iteratedDeriv 2 logGamma (t*a) := by
  have he : deriv (fun x => logGamma (x*a)) =ᶠ[𝓝 t] fun x => deriv logGamma (x*a)*a := by
    filter_upwards [lt_mem_nhds ht] with x hx
    have h := (logGamma_analytic (mul_pos (show 0 < x from hx) ha)).differentiableAt.hasDerivAt
    simpa only [mul_one,one_mul,Function.comp_def] using!
      (h.comp x ((hasDerivAt_id' x).mul_const a)).deriv
  have h := (logGamma_analytic (mul_pos ht ha)).deriv.differentiableAt.hasDerivAt
  have h' := ((h.comp t ((hasDerivAt_id' t).mul_const a)).mul_const a).deriv
  rw [iteratedDeriv_eq_iterate,iteratedDeriv_eq_iterate,Function.iterate_succ_apply,
    Function.iterate_one,he.deriv_eq]
  simp only [Function.iterate_succ_apply,Function.iterate_zero,Function.id_def]
  simp only [Function.comp_def,one_mul] at h'
  rw [h']
  ring

theorem convex_by_second {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Ici 0))
    (ha : AnalyticOnNhd ℝ f (Set.Ioi 0)) (hd : ∀ x, 0 < x → 0 ≤ iteratedDeriv 2 f x) :
    ConvexOn ℝ (Set.Ici 0) f := by
  apply convexOn_of_deriv2_nonneg (convex_Ici _) hc
  · rw [interior_Ici]
    exact fun _ hx => (ha _ hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    exact fun _ hx => (ha _ hx).deriv.differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    exact fun x hx => by rw [← iteratedDeriv_eq_iterate]; exact hd x hx

variable (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (hd : PositiveDiag M) (α : I → ℝ) (ha : ∀ i, 0 < α i)

include hv hd

theorem mgf_ray (t : ℝ) : mgf (rayY v α) (law E) t = mixedMass v (fun i => t*α i) := by
  rw [mgf,law_integral,mixedMass]
  apply integral_congr_ae
  filter_upwards [all_nonzero v hv hd] with z hz
  rw [rayY,mul_sum,exp_sum,productWeight]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [rpow_def_of_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hz i)))]
  congr 1
  ring

variable [Nonempty I]
include ha

theorem ray_pos {t : ℝ} (ht : 0 ≤ t) : 0 < mgf (rayY v α) (law E) t := by
  rw [mgf_ray v hv hd]
  exact mixed_pos v hv hd _ fun i => mul_nonneg ht (ha i).le

theorem ray_interior {t : ℝ} (ht : 0 < t) :
    t ∈ interior (integrableExpSet (rayY v α) (law E)) := by
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (lt_mem_nhds ht) ?_)
  exact fun x hx => Integrable.of_integral_ne_zero (ray_pos v hv hd α ha
    (show 0 ≤ x from le_of_lt hx)).ne'

theorem ray_cgf {t : ℝ} (ht : 0 ≤ t) :
    rayLog v α t = cgf (rayY v α) (law E) t - ∑ i, logGamma (t*α i) := by
  have h (i : I) (_ : i ∈ univ) : Gamma (1+t*α i) ≠ 0 :=
    (Gamma_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg ht (ha i).le))).ne'
  rw [rayLog,ray_weight_eq,← mixedMass,← mgf_ray v hv hd α,log_div
    (ray_pos v hv hd α ha ht).ne' (prod_ne_zero_iff.mpr h),Real.log_prod h]
  rfl

theorem ray_smooth {t : ℝ} (ht : 0 < t) : AnalyticAt ℝ (rayLog v α) t := by
  have hi := analyticAt_cgf (ray_interior v hv hd α ha ht)
  have hg (i : I) (_ : i ∈ univ) : AnalyticAt ℝ (fun x => logGamma (x*α i)) t :=
    (logGamma_analytic (mul_pos ht (ha i))).comp (f := fun x => x*α i) (x := t)
      (analyticAt_id.mul analyticAt_const)
  apply (hi.sub (univ.analyticAt_fun_sum hg)).congr
  filter_upwards [lt_mem_nhds ht] with x hx
  exact (ray_cgf v hv hd α ha (le_of_lt hx)).symm

theorem ray_variance {t : ℝ} (ht : 0 < t) :
    let Z := ∫ z, rayWeight v α t z
    let a := (∫ z, gauss z * (rayY v α z * exp (t*rayY v α z))) / Z
    iteratedDeriv 2 (rayLog v α) t =
      (∫ z, gauss z * ((rayY v α z-a)^2 * exp (t*rayY v α z))) / Z -
      ∑ i, (α i)^2 * iteratedDeriv 2 logGamma (t*α i) := by
  dsimp only
  have hi := ray_interior v hv hd α ha ht
  have hh : rayLog v α =ᶠ[𝓝 t] (fun x => cgf (rayY v α) (law E) x -
      ∑ i, logGamma (x*α i)) := by
    filter_upwards [lt_mem_nhds ht] with x hx
    exact ray_cgf v hv hd α ha (le_of_lt hx)
  have hg (i : I) (_ : i ∈ univ) : AnalyticAt ℝ (fun x => logGamma (x*α i)) t :=
    (logGamma_analytic (mul_pos ht (ha i))).comp (f := fun x => x*α i) (x := t) (analyticAt_id.mul analyticAt_const)
  rw [hh.iteratedDeriv_eq 2,iteratedDeriv_fun_sub (analyticAt_cgf hi).contDiffAt
    (univ.analyticAt_fun_sum hg).contDiffAt,iteratedDeriv_fun_sum (fun i hi => (hg i hi).contDiffAt),
    iteratedDeriv_two_cgf_eq_integral hi,deriv_cgf hi,law_integral,law_integral,
    mgf_ray v hv hd,ray_weight_eq,← mixedMass]
  simp only [fun i => gamma_scale (ha i) ht]


theorem ray_continuous : ContinuousOn (rayLog v α) (Set.Ici 0) := by
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with h | h
  · subst t
    let Y := rayY v α
    let e (x : ℝ) (z : E → ℂ) := exp (x * Y z)
    have hi (x : ℝ) (hx : 0 ≤ x) : Integrable (e x) (law E) :=
      Integrable.of_integral_ne_zero (ray_pos v hv hd α ha hx).ne'
    have hm : ContinuousWithinAt (mgf Y (law E)) (Set.Ici 0) 0 := by
      refine continuousWithinAt_of_dominated (F := e) ?_ ?_
        ((hi 0 le_rfl).add (hi 1 zero_le_one)) ?_
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hi x hx).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
          (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx hx'
        refine Eventually.of_forall fun z => ?_
        change ‖exp (x * Y z)‖ ≤ exp (0 * Y z) + exp (1 * Y z)
        rw [Real.norm_of_nonneg (exp_pos _).le]
        rcases le_total 0 (Y z) with hy | hy
        · exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_of_lt hx') hy)).trans
            (le_add_of_nonneg_left (exp_pos _).le)
        · exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_right hx hy)).trans
            (le_add_of_nonneg_right (exp_pos _).le)
      · exact Eventually.of_forall fun z => (show Continuous (fun x => e x z) by
          unfold e; fun_prop).continuousWithinAt
    have hg : ContinuousAt (fun t => ∑ i, logGamma (t*α i)) 0 := by
      unfold ContinuousAt
      apply tendsto_finsetSum
      intro i _
      have hγ : ContinuousAt Gamma (1+0*α i) :=
        (Real.differentiableAt_Gamma (by intro n; simp; linarith [Nat.cast_nonneg (α := ℝ) n])).continuousAt
      have he : ContinuousAt (fun t : ℝ => Gamma (1+t*α i)) 0 :=
        hγ.comp (f := fun t => 1+t*α i) (x := 0) (by fun_prop)
      exact (he.log (by simp)).tendsto
    have hc : ContinuousWithinAt (fun x => cgf Y (law E) x - ∑ i, logGamma (x*α i))
        (Set.Ici 0) 0 :=
      (hm.log (ray_pos v hv hd α ha le_rfl).ne').sub hg.continuousWithinAt
    exact hc.congr (fun x hx => ray_cgf v hv hd α ha hx) (ray_cgf v hv hd α ha le_rfl)
  · exact (ray_smooth v hv hd α ha h).continuousAt.continuousWithinAt

omit ha [Nonempty I] in
theorem ray_diagonal [DecidableEq I] (he : Diag M) (ha' : ∀ i, 0 < α i)
    {t : ℝ} (ht : 0 ≤ t) :
    rayLog v α t = t * (∑ i, α i * log (M i i).re) := by
  have hp (i : I) : 0 ≤ t*α i := mul_nonneg ht (ha' i).le
  have hg : ∏ i, Gamma (1+t*α i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    (Gamma_pos_of_pos (by linarith [hp i])).ne'
  rw [rayLog,ray_weight_eq,← mixedMass,mixed_diagonal v hv he _ (fun i => by linarith [hp i]),
    prod_mul_distrib,mul_div_cancel_right₀ _ hg,Real.log_prod (fun i _ =>
      (rpow_pos_of_pos (hd i) _).ne'),mul_sum]
  exact sum_congr rfl fun i _ => by rw [Real.log_rpow (hd i),mul_assoc]

end PateAllOrders.Fock

end
