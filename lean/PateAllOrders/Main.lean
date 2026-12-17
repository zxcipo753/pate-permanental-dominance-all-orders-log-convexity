module

public import PateAllOrders.Reduction
public import PateAllOrders.CurvatureTheorems
public import PateAllOrders.ResolventGrowth
public import PateAllOrders.RadialIBP
public import PateAllOrders.Multiplier
public import PateAllOrders.Deficit
public import PateAllOrders.IntegratedBounds
public import PateAllOrders.RadialDerivative
public import PateAllOrders.Curvature
public import PateAllOrders.Resolvent
public import PateAllOrders.VarianceTest
public import PateAllOrders.Diagonal
public import PateAllOrders.StrictRatios
public import PateAllOrders.UnifiedCurvature
public import PateAllOrders.ResolventTriangle
public import PateAllOrders.WeightedSphere
public import PateAllOrders.MomentRepresentations

@[expose] public section

noncomputable section

namespace PateAllOrders

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

theorem monomial_pairing : SpecGate.monomial_pairing := by
  intro d a b
  have h := Fock.kernel_integral a b
  simp_rw [Fock.kernel_eval,Fock.gauss,Complex.ofReal_prod] at h
  exact h

theorem gaussian_matching : SpecGate.gaussian_matching := by
  intro m d hm hd M v hv
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  dsimp only
  refine ⟨?_,?_,fun k => ?_⟩
  · simpa only [Fock.normalized,Fintype.card_fin] using! Fock.normalized_zero v
  · simpa only [Fock.normalized,Fintype.card_fin] using! Fock.normalized_one v hv
  · rw [Fock.kronecker_copies]
    refine ⟨Fock.matching v hv k,?_,permanent_im_eq_zero (copies_psd (of_gram v hv) k)⟩
    simpa only [Fock.normalized,Q,Fintype.card_fin] using! Fock.normalized_nat v hv k

theorem sphere_limit_and_equality : SpecGate.sphere_limit_and_equality := by
  intro m d hm hd M v hv
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  dsimp only
  simpa only [Fintype.card_fin, (show Fock.logMoment v = fun t => Real.log (Fock.normalized v t) from rfl), Fock.normalized, Fock.kronecker_copies, P, Q, F, Diag, PositiveDiag, Fock.R, Fock.U, Fock.values, Fock.radiusSq, Fock.gauss, Fock.density, Fock.value] using!
    And.intro (Fock.sphere_radius v hv) (And.intro (Fock.sphere_lower v hv)
      (And.intro (Fock.lower_equality v hv) (And.intro (Fock.moment_limit v hv)
        (Fock.sphere_of_power v hv))))

theorem polar_integration : SpecGate.polar_integration := by
  intro m d hm hd M v hv
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  dsimp only
  refine ⟨fun k => ?_,Fock.angular_limit v hv⟩
  rw [Fock.kronecker_copies]
  simpa only [Q,radialFactor,Fintype.card_fin] using! Fock.polar_moment v hv k

theorem first_center : SpecGate.first_center := by
  intro m hm M hM
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  dsimp only
  simpa only [Fintype.card_fin,Fock.kronecker_copies,P,Q,F,Diag] using! first_center_all hM

theorem zero_entry_case : SpecGate.zero_entry_case := by
  intro m d hm hd M v hv
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  dsimp only
  rintro ⟨i,hi⟩
  simpa only [Fintype.card_fin, (show Fock.logMoment v = fun t => Real.log (Fock.normalized v t) from rfl), Fock.normalized, Fock.kronecker_copies, P, Q, F, Diag, PositiveDiag, Fock.R, Fock.U, Fock.values, Fock.radiusSq, Fock.gauss, Fock.density, Fock.value] using!
    Fock.zero_case v hv hi

theorem extreme_grams : SpecGate.extreme_grams := by
  intro m d hm hd M v hv
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  dsimp only
  have ha := of_gram v hv
  refine ⟨fun he => ⟨?_,fun s hs => ?_⟩,fun hr s hs => ?_⟩
  · simpa only [Fock.R,Fintype.card_fin] using! Fock.sphere_of_eq_powers v hv
      (fun k _ => diagonal_copies ha he k)
  · simpa only [Fock.normalized,Fintype.card_fin] using! Fock.orthogonal_moment v hv he hs
  · simpa only [Fock.normalized,Fintype.card_fin] using! Fock.rank_one_moment v hv hr hs

theorem log_variance : SpecGate.log_variance := by
  intro m d hm hd M v hv
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  intro hp
  dsimp only
  refine ⟨?_,fun s hs => ?_,fun s hs => ⟨?_,?_⟩⟩
  · simpa only [(show Fock.logMoment v = fun t => Real.log (Fock.normalized v t) from rfl),Fock.normalized,Fintype.card_fin] using! Fock.continuous_log v hv hp
  · simpa only [(show Fock.logMoment v = fun t => Real.log (Fock.normalized v t) from rfl),Fock.normalized,Fintype.card_fin] using! Fock.smooth_log v hv hp hs
  · simpa only [Fock.mass_zero_weight] using! Fock.mass_pos v hv hp 0 hs.le
  · simpa only [Fock.mass_zero_weight,(show Fock.logMoment v = fun t => Real.log (Fock.normalized v t) from rfl),Fock.normalized,Fintype.card_fin,Fock.Y,
      Fock.gauss,Fock.density,Fock.value,Fock.logGamma] using! Fock.curvature_identity v hv hp hs

theorem unconditional_power_ranges : SpecGate.unconditional_power_ranges := by
  intro m d hm hd M v hv
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  dsimp only
  simpa only [Fintype.card_fin, (show Fock.logMoment v = fun t => Real.log (Fock.normalized v t) from rfl), Fock.normalized, Fock.kronecker_copies, P, Q, F, Diag, PositiveDiag, Fock.R, Fock.U, Fock.values, Fock.radiusSq, Fock.gauss, Fock.density, Fock.value] using!
    Fock.small_rank_or_diagonal v hv (of_gram v hv)

theorem small_rank_convexity : SpecGate.small_rank_convexity := by
  intro m d hm hd M v hv
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  intro hp
  dsimp only
  intro hr
  have h := Fock.continuous_rank (of_gram v hv) v hv hp (by rwa [Fintype.card_fin])
  have hc : ConvexOn ℝ (Set.Ici 0) (Fock.logMoment v) := h
  simpa only [Fintype.card_fin, (show Fock.logMoment v = fun t => Real.log (Fock.normalized v t) from rfl), Fock.normalized, Fock.kronecker_copies, P, Q, F, Diag, PositiveDiag, Fock.R, Fock.U, Fock.values, Fock.radiusSq, Fock.gauss, Fock.density, Fock.value] using!
    And.intro hc (Fock.strict_log v hv hp hc)

theorem low_rank_midpoints : SpecGate.low_rank_midpoints := by
  intro m hm M hM hp
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  dsimp only
  intro hr
  have h := sharp_lc hM hp (by rwa [Fintype.card_fin])
  simpa only [Fintype.card_fin,Fock.kronecker_copies,P,Q,F,Diag] using! And.intro h (log_convex_consequences hM hp h).1

theorem growth_from_convexity : SpecGate.growth_from_convexity := by
  intro m d hm hd M v hv
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  intro hp
  dsimp only
  intro h
  have hc : ConvexOn ℝ (Set.Ici 0) (Fock.logMoment v) := by
    simpa only [(show Fock.logMoment v = fun t => Real.log (Fock.normalized v t) from rfl),Fock.normalized,Fintype.card_fin,Fock.gauss,Fock.density,Fock.value]
      using! h
  simpa only [Fintype.card_fin, (show Fock.logMoment v = fun t => Real.log (Fock.normalized v t) from rfl), Fock.normalized, Fock.kronecker_copies, P, Q, F, Diag, PositiveDiag, Fock.R, Fock.U, Fock.values, Fock.radiusSq, Fock.gauss, Fock.density, Fock.value] using!
    And.intro (fun x y hx hy => Fock.real_super v hv hp hc (x := x) (y := y) hx hy)
      (And.intro (fun s hs => Fock.unit_step v hv hp hc (s := s) hs)
      (And.intro (fun t ht => Fock.real_power v hv hp hc (t := t) ht)
      (And.intro (fun s hs => Fock.ratio_growth v hv hp hc (s := s) hs)
      (And.intro (fun x y hx hy => Fock.upper_growth v hv hp hc (x := x) (y := y) hx hy)
      (And.intro (fun s hs => Fock.slope_bound v hv hp hc (s := s) hs)
        (Fock.strong_sphere v hv hp hc))))))

theorem curvature_coefficient : SpecGate.curvature_coefficient := by
  exact ⟨Radial.coeff_limit,fun _ hs =>
    ⟨fun ht => ⟨Radial.delta_pos hs.le ht,Radial.coeff_pos hs ht⟩,Radial.kappa_pos hs⟩⟩

theorem scalar_margin : SpecGate.scalar_margin := by
  exact fun _ _ _ _ hs hu => Radial.strict_margin hs hu

theorem multiplier_cost : SpecGate.multiplier_cost := by
  intro s u a b c hs hu
  dsimp only
  intro ha hd hb hba hbc hc
  refine ⟨?_,Radial.pointwise_cost hs hu ha hd hb hba hbc hc⟩
  split
  · exact Radial.loss_bound hs hu ha hd (by assumption : a < 1/2).le hbc hc
  · norm_num

theorem inverse_integer : SpecGate.inverse_integer := by
  intro m d hm hd M v hv
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  intro hp
  dsimp only
  intro k hk i
  exact Bargmann.deficit_integer v hv hp i k hk

theorem gamma_kernel : SpecGate.gamma_kernel := by
  exact fun _ h => ⟨Radial.kernel_integrable h,Radial.kernel_deriv h,Radial.H_deriv h,
    Radial.H_integral h,Radial.H_above h,Radial.H_below h,Radial.H_minorant h,Radial.derivative_bounds h⟩

theorem radial_bounds : SpecGate.radial_bounds := by
  unfold SpecGate.radial_bounds
  dsimp only
  intro s u hs hu
  obtain ⟨ha,hb,_,ha'⟩ := Radial.abc_pos hs hu
  have hd := Radial.aval_deriv hs hu
  refine ⟨hd,?_,Radial.cval_eq hs hu,ha,ha',hb,Radial.bval_tangent hs hu,
    Radial.aval_threshold hs hu,Radial.bval_sq hs hu,Radial.cval_lower hs hu,
    Radial.cval_upper hs hu⟩
  change Radial.bval s u = -u*deriv (Radial.aval s) u
  rw [hd.deriv]
  field_simp

theorem integrated_margin : SpecGate.integrated_margin := by
  unfold SpecGate.integrated_margin
  dsimp only
  intro s u hs hu
  obtain ⟨ha,hb,_,ha'⟩ := Radial.abc_pos hs hu
  have ht := Radial.bval_tangent hs hu
  have hc := Radial.cval_lower hs hu
  rw [Radial.cval_eq hs hu] at hc
  have hba := ht.trans_lt (mul_lt_of_lt_one_right ha
    (sub_lt_self 1 (div_pos ha (Radial.rho_pos hs))))
  exact ⟨Radial.pointwise_cost hs hu ha ha'.le hb.le ht (Radial.bval_sq hs hu)
    (Radial.cval_upper hs hu),
    Radial.strict_margin hs hu ha ha' hb hba (Radial.aval_threshold hs hu) hc⟩

theorem inverse_real_exponents : SpecGate.inverse_real_exponents := by
  intro m d hm hd M v hv
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  intro hp
  dsimp only
  intro s hs i
  refine ⟨Fock.inverse_real v hv hp i hs,?_⟩
  have he : Fock.deficit M v (fun _ => s) i =
      1-s*((∫ z, Fock.gauss z * ‖Fock.value v z‖^(2*s) /
        (‖Fock.herm (v i) z‖^2/(M i i).re)) / (∫ z, Fock.gauss z * ‖Fock.value v z‖^(2*s))) := by
    simp only [Fock.deficit,Fock.inverseDensity,Fock.mixedMass,Fock.mixed_const]
  refine ⟨fun h => he.symm.trans (Fock.deficit_diagonal v hv hp _ (fun _ => hs) h i),
    fun hr => he.symm.trans ?_⟩
  rw [Fock.deficit_rank_one v hv hp _ (fun _ => hs) hr i,Finset.sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem ray_deficits : SpecGate.ray_deficits := by
  intro m d hm hd M v hv
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  intro hp α ha
  dsimp only
  refine ⟨fun h _ ht => Fock.ray_diagonal v hv hp α h ha ht,fun t ht => ?_⟩
  let p (i : Fin m) := t*α i
  have ht' (i) : 0 < p i := mul_pos ht (ha i)
  have he : Fock.rayWeight v α t = Fock.productWeight v p := Fock.ray_weight_eq v α t
  change Integrable (Fock.rayWeight v α t) ∧ 0 < (∫ z, Fock.rayWeight v α t z) ∧
    ∀ i, Integrable (fun z => Fock.rayWeight v α t z /
      (‖Fock.herm (v i) z‖^2/(M i i).re)) ∧
      let D := 1-p i*((∫ z, Fock.rayWeight v α t z / (‖Fock.herm (v i) z‖^2/(M i i).re)) /
        (∫ z, Fock.rayWeight v α t z))
      (Diag M → D = 0) ∧ (M.rank = 1 → D = 1-α i/(∑ j, α j))
  rw [he]
  refine ⟨Fock.product_integrable v hv hp _ (fun i => (ht' i).le),
    Fock.mixed_pos v hv hp _ (fun i => (ht' i).le),fun i =>
    ⟨(Fock.inverse_identity v hv hp p ht' i).1,fun h =>
      Fock.deficit_diagonal v hv hp p ht' h i,fun hr => ?_⟩⟩
  refine (Fock.deficit_rank_one v hv hp p ht' hr i).trans ?_
  unfold p
  rw [← Finset.mul_sum,mul_div_mul_left _ _ ht.ne']

theorem ray_variance_identity : SpecGate.ray_variance_identity := by
  intro m d hm hd M v hv
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  intro hp α ha
  exact ⟨Fock.ray_continuous v hv hp α ha,fun _ h => Fock.ray_smooth v hv hp α ha h,
    fun _ h => Fock.ray_variance v hv hp α ha h⟩

theorem resolvent_integration : SpecGate.resolvent_integration := by
  intro s m B g r hs hb hd hg hr hc
  exact ⟨fun _ ha => ⟨(Resolvent.integrated_equation hs hb hd hg hr ha).2,
    (Resolvent.green_bound hs hb hd hg hr hc ha).2⟩,
    Resolvent.slope_factor hs hb hd hg hr hc⟩

theorem hilbert_variance_test : SpecGate.hilbert_variance_test := by
  intro V E G X I J _ _ _ _ _ _ _ _ _ _ j f Y W T D
  exact Forms.variance_test j f Y W T D

theorem variance_criterion : SpecGate.variance_criterion := by
  intro m d hm hd M v hv
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  intro hp
  dsimp only
  refine ⟨?_,fun h s hs => ?_,fun h => ?_⟩
  · have hh := Fock.log_smooth_all v hv hp
    unfold Fock.logMoment Fock.normalized at hh
    rw [Fintype.card_fin] at hh
    exact hh
  · have hh := Fock.log_affine v hv hp h hs
    unfold Fock.logMoment Fock.normalized at hh
    rw [Fintype.card_fin] at hh
    exact hh
  · have hh := Fock.variance_convex v hv hp (fun s hs => by
      rw [Fintype.card_fin,Fock.tiltedVariance,Fock.mass_zero_weight]
      exact h s hs)
    unfold Fock.logMoment Fock.normalized at hh
    rw [Fintype.card_fin] at hh
    exact hh

theorem isolated_factor : SpecGate.isolated_factor := by
  intro m d hm hd M v hv
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  intro hp
  dsimp only
  intro p h i hi
  exact ⟨fun φ => Fock.gamma_factor v hv hp p hi φ (h i),Fock.deficit_isolated v hv hp p hi h,
    Fock.isolated_resolvent v hv hp p hi h⟩

theorem successive_ratios : SpecGate.successive_ratios := by
  intro m d hm hd M v hv
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  intro hp
  dsimp only
  intro hr j
  simpa only [Fock.kronecker_copies,Fintype.card_fin,Q,F,Fock.R] using!
    all_ratio_bounds v hv hp (by rwa [Fintype.card_fin]) j

theorem diagonal_limits : SpecGate.diagonal_limits := by
  intro m d hm hd M v hv
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  intro hp
  dsimp only
  intro h
  refine ⟨?_,fun s hs b => ?_,fun α ha => Fock.diagonal_ray v hv hp h α ha⟩
  · have he := Fock.diagonal_slope v hv hp h
    unfold Fock.logMoment Fock.normalized Fock.R at he
    rw [Fintype.card_fin] at he
    exact he
  · simpa only [Fintype.card_fin] using! Fock.diagonal_resolvent v hv hp h hs b

theorem convex_from_ray (h : SpecGate.fixed_positive_rays) : SpecGate.real_log_convexity := by
  intro m d hm hd M v hv hp
  have hx : ConvexOn ℝ (Set.Ici 0) (Fock.rayLog v (fun _ => 1)) :=
    (h m d hm hd M v hv hp (fun _ => 1) (fun _ => zero_lt_one)).1
  rw [Fock.ray_constant] at hx
  unfold Fock.logMoment Fock.normalized at hx
  rw [Fintype.card_fin] at hx
  exact hx

theorem real_from_log (h : SpecGate.real_log_convexity) : SpecGate.real_comparisons := by
  intro m d hm hd M v hv hp
  exact growth_from_convexity m d hm hd M v hv hp (h m d hm hd M v hv hp)

theorem comparison_reduction (h : SpecGate.quantitative_curvature) :
    SpecGate.pate_all_orders ∧ SpecGate.yuan_parrilo ∧ SpecGate.real_comparisons :=
  let hc := convex_from_curvature h
  ⟨pate_from_log hc,sphere_from_log hc,real_from_log hc⟩

theorem fixed_positive_rays : SpecGate.fixed_positive_rays := by
  intro m d hm hd M v hv hp α ha
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  exact ⟨Fock.convex_ray v hv hp α ha,fun _ ht => Fock.ray_conclusion v hv hp α ha ht⟩

theorem quantitative_curvature : SpecGate.quantitative_curvature := by
  intro m d hm hd M v hv hp
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have h := Fock.curvature_theorem v hv hp
  have he (s : ℝ) : Fock.productWeight v (fun _ => s) =
      fun z => Fock.gauss z * ‖Fock.value v z‖^(2*s) := funext (Fock.mixed_const v s)
  unfold Fock.logMoment Fock.normalized Fock.deficit Fock.inverseDensity Fock.mixedMass at h
  simp only [he,Fintype.card_fin] at h
  exact h

theorem real_log_convexity : SpecGate.real_log_convexity :=
  convex_from_curvature quantitative_curvature

theorem pate_all_orders : SpecGate.pate_all_orders :=
  pate_from_log real_log_convexity

theorem yuan_parrilo : SpecGate.yuan_parrilo :=
  sphere_from_log real_log_convexity

theorem real_comparisons : SpecGate.real_comparisons :=
  real_from_log real_log_convexity

theorem resolvent_slope : SpecGate.resolvent_slope := by
  intro m d hm hd M v hv hp
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  dsimp only
  constructor
  · intro s hs
    have ht := Fock.resolved v hv hp hs
    unfold Fock.logMoment Fock.normalized Fock.R at ht
    rw [Fintype.card_fin] at ht
    exact ht
  intro a b ha hb
  have ht := Fock.resolved_growth v hv hp ha hb
  unfold Fock.normalized Fock.R at ht
  rw [Fintype.card_fin] at ht
  exact ht

theorem unified_curvature : SpecGate.unified_curvature := by
  intro m d hm hd M v hv hp
  let mi : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h := Fock.unified_curvature_theorem v hv hp
  have he (s : ℝ) : Fock.productWeight v (fun _ => s) =
      fun z => Fock.gauss z * ‖Fock.value v z‖^(2*s) := funext (Fock.mixed_const v s)
  unfold Fock.logMoment Fock.normalized Fock.deficit Fock.inverseDensity Fock.mixedMass
    Radial.kappaUnif Radial.highCoeff at h
  simp only [he, Fintype.card_fin] at h
  exact h

theorem unified_fixed_positive_rays : SpecGate.unified_fixed_positive_rays := by
  intro m d hm hd M v hv hp α ha
  let mi : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h := Fock.unified_ray_theorem v hv hp α ha
  have hray : Fock.rayLog v α = fun t =>
      Real.log ((∫ z, Fock.gauss z * ∏ i, (‖Fock.herm (v i) z‖^2)^(t * α i)) /
        ∏ i, Real.Gamma (1 + t * α i)) := by
    funext t; unfold Fock.rayLog; rw [Fock.ray_weight_eq]; rfl
  rw [hray] at h
  unfold Fock.deficit Fock.inverseDensity Fock.mixedMass Fock.productWeight Radial.kappaUnif at h
  exact h

theorem resolvent_slope_triangle : SpecGate.resolvent_slope_triangle := by
  intro m d hm hd M v hv hp
  let mi : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  dsimp only
  constructor
  · intro s hs
    have ht := Fock.resolved_triangle v hv hp hs
    unfold Fock.logMoment Fock.normalized Fock.R at ht
    rw [Fintype.card_fin] at ht
    exact ht
  intro a b ha hb
  have ht := Fock.resolved_growth v hv hp ha hb
  unfold Fock.normalized Fock.R at ht
  rw [Fintype.card_fin] at ht
  exact ht

theorem weighted_sphere : SpecGate.weighted_sphere := by
  intro m d hm hd M v hv hp α ha
  let mi : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h := Fock.weighted_sphere_corollary v hv hp α ha
  unfold Fock.weightedSphereSet Fock.R_ray Fock.U_ray Fock.rayValues Fock.rayProd
    Fock.Q_ray Fock.mixedMass Fock.productWeight Fock.radiusSq at h
  exact h

theorem conditional_centering : SpecGate.conditional_centering := by
  intro m d hm hd M v hv hp
  let mi : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  dsimp only
  refine ⟨fun p hp_pos => ⟨fun hint => ?_, fun hdom => (Fock.mellin_determinant_eq v hv hp hdom).1⟩,
    fun p hdom => ⟨(Fock.mellin_determinant_eq v hv hp hdom).2, fun h hh =>
      Fock.conditional_centering v hv hp hdom hh⟩⟩
  by_contra hnot
  exact Fock.not_integrable_of_not_rankDomain v hv hp hp_pos hnot hint

theorem origin_curvature_formula : SpecGate.origin_curvature_formula := by
  intro m d hm hd M v hv hp α ha
  let mi : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h := Fock.origin_curvature v hv hp ha
  have hray : Fock.rayLog v α = fun t =>
      Real.log ((∫ z, Fock.gauss z * ∏ i, (‖Fock.herm (v i) z‖^2)^(t * α i)) /
        ∏ i, Real.Gamma (1 + t * α i)) := by
    funext t; unfold Fock.rayLog; rw [Fock.ray_weight_eq]; rfl
  rw [hray] at h
  exact h

theorem negative_powers_and_inversion : SpecGate.negative_powers_and_inversion := by
  constructor
  · intro m d hm hd M v hv hp α ha
    let mi : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let di : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    dsimp only
    have hneg := Fock.ray_negative_theorem v hv hp ha
    have hray : Fock.rayLog v α = fun t =>
        Real.log ((∫ z, Fock.gauss z * ∏ i, (‖Fock.herm (v i) z‖^2)^(t * α i)) /
          ∏ i, Real.Gamma (1 + t * α i)) := by
      funext t; unfold Fock.rayLog; rw [Fock.ray_weight_eq]; rfl
    have hwt (t : ℝ) : Fock.rayWeight v α t = fun z => Fock.gauss z * ∏ i, (‖Fock.herm (v i) z‖^2)^(t * α i) :=
      Fock.ray_weight_eq v α t
    rw [hray] at hneg
    simp_rw [hwt] at hneg
    have hts_pos : 0 < Fock.tStar v α := Fock.tStar_pos v hv hp ha
    have hts_le : ∀ S : Finset (Fin m), S.Nonempty → Fock.tStar v α ≤ (Fock.spanRank v S : ℝ) / ∑ i ∈ S, α i :=
      fun S hS => Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS⟩)
    obtain ⟨S₀, hS₀_mem, hS₀_eq⟩ := Finset.exists_mem_eq_inf'
      Fock.nonempty_powerset_nonempty
      (fun S => (Fock.spanRank v S : ℝ) / ∑ i ∈ S, α i)
    exact ⟨Fock.tStar v α, hts_pos, hts_le,
      ⟨S₀, (Finset.mem_filter.mp hS₀_mem).2, hS₀_eq⟩, hneg⟩
  · intro m d d' hm hd hd' M hM v w hv hw
    let mi : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let di : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let di' : Nonempty (Fin d') := ⟨⟨0, hd'⟩⟩
    dsimp only
    have hent := Fock.entire_reciprocity_theorem hM v hv w hw
    have hdet_pos : 0 < (M.det).re := (Fock.posDef_det_real_pos hM).1
    have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (fun h0 => hdet_pos.ne' (by simp [h0]))
    have hinv_inv : (M⁻¹)⁻¹ = M := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul M hM_unit)
    have hv' : ∀ i j, (M⁻¹)⁻¹ i j = ∑ x, star (v i x) * v j x := by rw [hinv_inv]; exact hv
    have hent_inv := Fock.entire_reciprocity_theorem hM.inv w hw v hv'
    refine ⟨Fock.entireQ v w M, Fock.entireQ w v M⁻¹, hent.1, hent_inv.1, hent.2.1, ?_, ?_,
      hent.2.2.2.1, hent.2.2.2.2.1, hent.2.2.2.2.2⟩
    · intro s hs
      have h1 := hent.2.2.1 s hs
      unfold Fock.normalized at h1; rw [Fintype.card_fin] at h1; exact h1
    · intro s hs
      have h1 := hent_inv.2.2.1 s hs
      unfold Fock.normalized at h1; rw [Fintype.card_fin] at h1; exact h1

theorem reciprocal_representation : SpecGate.reciprocal_representation := by
  constructor
  · intro m d hm hd M v hv
    let mi : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let di : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    dsimp only
    intro ν _ hnn hmom
    have hnorm_v (t : ℝ) : Fock.normalized v t =
        (∫ z, Fock.gauss z * ‖Fock.value v z‖^(2*t)) / Real.Gamma (1+t)^m := by
      unfold Fock.normalized; rw [Fintype.card_fin]
    have hRv : Fock.R v = (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ, (∑ j, ‖z j‖^2) = 1 ∧ ‖Fock.value v z‖^2 = r} := by
      unfold Fock.R; rw [Fintype.card_fin]; rfl
    have hgen := Fock.representing_general_psd v hv hnn
    simp_rw [hnorm_v, hRv] at hgen
    exact hgen hmom
  · intro m d d' hm hd hd' M hM v w hv hw
    let mi : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let di : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let di' : Nonempty (Fin d') := ⟨⟨0, hd'⟩⟩
    dsimp only
    have hrec := Fock.reciprocal_representation_theorem hM v hv w hw
    have hent := Fock.entire_reciprocity_theorem hM v hv w hw
    have hnorm_v (t : ℝ) : Fock.normalized v t =
        (∫ z, Fock.gauss z * ‖Fock.value v z‖^(2*t)) / Real.Gamma (1+t)^m := by
      unfold Fock.normalized; rw [Fintype.card_fin]
    have hnorm_w (t : ℝ) : Fock.normalized w t =
        (∫ z, Fock.gauss z * ‖Fock.value w z‖^(2*t)) / Real.Gamma (1+t)^m := by
      unfold Fock.normalized; rw [Fintype.card_fin]
    have hRv : Fock.R v = (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d → ℂ, (∑ j, ‖z j‖^2) = 1 ∧ ‖Fock.value v z‖^2 = r} := by
      unfold Fock.R; rw [Fintype.card_fin]; rfl
    have hRw : Fock.R w = (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d' → ℂ, (∑ j, ‖z j‖^2) = 1 ∧ ‖Fock.value w z‖^2 = r} := by
      unfold Fock.R; rw [Fintype.card_fin]; rfl
    simp_rw [hnorm_v, hnorm_w, hRv, hRw] at hrec hent
    refine ⟨fun ν _ hnn hmom => ?_, hrec.2⟩
    have h1 := hrec.1 ν hnn hmom
    exact ⟨h1.1, ⟨Fock.entireQ v w M, hent.1, hent.2.2.1, h1.2.1⟩, h1.2.2.1, h1.2.2.2⟩

theorem sphere_maximum_decay : SpecGate.sphere_maximum_decay := by
  constructor
  · intro m d hm hd M v hv hp
    let mi : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let di : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    dsimp only
    have hdec := Fock.sphere_maximum_decay_theorem v hv hp
    dsimp only at hdec
    unfold Fock.logMoment Fock.normalized Fock.R at hdec
    rw [Fintype.card_fin] at hdec
    exact hdec
  · intro m d d' hm hd hd' M hM v w hv hw
    dsimp only
    intro hnd ν _ hnn hmom
    let mi : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let di : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let di' : Nonempty (Fin d') := ⟨⟨0, hd'⟩⟩
    have hmin := Fock.sphere_minimum_no_atom hM hnd v hv w hw hnn
    have hnorm_v (t : ℝ) : Fock.normalized v t =
        (∫ z, Fock.gauss z * ‖Fock.value v z‖^(2*t)) / Real.Gamma (1+t)^m := by
      unfold Fock.normalized; rw [Fintype.card_fin]
    have hRw : Fock.R w = (m : ℝ)^m * sSup {r : ℝ | ∃ z : Fin d' → ℂ, (∑ j, ‖z j‖^2) = 1 ∧ ‖Fock.value w z‖^2 = r} := by
      unfold Fock.R; rw [Fintype.card_fin]; rfl
    simp_rw [hnorm_v, hRw] at hmin
    exact hmin hmom

end PateAllOrders

end
