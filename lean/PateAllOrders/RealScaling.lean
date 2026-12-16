module

public import PateAllOrders.RealMoments
public import PateAllOrders.GammaBlocks

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter Real
open scoped Classical ComplexOrder

variable {I D : Type} [Fintype I] [Fintype D]

theorem radius_exp (u : ℝ) (z : D → ℂ) :
    radiusSq (exp u • z) = exp (2*u) * radiusSq z := by
  rw [radiusSq, radiusSq, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (exp_pos _).le, mul_pow,
    two_mul, exp_add, pow_two]

theorem gauss_radius (z : D → ℂ) :
    gauss z = exp (-radiusSq z) / π ^ Fintype.card D := by
  rw [gauss, radiusSq, ← sum_neg_distrib, Real.exp_sum]
  simp only [density, prod_div_distrib, prod_const, card_univ]

theorem gauss_exp (u : ℝ) (z : D → ℂ) :
    gauss (exp u • z) = exp ((1-exp (2*u))*radiusSq z) * gauss z := by
  rw [gauss_radius, gauss_radius, radius_exp, ← mul_div_assoc, ← exp_add]
  ring_nf

theorem value_exp (v : I → D → ℂ) (u t : ℝ) (z : D → ℂ) :
    (‖value v (exp u • z)‖^2)^t =
    exp ((Fintype.card I * (2*u))*t) * (‖value v z‖^2)^t := by
  have h : exp u • z = fun j => (exp u : ℂ)*z j := by
    funext j; rw [Pi.smul_apply, Complex.real_smul]
  rw [h, homogeneous, mul_rpow (by positivity) (sq_nonneg _), exp_mul _ t,
    exp_nat_mul, two_mul, exp_add, pow_two]

theorem radial_exp (v : I → D → ℂ) (k : ℕ) (u t : ℝ) (z : D → ℂ) :
    radialReal v k t (exp u • z) =
      exp ((Fintype.card I * (2*u))*t + k*(2*u)) *
        (exp ((1-exp (2*u))*radiusSq z) * radialReal v k t z) := by
  rw [radialReal, radialReal, gauss_exp, value_exp, radius_exp, mul_pow,
    exp_add (_*t) (k*(2*u)), exp_nat_mul]
  ring

theorem mass_exp (v : I → D → ℂ) (k : ℕ) (u t : ℝ) :
    (∫ z, exp ((1-exp (2*u))*radiusSq z) * radialReal v k t z) =
      exp ((-2*(Fintype.card D + (Fintype.card I:ℝ)*t+k))*u) * mass v k t := by
  have h := Measure.integral_comp_smul_of_nonneg volume (radialReal v k t) (exp u)
    (hR := (exp_pos _).le)
  have hd : Module.finrank ℝ (D → ℂ) = Fintype.card D * 2 := by
    rw [Module.finrank_pi_fintype]
    simp only [Complex.finrank_real_complex, sum_const, card_univ, smul_eq_mul]
  simp_rw [radial_exp] at h
  rw [integral_const_mul, hd, smul_eq_mul, ← exp_nat_mul, ← exp_neg] at h
  apply mul_left_cancel₀ (exp_pos ((Fintype.card I * (2*u))*t + k*(2*u))).ne'
  rw [h, ← mul_assoc, ← exp_add]
  unfold mass
  push_cast
  ring_nf

variable [DecidableEq I] [Nonempty D] {A : Matrix I I ℂ}

/-- A supporting line for the exponential gives an exact moment recursion.
Only a scalar function is differentiated. -/
theorem mass_succ (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag A)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    mass v (k+1) t = (Fintype.card D + (Fintype.card I:ℝ)*t+k) * mass v k t := by
  let c := -2 * (Fintype.card D + (Fintype.card I:ℝ)*t+k)
  let p := mass v k t
  let q := mass v (k+1) t
  let f := fun u : ℝ => exp (c*u)*p - (1-exp (2*u))*q
  have hm : IsLocalMin f 0 := by
    refine Eventually.of_forall fun u => ?_
    let r := 1-exp (2*u)
    have h : (∫ z, radialReal v k t z + r * radialReal v (k+1) t z) ≤
        ∫ z, exp (r*radiusSq z) * radialReal v k t z := by
      have he : (∫ z, exp (r*radiusSq z) * radialReal v k t z) ≠ 0 := by
        rw [show r = 1-exp (2*u) from rfl, mass_exp]
        exact (mul_pos (exp_pos _) (mass_pos v hv hd k ht)).ne'
      apply integral_mono ((radial_integrable v hv hd k ht).add
        ((radial_integrable v hv hd (k+1) ht).const_mul r)) (Integrable.of_integral_ne_zero he)
      intro z
      have h := mul_le_mul_of_nonneg_right (add_one_le_exp (r*radiusSq z))
        (radial_nonneg v k t z)
      have hs : radialReal v (k+1) t z = radialReal v k t z * radiusSq z := by
        unfold radialReal
        rw [pow_succ]
        ring
      dsimp only [Pi.add_apply]
      rw [hs]
      linarith
    rw [integral_add (radial_integrable v hv hd k ht)
      ((radial_integrable v hv hd (k+1) ht).const_mul r), integral_const_mul,
      show r = 1-exp (2*u) from rfl, mass_exp] at h
    change p + (1-exp (2*u))*q ≤ exp (c*u) * p at h
    change f 0 ≤ f u
    simp only [f, mul_zero, exp_zero, one_mul, sub_self, zero_mul, sub_zero]
    exact le_sub_iff_add_le.mpr h
  have h := hasDerivAt_id' (0:ℝ)
  have h' := (((h.const_mul c).exp).mul_const p).sub
    ((((h.const_mul 2).exp).const_sub 1).mul_const q)
  have e := hm.hasDerivAt_eq_zero h'
  simp only [mul_zero, exp_zero, mul_one, one_mul] at e
  unfold c p q at e
  linarith

theorem mass_log (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag A)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    log (mass v k t) = log (mass v 0 t) +
      ∑ i ∈ range k, log (Fintype.card D + (Fintype.card I:ℝ)*t+i) := by
  induction k with
  | zero => rw [sum_range_zero, add_zero]
  | succ k ih =>
    rw [mass_succ v hv hd k ht, log_mul (by positivity) (mass_pos v hv hd k ht).ne',
      ih, sum_range_succ]
    ring

theorem continuous_log_convexity (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag A)
    (hr : 2*Fintype.card D ≤ Fintype.card I+1) :
    ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => log
      ((∫ z, gauss z * ‖value v z‖^(2*t)) / Gamma (1+t)^Fintype.card I)) := by
  have h : ConvexOn ℝ (Set.Ici 0) (fun t => log (mass v 0 t / Gamma (1+t)^Fintype.card I)) :=
    GammaBlocks.normalize Fintype.card_pos hr (fun _ ht => mass_pos v hv hd 0 ht)
      (fun k => (convex_mass v hv hd k).congr (fun _ ht => mass_log v hv hd ht k))
  apply h.congr
  intro t _
  have he (z : D → ℂ) : radialReal v 0 t z = gauss z * ‖value v z‖^(2*t) := by
    rw [radialReal, pow_zero, mul_one, rpow_mul (norm_nonneg _), rpow_two]
  simp only [mass, he]

end PateAllOrders.Fock

end
