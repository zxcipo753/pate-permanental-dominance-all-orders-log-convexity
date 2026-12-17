module

public import PateAllOrders.MatrixFrame
public import PateAllOrders.MixedIntegral

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter Real Matrix
open scoped Classical ComplexOrder Matrix Topology Real ENNReal

section PosDefGaussian

variable {E : Type} [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
theorem psd_sum {ι : Type} (s : Finset ι) {f : ι → Matrix E E ℂ}
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem posDef_det_real_pos {A : Matrix E E ℂ} (hA : A.PosDef) :
    0 < (A.det).re ∧ (A.det).im = 0 := by
  have hdet : 0 < A.det := hA.det_pos
  have hle : (0 : ℂ) ≤ A.det := hdet.le
  rw [Complex.le_def] at hle
  have hne : A.det ≠ 0 := hdet.ne'
  have hpos : 0 < (A.det).re := by
    rcases hle.1.eq_or_lt with hre | hpos
    · exfalso
      apply hne
      exact Complex.ext hre.symm hle.2.symm
    · exact hpos
  exact ⟨hpos, hle.2.symm⟩

theorem posDef_det_eq_ofReal {A : Matrix E E ℂ} (hA : A.PosDef) :
    A.det = ((A.det).re : ℂ) :=
  Complex.ext rfl (by simp [(posDef_det_real_pos hA).2])

theorem density_integral_one : (∫ z : ℂ, density z) = 1 := by
  have h := shifted_gamma (s := 0) (by norm_num)
  simpa using h

theorem integral_density_scale {c : ℝ} (hc : 0 < c) :
    (∫ z : ℂ, Real.exp (-(c * ‖z‖ ^ 2)) / π) = c⁻¹ := by
  have hlin := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℂ))
    density (Real.sqrt c) (hR := Real.sqrt_nonneg c)
  rw [Complex.finrank_real_complex, Real.sq_sqrt hc.le, smul_eq_mul, density_integral_one, mul_one] at hlin
  rw [← hlin]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [density]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hc), mul_pow, Real.sq_sqrt hc.le]

theorem posDef_gaussian_integral {A : Matrix E E ℂ} (hA : A.PosDef) :
    Integrable (fun z : E → ℂ => Real.exp (-(herm z (A *ᵥ z)).re) / π ^ Fintype.card E) ∧
    (∫ z : E → ℂ, Real.exp (-(herm z (A *ᵥ z)).re) / π ^ Fintype.card E) = ((A.det).re)⁻¹ := by
  let hH := hA.isHermitian
  let U : Matrix E E ℂ := hH.eigenvectorUnitary.val
  let L : E → ℝ := hH.eigenvalues
  have hU_left : Uᴴ * U = 1 := hH.eigenvectorUnitary.property.1
  have hU_right : U * Uᴴ = 1 := hH.eigenvectorUnitary.property.2
  have hspec : A = U * diagonal (fun j => (L j : ℂ)) * Uᴴ := hH.spectral_theorem
  have hL_pos : ∀ j, 0 < L j := hA.eigenvalues_pos
  have hdet_eq : (A.det).re = ∏ j, L j := by
    have hd : A.det = ∏ j, (L j : ℂ) := by
      rw [hspec, det_mul, det_mul, mul_right_comm, ← det_mul, hU_right, det_one, one_mul,
        det_diagonal]
    rw [hd, ← Complex.ofReal_prod, Complex.ofReal_re]
  let T : (E → ℂ) →ₗ[ℂ] (E → ℂ) := Matrix.toLin' U
  have hT_apply (x : E → ℂ) : T x = U *ᵥ x := rfl
  have hT_iso : ∀ x y : E → ℂ, herm (T x) (T y) = herm x y := by
    intro x y
    rw [hT_apply, hT_apply, Resolvent.forward, mulVec_mulVec, hU_left, one_mulVec]
  have hquad (z : E → ℂ) : (herm (T z) (A *ᵥ T z)).re = ∑ j, L j * ‖z j‖ ^ 2 := by
    have hAT : A *ᵥ T z = T (fun j => (L j : ℂ) * z j) := by
      rw [hT_apply, hT_apply, hspec, mulVec_mulVec, Matrix.mul_assoc, hU_left, Matrix.mul_one,
        ← mulVec_mulVec]
      congr 1
      funext j
      exact mulVec_diagonal _ _ j
    rw [hAT, hT_iso]
    change (∑ j, star (z j) * ((L j : ℂ) * z j)).re = _
    rw [Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, norm_square, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  have hf_T (z : E → ℂ) :
      Real.exp (-(herm (T z) (A *ᵥ T z)).re) / π ^ Fintype.card E =
        ∏ j, (Real.exp (-(L j * ‖z j‖ ^ 2)) / π) := by
    rw [hquad, ← Finset.sum_neg_distrib, Real.exp_sum, prod_div_distrib, prod_const, card_univ]
  have hint_val :
      (∫ z : E → ℂ, Real.exp (-(herm z (A *ᵥ z)).re) / π ^ Fintype.card E) = ((A.det).re)⁻¹ := by
    rw [← herm_integral T hT_iso (fun z => Real.exp (-(herm z (A *ᵥ z)).re) / π ^ Fintype.card E)]
    simp_rw [hf_T]
    rw [integral_fintype_prod_volume_eq_prod (fun j => fun w : ℂ => Real.exp (-(L j * ‖w‖ ^ 2)) / π)]
    simp_rw [fun j => integral_density_scale (hL_pos j)]
    rw [hdet_eq, prod_inv_distrib]
  have hpos : 0 < ((A.det).re)⁻¹ := inv_pos.mpr (posDef_det_real_pos hA).1
  exact ⟨Integrable.of_integral_ne_zero (hint_val.symm ▸ hpos.ne'), hint_val⟩

theorem posDef_det_mono {A B : Matrix E E ℂ} (hA : A.PosDef)
    (hBA : (B - A).PosSemidef) : (A.det).re ≤ (B.det).re := by
  let hH := hA.isHermitian
  let U : Matrix E E ℂ := hH.eigenvectorUnitary.val
  let L : E → ℝ := hH.eigenvalues
  have hU_left : Uᴴ * U = 1 := hH.eigenvectorUnitary.property.1
  have hU_right : U * Uᴴ = 1 := hH.eigenvectorUnitary.property.2
  have hL_pos : ∀ j, 0 < L j := hA.eigenvalues_pos
  let S : Matrix E E ℂ := U * diagonal (fun j => ((Real.sqrt (L j))⁻¹ : ℂ)) * Uᴴ
  have hS_herm : Sᴴ = S := by
    unfold S
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
      Matrix.mul_assoc]
    congr 2
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hSAS : S * A * S = 1 := by
    have hA_eq : A = U * diagonal (fun j => (L j : ℂ)) * Uᴴ := hH.spectral_theorem
    have hdiag : diagonal (fun j => ((Real.sqrt (L j))⁻¹ : ℂ)) * diagonal (fun j => (L j : ℂ)) *
        diagonal (fun j => ((Real.sqrt (L j))⁻¹ : ℂ)) = 1 := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, one_apply_eq]
        have hs : (Real.sqrt (L i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hL_pos i)).ne'
        have hsq : ((Real.sqrt (L i) : ℂ)) * ((Real.sqrt (L i) : ℂ)) = (L i : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hL_pos i).le]
        rw [← hsq]
        field_simp [hs]
      · simp [diagonal_apply_ne, one_apply_ne, hij]
    calc S * A * S
        = U * diagonal (fun j => ((Real.sqrt (L j))⁻¹ : ℂ)) * (Uᴴ * U) *
            diagonal (fun j => (L j : ℂ)) * (Uᴴ * U) *
            diagonal (fun j => ((Real.sqrt (L j))⁻¹ : ℂ)) * Uᴴ := by
          unfold S; rw [hA_eq]; simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun j => ((Real.sqrt (L j))⁻¹ : ℂ)) *
            diagonal (fun j => (L j : ℂ)) *
            diagonal (fun j => ((Real.sqrt (L j))⁻¹ : ℂ))) * Uᴴ := by
          rw [hU_left]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hdiag, Matrix.mul_one, hU_right]
  let P : Matrix E E ℂ := S * (B - A) * S
  have hP_psd : P.PosSemidef := by
    have := hBA.mul_mul_conjTranspose_same S
    rwa [hS_herm] at this
  have hSBS : S * B * S = 1 + P := by
    unfold P
    rw [Matrix.mul_sub, Matrix.sub_mul, hSAS, add_sub_cancel]
  have hdet_1P : 1 ≤ ((1 + P).det).re := by
    let hPH := hP_psd.isHermitian
    let V := hPH.eigenvectorUnitary.val
    have hV_right : V * Vᴴ = 1 := hPH.eigenvectorUnitary.property.2
    have hP_eq : P = V * diagonal (fun j => (hPH.eigenvalues j : ℂ)) * Vᴴ := hPH.spectral_theorem
    have h1P : 1 + P = V * diagonal (fun j => ((1 + hPH.eigenvalues j : ℝ) : ℂ)) * Vᴴ := by
      have hdiag1 : (1 : Matrix E E ℂ) + diagonal (fun j => (hPH.eigenvalues j : ℂ)) =
          diagonal (fun j => ((1 + hPH.eigenvalues j : ℝ) : ℂ)) := by
        ext i j; by_cases h : i = j <;> simp [h]
      calc (1 : Matrix E E ℂ) + P
          = V * Vᴴ + V * diagonal (fun j => (hPH.eigenvalues j : ℂ)) * Vᴴ := by
            rw [hV_right, ← hP_eq]
        _ = V * (1 + diagonal (fun j => (hPH.eigenvalues j : ℂ))) * Vᴴ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
        _ = V * diagonal (fun j => ((1 + hPH.eigenvalues j : ℝ) : ℂ)) * Vᴴ := by
            rw [hdiag1]
    have hd : (1 + P).det = ∏ j, ((1 + hPH.eigenvalues j : ℝ) : ℂ) := by
      rw [h1P, det_mul, det_mul, mul_right_comm, ← det_mul, hV_right, det_one, one_mul, det_diagonal]
    rw [hd, ← Complex.ofReal_prod, Complex.ofReal_re]
    have hone : (1 : ℝ) = ∏ _ : E, (1 : ℝ) := by simp
    rw [hone]
    exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun j _ =>
      by linarith [hP_psd.eigenvalues_nonneg j]
  have hdet_S2 : (S.det) ^ 2 * A.det = 1 := by
    have := congrArg Matrix.det hSAS
    rw [det_mul, det_mul, det_one] at this
    linear_combination this
  have hdet_prod : ((1 + P).det).re * (A.det).re = (B.det).re := by
    have h1 : (1 + P).det * A.det = B.det := by
      rw [← hSBS, det_mul, det_mul]
      calc S.det * B.det * S.det * A.det = B.det * (S.det ^ 2 * A.det) := by ring
        _ = B.det := by rw [hdet_S2, mul_one]
    have h1P_pd : (1 + P).PosDef := PosDef.one.add_posSemidef hP_psd
    have hre := congrArg Complex.re h1
    rw [posDef_det_eq_ofReal h1P_pd, posDef_det_eq_ofReal hA, ← Complex.ofReal_mul,
      Complex.ofReal_re] at hre
    exact hre
  have hA_pos := (posDef_det_real_pos hA).1
  nlinarith

omit [DecidableEq E] in
theorem posDef_vecMulVec_psd (u : E → ℂ) : (Matrix.vecMulVec u (star u)).PosSemidef := by
  let V : Matrix Unit E ℂ := fun _ j => star (u j)
  have heq : Matrix.vecMulVec u (star u) = Vᴴ * V := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply]
    simp [Matrix.vecMulVec_apply, V]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self V

theorem posDef_det_rank_one_update {T : Matrix E E ℂ} (hT : T.PosDef) (u : E → ℂ)
    {c : ℝ} (hc : 0 ≤ c) :
    let M' := T + (c : ℂ) • Matrix.vecMulVec u (star u)
    M'.PosDef ∧ (M'.det).re = (T.det).re * (1 + c * (herm u (T⁻¹ *ᵥ u)).re) := by
  intro M'
  have hM'_pd : M'.PosDef := hT.add_posSemidef
    ((posDef_vecMulVec_psd u).smul (Complex.zero_le_real.mpr hc))
  refine ⟨hM'_pd, ?_⟩
  have hT_unit : IsUnit T.det := (isUnit_iff_isUnit_det T).mp hT.isUnit
  have hfac : M' = T * (1 + (c : ℂ) • Matrix.vecMulVec (T⁻¹ *ᵥ u) (star u)) := by
    dsimp only [M']
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    congr 2
    ext i j
    change u i * star (u j) = ∑ x, T i x * ((T⁻¹ *ᵥ u) x * star (u j))
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    have hcancel : (T *ᵥ (T⁻¹ *ᵥ u)) i = u i := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hT_unit, one_mulVec]
    have hrow : (∑ x, T i x * (T⁻¹ *ᵥ u) x) = (T *ᵥ (T⁻¹ *ᵥ u)) i := rfl
    rw [hrow, hcancel]
  let colU : Matrix E Unit ℂ := fun i _ => (c : ℂ) * (T⁻¹ *ᵥ u) i
  let rowU : Matrix Unit E ℂ := fun _ j => star (u j)
  have hrank1 : (c : ℂ) • Matrix.vecMulVec (T⁻¹ *ᵥ u) (star u) = colU * rowU := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_unique]
    simp [colU, rowU, Matrix.vecMulVec_apply, mul_assoc]
  have hdet1 : (1 + (c : ℂ) • Matrix.vecMulVec (T⁻¹ *ᵥ u) (star u)).det =
      1 + (c : ℂ) * herm u (T⁻¹ *ᵥ u) := by
    rw [hrank1, Matrix.det_one_add_mul_comm, Matrix.det_unique]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, rowU, colU, herm,
      dotProduct, Pi.star_apply, mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => by ring
  have hdet_eq : M'.det = T.det * (1 + (c : ℂ) * herm u (T⁻¹ *ᵥ u)) := by
    rw [hfac, det_mul, hdet1]
  have hre := congrArg Complex.re hdet_eq
  rw [posDef_det_eq_ofReal hT] at hre
  rw [hre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re, Complex.one_re, real_mul_re]

end PosDefGaussian

section MellinHdet

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq E]

theorem mellin_gamma_real {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    Integrable (fun y : ℝ => Real.exp (p * y - x * Real.exp y)) ∧
    (∫ y : ℝ, Real.exp (p * y - x * Real.exp y)) = Real.Gamma p * x ^ (-p) := by
  have h1 : (∫ y : ℝ, Real.exp (p * y - Real.exp y)) = Real.Gamma p := by
    rw [Real.Gamma_eq_integral hp]
    have hbij : Set.BijOn Real.exp Set.univ (Set.Ioi 0) :=
      ⟨fun _ _ => Real.exp_pos _, Real.exp_injective.injOn,
        fun u hu => ⟨Real.log u, trivial, Real.exp_log hu⟩⟩
    have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun y _ => (Real.hasDerivAt_exp y).hasDerivWithinAt) Real.exp_injective.injOn
      (fun u : ℝ => Real.exp (-u) * u ^ (p - 1))
    rw [hbij.image_eq, setIntegral_univ] at hsub
    rw [hsub]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [abs_of_pos (Real.exp_pos y), smul_eq_mul, Real.rpow_def_of_pos (Real.exp_pos y),
      Real.log_exp, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hshift : (∫ y : ℝ, Real.exp (p * y - x * Real.exp y)) = Real.Gamma p * x ^ (-p) := by
    have heq : (fun y : ℝ => Real.exp (p * y - x * Real.exp y)) =
        fun y => x ^ (-p) * Real.exp (p * (y + Real.log x) - Real.exp (y + Real.log x)) := by
      funext y
      rw [Real.rpow_def_of_pos hx, ← Real.exp_add, Real.exp_add y (Real.log x), Real.exp_log hx]
      congr 1
      ring
    rw [heq, integral_const_mul,
      integral_add_right_eq_self (fun y : ℝ => Real.exp (p * y - Real.exp y)) (Real.log x),
      h1, mul_comm]
  have hpos : 0 < Real.Gamma p * x ^ (-p) := mul_pos (Gamma_pos_of_pos hp) (rpow_pos_of_pos hx _)
  exact ⟨Integrable.of_integral_ne_zero (hshift.symm ▸ hpos.ne'), hshift⟩

def Hmat (v : I → E → ℂ) (y : I → ℝ) : Matrix E E ℂ :=
  1 + ∑ i, (Real.exp (y i) : ℂ) • Matrix.vecMulVec (v i) (star (v i))

def Hdet (v : I → E → ℂ) (y : I → ℝ) : ℝ := ((Hmat v y).det).re

theorem Hmat_posDef (v : I → E → ℂ) (y : I → ℝ) : (Hmat v y).PosDef := by
  unfold Hmat
  refine PosDef.one.add_posSemidef ?_
  exact psd_sum univ fun i _ =>
    (posDef_vecMulVec_psd (v i)).smul (Complex.zero_le_real.mpr (exp_pos _).le)

theorem Hdet_pos (v : I → E → ℂ) (y : I → ℝ) : 0 < Hdet v y :=
  (posDef_det_real_pos (Hmat_posDef v y)).1

theorem Hdet_continuous (v : I → E → ℂ) : Continuous (Hdet v) := by
  unfold Hdet Hmat
  have hmat : Continuous (fun y : I → ℝ =>
      (1 : Matrix E E ℂ) + ∑ i, (Real.exp (y i) : ℂ) • Matrix.vecMulVec (v i) (star (v i))) := by
    refine continuous_const.add (continuous_finsetSum _ fun i _ => ?_)
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_apply i))).smul
      continuous_const
  exact Complex.continuous_re.comp (by fun_prop)

theorem Hmat_quad (v : I → E → ℂ) (y : I → ℝ) (z : E → ℂ) :
    (herm z (Hmat v y *ᵥ z)).re = radiusSq z + ∑ i, Real.exp (y i) * ‖herm (v i) z‖ ^ 2 := by
  unfold Hmat herm
  rw [add_mulVec, one_mulVec, dotProduct_add, Complex.add_re]
  congr 1
  · change (herm z z).re = radiusSq z
    rw [herm_self, Complex.ofReal_re]
  · rw [sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    change (herm z (((Real.exp (y i) : ℂ) • Matrix.vecMulVec (v i) (star (v i))) *ᵥ z)).re = _
    rw [smul_mulVec, herm_smul_right, real_mul_re]
    congr 1
    have hvec : Matrix.vecMulVec (v i) (star (v i)) *ᵥ z = herm (v i) z • v i := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        herm, sum_mul]
      refine sum_congr rfl fun l _ => by ring
    rw [hvec, herm_smul_right, ← herm_star (v i) z, mul_comm, norm_square, Complex.ofReal_re]
    rfl

theorem Hdet_eq_gram [DecidableEq I] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (y : I → ℝ) :
    Hdet v y = ((1 + M * diagonal (fun i => (Real.exp (y i) : ℂ))).det).re := by
  let V : Matrix E I ℂ := fun k i => v i k
  let D : Matrix I I ℂ := diagonal (fun i => (Real.exp (y i) : ℂ))
  have hM : M = Vᴴ * V := Matrix.ext hv
  have hVD : V * D = fun k i => v i k * (Real.exp (y i) : ℂ) := by
    ext k i
    rw [Matrix.mul_diagonal]
  have hH : Hmat v y = 1 + (V * D) * Vᴴ := by
    ext k l
    simp only [Hmat, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Pi.star_apply]
    rw [Matrix.mul_apply, hVD]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply]
    change (Real.exp (y i) : ℂ) * (v i k * star (v i l)) =
      v i k * (Real.exp (y i) : ℂ) * star (v i l)
    ring
  unfold Hdet
  rw [hH, Matrix.det_one_add_mul_comm, ← Matrix.mul_assoc, ← hM]

theorem mellin_determinant_ennreal {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    (p : I → ℝ) (hp : ∀ i, 0 < p i) :
    (∏ i, ENNReal.ofReal (Real.Gamma (p i))) *
      (∫⁻ z : E → ℂ, ENNReal.ofReal (productWeight v (fun i => -p i) z)) =
    ∫⁻ y : I → ℝ, ENNReal.ofReal (Real.exp (∑ i, p i * y i) / Hdet v y) := by
  let F (q : (E → ℂ) × (I → ℝ)) : ℝ≥0∞ :=
    ENNReal.ofReal (gauss q.1 * Real.exp (∑ i, (p i * q.2 i - ‖herm (v i) q.1‖ ^ 2 * Real.exp (q.2 i))))
  have hF_meas : Measurable F := by
    unfold F gauss density herm dotProduct
    fun_prop
  have hswap := MeasureTheory.lintegral_lintegral_swap
    (μ := (volume : Measure (E → ℂ))) (ν := (volume : Measure (I → ℝ)))
    (f := fun z y => F (z, y)) hF_meas.aemeasurable
  have hlhs : (∫⁻ z : E → ℂ, ∫⁻ y : I → ℝ, F (z, y)) =
      (∏ i, ENNReal.ofReal (Real.Gamma (p i))) *
        (∫⁻ z : E → ℂ, ENNReal.ofReal (productWeight v (fun i => -p i) z)) := by
    rw [← lintegral_const_mul _ (by unfold productWeight gauss density herm dotProduct; fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [all_nonzero v hv hd] with z hz
    have hpos_i (i : I) : 0 < ‖herm (v i) z‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hz i))
    let fz (i : I) (t : ℝ) : ℝ := Real.exp (p i * t - ‖herm (v i) z‖ ^ 2 * Real.exp t)
    have hprod_eq : (∫ y : I → ℝ, ∏ i, fz i (y i)) =
        ∏ i, (Real.Gamma (p i) * (‖herm (v i) z‖ ^ 2) ^ (-p i)) := by
      rw [integral_fintype_prod_volume_eq_prod fz]
      exact prod_congr rfl fun i _ => (mellin_gamma_real (hp i) (hpos_i i)).2
    have hprod_pos : 0 < ∏ i, (Real.Gamma (p i) * (‖herm (v i) z‖ ^ 2) ^ (-p i)) :=
      prod_pos fun i _ => mul_pos (Gamma_pos_of_pos (hp i)) (rpow_pos_of_pos (hpos_i i) _)
    have hprod_int : Integrable (fun y : I → ℝ => ∏ i, fz i (y i)) volume :=
      Integrable.of_integral_ne_zero (hprod_eq.symm ▸ hprod_pos.ne')
    have hinner : (∫⁻ y : I → ℝ, F (z, y)) =
        ENNReal.ofReal (gauss z) *
          ENNReal.ofReal (∏ i, (Real.Gamma (p i) * (‖herm (v i) z‖ ^ 2) ^ (-p i))) := by
      have hsplit (y : I → ℝ) : F (z, y) =
          ENNReal.ofReal (gauss z) * ENNReal.ofReal (∏ i, fz i (y i)) := by
        unfold F fz
        rw [Real.exp_sum, ENNReal.ofReal_mul (gauss_nonneg z)]
      simp_rw [hsplit]
      rw [lintegral_const_mul _ (by unfold fz; fun_prop),
        ← ofReal_integral_eq_lintegral_ofReal hprod_int
          (Eventually.of_forall fun y => prod_nonneg fun i _ => (exp_pos _).le), hprod_eq]
    rw [hinner, Finset.prod_mul_distrib,
      ENNReal.ofReal_mul (prod_nonneg fun i _ => (Gamma_pos_of_pos (hp i)).le),
      ENNReal.ofReal_prod_of_nonneg fun i _ => (Gamma_pos_of_pos (hp i)).le,
      mul_left_comm, ← ENNReal.ofReal_mul (gauss_nonneg z)]
    rfl
  have hrhs : (∫⁻ y : I → ℝ, ∫⁻ z : E → ℂ, F (z, y)) =
      ∫⁻ y : I → ℝ, ENNReal.ofReal (Real.exp (∑ i, p i * y i) / Hdet v y) := by
    refine lintegral_congr fun y => ?_
    have hsplit (z : E → ℂ) : F (z, y) =
        ENNReal.ofReal (Real.exp (∑ i, p i * y i)) *
          ENNReal.ofReal (Real.exp (-(herm z (Hmat v y *ᵥ z)).re) / π ^ Fintype.card E) := by
      unfold F
      rw [← ENNReal.ofReal_mul (exp_pos _).le]
      congr 1
      rw [gauss_radius, Hmat_quad, neg_add, Real.exp_add, sum_sub_distrib, Real.exp_sub,
        Real.exp_neg, Real.exp_neg, div_eq_mul_inv]
      have hcomm : ∑ i, ‖herm (v i) z‖ ^ 2 * Real.exp (y i) =
          ∑ i, Real.exp (y i) * ‖herm (v i) z‖ ^ 2 := sum_congr rfl fun i _ => mul_comm _ _
      rw [hcomm]
      ring
    simp_rw [hsplit]
    rw [lintegral_const_mul _ (by unfold herm dotProduct Hmat; fun_prop)]
    obtain ⟨hint, heq⟩ := posDef_gaussian_integral (Hmat_posDef v y)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity),
      heq, ← ENNReal.ofReal_mul (exp_pos _).le, div_eq_mul_inv, Hdet]
  rw [← hlhs, hswap, hrhs]

end MellinHdet

end PateAllOrders.Fock

end
