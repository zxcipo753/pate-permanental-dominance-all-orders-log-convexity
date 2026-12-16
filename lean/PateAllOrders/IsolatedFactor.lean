module

public import PateAllOrders.MixedDeficits

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open Real Set

theorem radial_law (f : ℝ → ℝ) :
    (∫ z : ℂ, density z * f (‖z‖^2)) = ∫ t in Ioi (0:ℝ), exp (-t)*f t := by
  have he : (volume : Measure ℂ).real (Metric.ball 0 1) = π := by
    simp [Measure.real,Complex.volume_ball,NNReal.coe_real_pi]
  rw [← integral_comp_rpow_Ioi_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold density
  rw [integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun r : ℝ => exp (-(r^2)) / π * f (r^2)),he,Complex.finrank_real_complex]
  simp only [Nat.reduceSub,pow_one,nsmul_eq_mul,smul_eq_mul,Real.rpow_two,
    show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one,Nat.cast_ofNat]
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  field_simp

theorem unit_law (f : ℝ → ℝ) :
    (∫ z : Unit → ℂ, gauss z * f (‖z ()‖^2)) = ∫ t in Ioi (0:ℝ), exp (-t)*f t := by
  let g (z : ℂ) := density z * f (‖z‖^2)
  have he := integral_fintype_prod_volume_eq_prod (fun _ : Unit => g)
  simpa only [gauss,Fintype.prod_unique,g,radial_law] using! he

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {M : Matrix I I ℂ}
    (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (hp : PositiveDiag M) (p : I → ℝ) {i : I} (ho : ∀ j, i ≠ j → M i j = 0)

include hv hp ho

theorem separated (φ : ℝ → ℝ) :
    (∫ z, productWeight v p z * φ (‖herm (v i) z‖^2 / (M i i).re)) =
      (∫ t in Ioi (0:ℝ), exp (-t) * ((t ^ p i)*φ t)) *
        ((M i i).re ^ p i *
          (∫ z, gauss z * ∏ j ∈ univ.erase i, (‖herm (v j) z‖^2)^(p j))) := by
  let a : ℂ := (Real.sqrt (M i i).re : ℂ)
  let w (j : I) := if j = i then join (fun _ : Unit => a) (0 : E → ℂ)
    else join (0 : Unit → ℂ) (v j)
  have ha : ‖a‖^2 = (M i i).re := by
    simp only [a,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hp i).le]
  have hw (j k : I) : M j k = ∑ x, star (w j x)*w k x := by
    change M j k = herm (w j) (w k)
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · subst k
        simp only [w,ite_true,herm_join]
        simp only [herm,dotProduct_zero,add_zero]
        simp only [dotProduct,Fintype.sum_unique,Pi.star_apply,norm_square,ha]
        exact (diagonal_real (of_gram v hv) i).2.symm
      simp only [w,hk,↓reduceIte,herm_join]
      simp [herm,ho k (Ne.symm hk)]
    by_cases hk : k = i
    · subst k
      have hh : M j i = 0 := by
        rw [← (of_gram v hv).isHermitian.apply j i,ho _ (Ne.symm hj),star_zero]
      simp only [w,hj,↓reduceIte,herm_join]
      simp [herm,hh]
    simp only [w,hj,hk,↓reduceIte,herm_join]
    simp only [herm,dotProduct_zero,zero_add]
    exact hv _ _
  let F (x : I → ℂ) := (∏ j, (‖x j‖^2)^(p j))*φ (‖x i‖^2/(M i i).re)
  have he : (∫ z, productWeight v p z * φ (‖herm (v i) z‖^2/(M i i).re)) =
      functional v F := by simp only [productWeight,functional,F,mul_assoc]
  rw [he,functional_gram v w hv hw F,functional,
    ← unit_law (fun t => t^p i*φ t),← integral_const_mul]
  apply integral_join
  intro x y
  have hi : ‖herm (w i) (join x y)‖^2 = (M i i).re * ‖x ()‖^2 := by
    simp only [w,ite_true,herm_join]
    simp [herm,dotProduct,mul_pow,ha]
  have hrest : (∏ j ∈ univ.erase i, (‖herm (w j) (join x y)‖^2)^(p j)) =
      (∏ j ∈ univ.erase i, (‖herm (v j) y‖^2)^(p j)) := by
    apply prod_congr rfl
    intro j hj
    simp only [w,(mem_erase.mp hj).1,↓reduceIte,herm_join]
    simp [herm]
  unfold F
  rw [gauss_join,← prod_erase_mul _ _ (mem_univ i),hrest,hi,
    mul_div_cancel_left₀ _ (hp i).ne',Real.mul_rpow (hp i).le (sq_nonneg _)]
  ring

theorem gamma_factor (φ : ℝ → ℝ) (hi : 0 < p i) :
    Gamma (1+p i) * (∫ z, productWeight v p z * φ (‖herm (v i) z‖^2/(M i i).re)) =
      (∫ t in Ioi (0:ℝ), exp (-t)*((t^p i)*φ t)) * mixedMass v p := by
  have h := separated v hv hp p ho (fun _ => 1)
  simp only [mul_one] at h
  rw [← mixedMass] at h
  have hg : (∫ t in Ioi (0:ℝ), exp (-t)*t^p i) = Gamma (1+p i) := by
    rw [← radial_law (fun t => t^p i),shifted_gamma (by linarith : -1 < p i)]
  rw [hg] at h
  rw [separated v hv hp p ho,h]
  ring


theorem deficit_isolated [Nonempty I] (hs : ∀ j, 0 < p j) : deficit M v p i = 0 := by
  have h := gamma_factor v hv hp p ho (fun t => t⁻¹) (hs i)
  have h1 : (∫ t in Ioi (0:ℝ), exp (-t)*(t^p i*t⁻¹)) = Gamma (p i) := by
    have he : (∫ t in Ioi (0:ℝ), exp (-t)*t^(p i-1)) = Gamma (p i) := by
      rw [← radial_law (fun t => t^(p i-1)),shifted_gamma (by linarith [hs i] : -1 < p i-1),
        show 1+(p i-1) = p i by ring]
    refine (integral_congr_ae ?_).trans he
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.rpow_sub_one (mem_Ioi.mp ht).ne',div_eq_mul_inv]
  rw [h1,add_comm 1,Real.Gamma_add_one (hs i).ne'] at h
  have hg := Real.Gamma_pos_of_pos (hs i)
  have hz := mixed_pos v hv hp p (fun j => (hs j).le)
  have he : p i * (∫ z, inverseDensity M v p i z) = mixedMass v p := by
    apply mul_left_cancel₀ hg.ne'
    simp only [inverseDensity,div_eq_mul_inv,mul_assoc] at h ⊢
    simpa only [mul_left_comm (p i) (Gamma (p i))] using h
  rw [deficit,← mul_div_assoc,he,div_self hz.ne',sub_self]

theorem isolated_resolvent [Nonempty I] (hs : ∀ j, 0 < p j) (b : ℝ) :
    (∫ z, productWeight v p z / (‖herm (v i) z‖^2 / (M i i).re+b)^2) / mixedMass v p =
    (∫ t in Ioi (0:ℝ), t^(p i) * exp (-t) / (t+b)^2) / Gamma (1+p i) := by
  have h := gamma_factor v hv hp p ho (fun t => ((t+b)^2)⁻¹) (hs i)
  rw [div_eq_div_iff (mixed_pos v hv hp p (fun j => (hs j).le)).ne'
    (Gamma_pos_of_pos (by linarith [hs i])).ne',mul_comm]
  simp only [div_eq_mul_inv,mul_assoc] at h ⊢
  simpa only [mul_left_comm (exp _) (_ ^ p i)] using h

end PateAllOrders.Fock

end
