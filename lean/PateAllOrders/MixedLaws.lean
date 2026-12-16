module

public import PateAllOrders.Extremes
public import PateAllOrders.LogVariance

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open Real

variable {I E D : Type} [Fintype E] [Fintype D] {M : Matrix I I ℂ}

def functional (v : I → E → ℂ) (f : (I → ℂ) → ℝ) :=
  ∫ z, gauss z * f (fun i => herm (v i) z)

variable [Fintype I]

theorem functional_iso (v w : I → E → ℂ) (f : (I → ℂ) → ℝ)
    (h : ∀ i j, herm (v i) (v j) = herm (w i) (w j)) :
    functional v f = functional w f := by
  obtain ⟨T,hT,hw⟩ := align_gram v w h
  rw [functional,functional,← herm_integral T hT (fun z => gauss z * f (fun i => herm (w i) z))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hr := hT z z
  rw [herm_self,herm_self,Complex.ofReal_injective.eq_iff] at hr
  have he : (fun i => herm (w i) (T z)) = fun i => herm (v i) z := by
    funext i
    rw [← hw,hT]
  dsimp only
  rw [gauss_radius,gauss_radius,hr,he]

theorem functional_gram (v : I → E → ℂ) (w : I → D → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (hw : ∀ i j, M i j = ∑ x, star (w i x) * w j x) (f : (I → ℂ) → ℝ) :
    functional v f = functional w f := by
  let l := fun i => join (v i) (0 : D → ℂ)
  let r := fun i => join (0 : E → ℂ) (w i)
  have hl : functional l f = functional v f * ∫ y : D → ℂ, gauss y := by
    unfold functional
    apply integral_join
    intro x y
    simp only [l,herm_join,gauss_join]
    simp only [herm,star_zero,zero_dotProduct,add_zero]
    ring
  have hr : functional r f = (∫ x : E → ℂ, gauss x) * functional w f := by
    unfold functional
    apply integral_join
    intro x y
    simp only [r,herm_join,gauss_join]
    simp only [herm,star_zero,zero_dotProduct,zero_add]
    ring
  rw [gauss_total,mul_one] at hl
  rw [gauss_total,one_mul] at hr
  rw [← hl,← hr]
  apply functional_iso
  intro i j
  have he : herm (v i) (v j) = herm (w i) (w j) := (hv i j).symm.trans (hw i j)
  simp only [l,r,herm_join,he]
  simp only [herm,dotProduct_zero,add_zero,zero_add]

def productWeight (v : I → E → ℂ) (p : I → ℝ) (z : E → ℂ) :=
  gauss z * ∏ i, (‖herm (v i) z‖^2)^(p i)

def mixedMass (v : I → E → ℂ) (p : I → ℝ) := ∫ z, productWeight v p z

theorem mixed_gram (v : I → E → ℂ) (w : I → D → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (hw : ∀ i j, M i j = ∑ x, star (w i x) * w j x) (p : I → ℝ) :
    mixedMass v p = mixedMass w p :=
  functional_gram v w hv hw (fun z => ∏ i, (‖z i‖^2)^(p i))

theorem mixed_const (v : I → E → ℂ) (s : ℝ) (z : E → ℂ) :
    productWeight v (fun _ => s) z = gauss z * ‖value v z‖^(2*s) := by
  rw [productWeight,value,norm_prod,Real.rpow_mul (by positivity),Real.rpow_two,
    ← prod_pow,Real.finsetProd_rpow _ _ (fun _ _ => sq_nonneg _)]
  rfl

theorem shifted_gamma {s : ℝ} (hs : -1 < s) :
    (∫ z : ℂ, density z * (‖z‖^2)^s) = Gamma (1+s) := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2*s)
    (by norm_num) (by linarith)
  simp only [Real.rpow_two] at h
  have he (z : ℂ) : density z * (‖z‖^2)^s = ‖z‖^(2*s) * exp (-(‖z‖^2)) / π := by
    rw [rpow_mul (norm_nonneg _),rpow_two,density]
    ring
  simp_rw [he,integral_div,h,show (2*s+2)/2 = 1+s by ring]
  field_simp

variable [DecidableEq I]

theorem mixed_diagonal (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (hd : Diag M) (p : I → ℝ) (hp : ∀ i, -1 < p i) :
    mixedMass v p = ∏ i, (M i i).re ^ p i * Gamma (1+p i) := by
  have ha := of_gram v hv
  let a (i : I) := Real.sqrt (M i i).re
  let w (i j : I) : ℂ := if i = j then a i else 0
  have he (i : I) : ‖(a i:ℂ)‖^2 = (M i i).re := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (diagonal_real ha i).1]
  have hw (i j : I) : M i j = ∑ x, star (w i x) * w j x := by
    rw [sum_eq_single i]
    · by_cases h : i = j
      · subst j
        rw [show w i i = a i by simp [w],norm_square,he,(diagonal_real ha i).2]
      · simp [hd i j h,w,Ne.symm h]
    · intro b _ hb; simp [w,Ne.symm hb]
    · simp
  have heval (i : I) (z : I → ℂ) : herm (w i) z = star (a i:ℂ) * z i := by
    change (∑ j, star (w i j)*z j) = _
    rw [sum_eq_single i]
    · simp [w]
    · intro b _ hb; simp [w,Ne.symm hb]
    · simp
  have h (z : I → ℂ) : productWeight w p z =
      (∏ i, (M i i).re ^ p i) * ∏ i, density (z i) * (‖z i‖^2)^(p i) := by
    simp only [productWeight,gauss,heval,norm_mul,norm_star,mul_pow,he,
      fun i => mul_rpow (z := p i) (diagonal_real ha i).1 (sq_nonneg ‖z i‖),prod_mul_distrib]
    ring
  rw [mixed_gram v w hv hw,mixedMass]
  simp_rw [h,integral_const_mul,integral_fintype_prod_volume_eq_prod
    (fun i : I => fun z => density z * (‖z‖^2)^(p i)),fun i => shifted_gamma (hp i),
    prod_mul_distrib]

theorem mixed_rank_one (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (hr : M.rank = 1) (p : I → ℝ) (hp : -1 < ∑ i, p i) :
    mixedMass v p = (∏ i, (M i i).re ^ p i) * Gamma (1+∑ i, p i) := by
  obtain ⟨w,hw⟩ := show ∃ w : I → Fin 1 → ℂ, ∀ i j, M i j = ∑ x, star (w i x) * w j x by
    have hh := minimal_gram (of_gram v hv)
    rwa [hr] at hh
  have he (i : I) : (M i i).re = ‖w i 0‖^2 := by simp [herm_diag w hw,radiusSq]
  have h : productWeight w p =ᵐ[volume] fun z =>
      (∏ i, (M i i).re ^ p i) * ∏ i, density (z i) * (‖z i‖^2)^(∑ j, p j) := by
    have hz := line_ae (fun _ : Fin 1 => (1:ℂ)) (by simp [herm,dotProduct])
    filter_upwards [hz] with z hz
    simp only [herm,dotProduct,Fintype.sum_unique,Pi.star_apply,star_one,one_mul,
      show (default : Fin 1) = 0 from rfl] at hz
    simp only [productWeight,gauss,herm,dotProduct,Fintype.sum_unique,Pi.star_apply,
      norm_mul,norm_star,mul_pow,he,Real.mul_rpow (sq_nonneg _) (sq_nonneg _),
      prod_mul_distrib,Fintype.prod_unique,show (default : Fin 1) = 0 from rfl]
    rw [Real.rpow_sum_of_pos (by positivity : 0 < ‖z 0‖^2)]
    ring
  rw [mixed_gram v w hv hw,mixedMass,integral_congr_ae h,integral_const_mul,
    integral_fintype_prod_volume_eq_prod
      (fun _ : Fin 1 => fun z => density z * (‖z‖^2)^(∑ j, p j)),
    shifted_gamma hp]
  simp only [Fintype.prod_unique]

end PateAllOrders.Fock

end
