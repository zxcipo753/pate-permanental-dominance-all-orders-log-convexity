module

public import PateAllOrders.Moments

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open Real

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {A : Matrix I I ℂ}

theorem scalar_gamma {s : ℝ} (hs : 0 ≤ s) :
    (∫ z : ℂ, density z * (‖z‖^2)^s) = Gamma (1+s) := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2*s)
    (by norm_num) (by linarith)
  simp only [Real.rpow_two] at h
  have he (z : ℂ) : density z * (‖z‖^2)^s = ‖z‖^(2*s) * exp (-(‖z‖^2)) / π := by
    rw [rpow_mul (norm_nonneg _),rpow_two,density]
    ring
  simp_rw [he,integral_div,h,show (2*s+2)/2 = 1+s by ring]
  field_simp

omit [Fintype I] [DecidableEq I] in
theorem herm_diag (v : I → E → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    (i : I) : (A i i).re = radiusSq (v i) := by
  have h : A i i = herm (v i) (v i) := hv i i
  rw [h,herm_self,Complex.ofReal_re]

theorem orthogonal_moment (v : I → E → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    (hd : Diag A) {s : ℝ} (hs : 0 ≤ s) : normalized v s = P A ^ s := by
  have ha := of_gram v hv
  let a (i : I) := Real.sqrt (A i i).re
  let w (i j : I) : ℂ := if i = j then a i else 0
  have he (i : I) : ‖(a i:ℂ)‖^2 = (A i i).re := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (diagonal_real ha i).1]
  have hw (i j : I) : A i j = ∑ x, star (w i x) * w j x := by
    rw [sum_eq_single i]
    · by_cases h : i = j
      · subst j
        rw [show w i i = a i by simp [w],norm_square,he,(diagonal_real ha i).2]
      · simp [hd i j h,w,Ne.symm h]
    · intro b _ hb
      simp [w,Ne.symm hb]
    · simp
  have heval (i : I) (z : I → ℂ) : (∑ j, star (w i j)*z j) = star (a i:ℂ) * z i := by
    rw [sum_eq_single i]
    · simp [w]
    · intro b _ hb; simp [w,Ne.symm hb]
    · simp
  have heq (z : I → ℂ) : radialReal w 0 s z =
      (D A)^s * ∏ i, density (z i) * (‖z i‖^2)^s := by
    rw [radialReal,pow_zero,mul_one,gauss,value,norm_prod,← prod_pow]
    simp_rw [heval,norm_mul,norm_star,mul_pow,he]
    rw [prod_mul_distrib,mul_rpow (prod_nonneg fun i _ => (diagonal_real ha i).1)
      (prod_nonneg fun i _ => sq_nonneg _),prod_mul_distrib,
      Real.finsetProd_rpow _ _ (fun _ _ => sq_nonneg _)]
    unfold D
    ring
  rw [normalized_mass,mass_gram v w hv hw,mass,P_diag ha hd]
  simp_rw [heq,integral_const_mul,integral_fintype_prod_volume_eq_prod
    (fun _ : I => fun z => density z * (‖z‖^2)^s),scalar_gamma hs,prod_const,card_univ]
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (Gamma_pos_of_pos (by positivity)).ne')]

theorem rank_one_moment (v : I → E → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (hr : A.rank = 1)
    {s : ℝ} (hs : 0 ≤ s) :
    normalized v s = (D A)^s * Gamma (1+Fintype.card I*s) / Gamma (1+s)^Fintype.card I := by
  have hex := minimal_gram (of_gram v hv)
  rw [hr] at hex
  obtain ⟨w,hw⟩ := hex
  have h (z : Fin 1 → ℂ) : ‖value w z‖^2 = D A * (‖z 0‖^2)^Fintype.card I := by
    have he (i : I) : (A i i).re = ‖w i 0‖^2 := by simp [herm_diag w hw,radiusSq]
    simp [value,norm_prod,mul_pow,D,he,prod_mul_distrib,prod_pow,← pow_mul,Nat.mul_comm]
  have hn : 0 ≤ D A := prod_nonneg fun i _ => (diagonal_real (of_gram v hv) i).1
  have h1 (z : Fin 1 → ℂ) : radialReal w 0 s z =
      (D A)^s * ∏ i, density (z i) * (‖z i‖^2)^(Fintype.card I*s) := by
    rw [radialReal,pow_zero,mul_one,h,mul_rpow hn (by positivity),
      ← rpow_natCast_mul (sq_nonneg _)]
    simp [gauss,mul_left_comm]
  rw [normalized_mass,mass_gram v w hv hw,mass]
  simp_rw [h1,integral_const_mul,integral_fintype_prod_volume_eq_prod
    (fun _ : Fin 1 => fun z => density z * (‖z‖^2)^(Fintype.card I*s)),
    scalar_gamma (show 0 ≤ (Fintype.card I:ℝ)*s by positivity),Fintype.prod_unique]

end PateAllOrders.Fock

end
