module

public import PateAllOrders.MixedIntegral

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open Real

variable {I E : Type} [Fintype E] [Fintype I] [DecidableEq I] {M : Matrix I I ℂ}

theorem shift_prod (p : I → ℝ) (i : I) (X : I → ℝ) (hi : X i ≠ 0) :
    (∏ j, X j ^ shift p i j) = (∏ j, X j ^ p j) / X i := by
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ (fun j => X j^p j) (mem_univ i)]
  have he : (∏ j ∈ univ.erase i, X j ^ shift p i j) = ∏ j ∈ univ.erase i, X j ^ p j := by
    apply prod_congr rfl
    intro j hj
    simp [shift,(mem_erase.mp hj).1]
  rw [he,show shift p i i = p i-1 by simp [shift],Real.rpow_sub_one hi,mul_div_assoc]

theorem shift_sum (p : I → ℝ) (i : I) : ∑ j, shift p i j = (∑ j, p j)-1 := by
  have he : shift p i = fun j => p j - if j = i then 1 else 0 := by
    funext j
    by_cases h : j = i <;> simp [shift,h]
  simp [he,sum_sub_distrib]

theorem shift_gamma (p : I → ℝ) (i : I) (hi : 0 < p i) :
    (∏ j, Gamma (1+shift p i j)) = (∏ j, Gamma (1+p j))/p i := by
  rw [← prod_erase_mul _ _ (mem_univ i),
    ← prod_erase_mul _ (fun j => Gamma (1+p j)) (mem_univ i)]
  have he : (∏ j ∈ univ.erase i, Gamma (1+shift p i j)) =
      ∏ j ∈ univ.erase i, Gamma (1+p j) := by
    exact prod_congr rfl fun j hj => by simp [shift,(mem_erase.mp hj).1]
  rw [he,show 1+shift p i i = p i by simp [shift],add_comm 1 (p i),Gamma_add_one hi.ne']
  field_simp

def inverseDensity (M : Matrix I I ℂ) (v : I → E → ℂ) (p : I → ℝ) (i : I) (z : E → ℂ) :=
  productWeight v p z / (‖herm (v i) z‖^2/(M i i).re)

def deficit (M : Matrix I I ℂ) (v : I → E → ℂ) (p : I → ℝ) (i : I) :=
  1-p i*((∫ z, inverseDensity M v p i z)/mixedMass v p)

variable [Nonempty I] (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (hd : PositiveDiag M) (p : I → ℝ) (hp : ∀ i, 0 < p i)

include hv hd hp

theorem inverse_identity (i : I) : Integrable (inverseDensity M v p i) ∧
    (∫ z, inverseDensity M v p i z) = (M i i).re * mixedMass v (shift p i) := by
  have he : inverseDensity M v p i =ᵐ[volume] fun z =>
      (M i i).re * productWeight v (shift p i) z := by
    filter_upwards [all_nonzero v hv hd] with z hz
    rw [inverseDensity,productWeight,productWeight,
      shift_prod p i (fun j => ‖herm (v j) z‖^2) (by exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hz i))),
      div_div_eq_mul_div]
    ring
  refine ⟨((shifted_integrable v hv hd p hp i).const_mul _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,mixedMass]

theorem deficit_diagonal (he : Diag M) (i : I) : deficit M v p i = 0 := by
  have hs (j : I) : -1 < shift p i j := by
    unfold shift
    split <;> linarith [hp j]
  have hz := mixed_pos v hv hd p (fun j => (hp j).le)
  have h : (M i i).re * mixedMass v (shift p i) = mixedMass v p / p i := by
    rw [mixed_diagonal v hv he _ hs,mixed_diagonal v hv he p (fun j => by linarith [hp j]),
      prod_mul_distrib,prod_mul_distrib,shift_gamma p i (hp i),
      shift_prod p i (fun j => (M j j).re) (hd i).ne']
    have hdi := hd i
    field_simp
  rw [deficit,(inverse_identity v hv hd p hp i).2,h]
  have hi := hp i
  field_simp
  ring

theorem deficit_rank_one (hr : M.rank = 1) (i : I) :
    deficit M v p i = 1-p i/(∑ j, p j) := by
  have hs : 0 < ∑ j, p j := sum_pos (fun j _ => hp j) univ_nonempty
  have hz := mixed_pos v hv hd p (fun j => (hp j).le)
  have he : (M i i).re * mixedMass v (shift p i) = mixedMass v p / (∑ j, p j) := by
    have hsp : -1 < ∑ j, shift p i j := by rw [shift_sum]; linarith
    rw [mixed_rank_one v hv hr _ hsp,mixed_rank_one v hv hr p (by linarith),
      shift_prod p i (fun j => (M j j).re) (hd i).ne',shift_sum,
      show 1+((∑ j, p j)-1) = ∑ j, p j by ring,add_comm 1,Real.Gamma_add_one hs.ne']
    have hi := hd i
    field_simp
  rw [deficit,(inverse_identity v hv hd p hp i).2,he]
  field_simp

omit hp in
theorem inverse_real (i : I) {s : ℝ} (hs : 0 < s) :
    Integrable (fun z => gauss z * ‖value v z‖^(2*s) / (‖herm (v i) z‖^2/(M i i).re)) := by
  have hi := (inverse_identity v hv hd (fun _ => s) (fun _ => hs) i).1
  unfold inverseDensity at hi
  simpa only [mixed_const] using hi

end PateAllOrders.Fock

end
