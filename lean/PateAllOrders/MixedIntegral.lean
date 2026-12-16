module

public import PateAllOrders.MixedLaws

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open Real

variable {I E : Type} [Fintype E] {M : Matrix I I ℂ}

theorem single_integrable (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (hd : PositiveDiag M) (i : I) {s : ℝ} (hs : -1 < s) :
    Integrable (fun z => gauss z * (‖herm (v i) z‖^2)^s) := by
  let N : Matrix Unit Unit ℂ := fun _ _ => M i i
  let w := fun _ : Unit => v i
  have hw (j k : Unit) : N j k = ∑ x, star (w j x) * w k x := hv i i
  have he := mixed_diagonal w hw (fun j k h => (h (Subsingleton.elim _ _)).elim)
    (fun _ => s) (fun _ => hs)
  simp only [mixedMass,productWeight,Fintype.prod_unique,N,w] at he
  apply Integrable.of_integral_ne_zero
  rw [he]
  exact (mul_pos (rpow_pos_of_pos (hd i) _) (Gamma_pos_of_pos (by linarith))).ne'

variable [Fintype I]

theorem mixed_measurable (v : I → E → ℂ) (p : I → ℝ) :
    Measurable (productWeight v p) := by
  unfold productWeight herm dotProduct gauss density
  fun_prop

theorem mixed_continuous (v : I → E → ℂ) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) :
    Continuous (productWeight v p) := by
  have hg : Continuous (gauss (D := E)) := by unfold gauss density; fun_prop
  refine hg.mul (continuous_finsetProd _ fun i _ => ?_)
  exact (show Continuous (fun z => ‖herm (v i) z‖^2) by
    unfold herm dotProduct; fun_prop).rpow_const (fun _ => Or.inr (hp i))

theorem mixed_nonneg (v : I → E → ℂ) (p : I → ℝ) (z : E → ℂ) :
    0 ≤ productWeight v p z :=
  mul_nonneg (gauss_nonneg _) (prod_nonneg fun _ _ => rpow_nonneg (sq_nonneg _) _)

theorem all_nonzero (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (hd : PositiveDiag M) : ∀ᵐ z ∂volume, ∀ i, herm (v i) z ≠ 0 :=
  ae_all_iff.mpr fun i => line_ae (v i)
    (show herm (v i) (v i) ≠ 0 from fun h => nonzero_diag hd i ((hv i i).trans h))

variable [Nonempty I]

theorem product_integrable (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (hd : PositiveDiag M) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) :
    Integrable (productWeight v p) := by
  let f (i : I) (z : E → ℂ) := gauss z * (‖herm (v i) z‖^2)^(∑ j, p j)
  have hi (i : I) (_ : i ∈ univ) : Integrable (f i) :=
    single_integrable v hv hd i (lt_of_lt_of_le (by norm_num) (sum_nonneg fun j _ => hp j))
  apply (integrable_finsetSum _ hi).mono' (mixed_measurable v p).aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  obtain ⟨i,hi',hm⟩ := exists_max_image univ (fun j => ‖herm (v j) z‖^2) univ_nonempty
  rw [Real.norm_of_nonneg (mixed_nonneg v p z)]
  change productWeight v p z ≤ ∑ j, f j z
  refine le_trans ?_ (single_le_sum (f := fun j => f j z)
    (fun j _ => mul_nonneg (gauss_nonneg _) (rpow_nonneg (sq_nonneg _) _)) hi')
  apply mul_le_mul_of_nonneg_left _ (gauss_nonneg _)
  rw [Real.rpow_sum_of_nonneg (sq_nonneg _) (fun j _ => hp j)]
  exact prod_le_prod₀ (fun j _ => rpow_nonneg (sq_nonneg _) _)
    (fun j hj => rpow_le_rpow (sq_nonneg _) (hm j hj) (hp j))

theorem mixed_pos (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (hd : PositiveDiag M) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) : 0 < mixedMass v p := by
  obtain ⟨z,hz⟩ := (all_nonzero v hv hd).exists
  apply integral_pos_of_integrable_nonneg_nonzero (x := z) (mixed_continuous v p hp)
    (product_integrable v hv hd p hp) (mixed_nonneg v p)
  have hg : 0 < gauss z := prod_pos fun _ _ => div_pos (exp_pos _) Real.pi_pos
  exact (mul_pos hg (prod_pos fun i _ => rpow_pos_of_pos
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hz i))) _)).ne'

theorem conjugate_shift {s : ℝ} (hs : 0 < s) :
    ∃ p q : ℝ, p.HolderConjugate q ∧ -1 < (s-1)*p := by
  refine ⟨1+s, (1+s)/s, ⟨?_,by positivity,by positivity⟩,?_⟩
  · field_simp
  · nlinarith [sq_pos_of_pos hs]

variable [DecidableEq I]

def shift (p : I → ℝ) (i j : I) := if j = i then p j-1 else p j

theorem shifted_integrable (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (hd : PositiveDiag M) (p : I → ℝ) (hp : ∀ i, 0 < p i) (i : I) :
    Integrable (productWeight v (shift p i)) := by
  obtain ⟨a,b,hab,ha⟩ := conjugate_shift (hp i)
  let r (j : I) := if j = i then 0 else p j
  let q (j : I) := r j*b
  have hq (j : I) : 0 ≤ q j :=
    mul_nonneg (by unfold r; split; exact le_rfl; exact (hp _).le) hab.right_pos.le
  apply (((single_integrable v hv hd i ha).div_const a).add
    ((product_integrable v hv hd q hq).div_const b)).mono'
    (mixed_measurable v _).aestronglyMeasurable
  filter_upwards [all_nonzero v hv hd] with z hz
  rw [Real.norm_of_nonneg (mixed_nonneg v _ z)]
  let X (j : I) := ‖herm (v j) z‖^2
  have hx (j : I) : 0 < X j := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hz j))
  have he : (∏ j, X j ^ shift p i j) = X i ^ (p i-1) * ∏ j, X j^r j := by
    rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ (fun j => X j^r j) (mem_univ i)]
    simp only [shift,r,ite_true,rpow_zero,mul_one]
    rw [mul_comm]
    congr 1
    apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  have hj := Real.young_inequality_of_nonneg (rpow_nonneg (hx i).le (p i-1))
    (show 0 ≤ ∏ j, X j^r j from prod_nonneg fun j _ => rpow_nonneg (hx j).le _) hab
  rw [← Real.rpow_mul (hx i).le,← Real.finsetProd_rpow univ (fun j => X j^r j)
    (fun j _ => rpow_nonneg (hx j).le _)] at hj
  simp_rw [fun j => (Real.rpow_mul (hx j).le (r j) b).symm] at hj
  change gauss z * (∏ j, X j ^ shift p i j) ≤
    gauss z * X i ^ ((p i-1)*a)/a + gauss z * (∏ j, X j^q j)/b
  rw [he, mul_div_assoc,mul_div_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left hj (gauss_nonneg _)

end PateAllOrders.Fock

end
