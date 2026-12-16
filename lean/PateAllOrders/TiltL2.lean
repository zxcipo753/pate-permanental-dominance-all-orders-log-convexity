module

public import PateAllOrders.TiltModel

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) [Nonempty I]

theorem mass_pos : 0 < mixedMass P.v P.p :=
  mixed_pos P.v P.gram P.pd P.p (fun i => (P.pos i).le)

omit [Nonempty I] in
theorem mass : (∫ _z, (1:ℝ) ∂P.μ) = mixedMass P.v P.p := by
  simp only [P.integral,smul_eq_mul,mul_one,w,mixedMass]

theorem int_u_inv (i : I) : Integrable (fun z => (P.u i z)⁻¹) P.μ := by
  rw [P.integrable]
  simpa only [smul_eq_mul,u_eq,w,div_eq_mul_inv,inverseDensity] using!
    (inverse_identity P.v P.gram P.pd P.p P.pos i).1

theorem L2_A (i : I) : MemLp (P.A i) 2 P.μ := by
  apply (memLp_two_iff_integrable_sq_norm (by
    apply Measurable.aestronglyMeasurable
    unfold A X herm dotProduct
    fun_prop)).mpr
  simpa only [A,norm_inv,Complex.norm_conj,inv_pow,u] using! P.int_u_inv i

theorem L2_inv (i : I) : MemLp (fun z => (P.X i z)⁻¹) 2 P.μ := by
  refine (P.L2_A i).mono (by
    apply Measurable.aestronglyMeasurable
    unfold X herm dotProduct
    fun_prop) (Eventually.of_forall fun z => ?_)
  simp [A]

theorem radius_int [Nonempty E] (k : ℕ) : Integrable (fun z => radiusSq z^k) P.μ := by
  let q (i : I) := P.p i * 2
  have hi := product_integrable P.v P.gram P.pd q (fun i => mul_nonneg (P.pos i).le (by norm_num))
  rw [P.integrable]
  refine (hi.add (radius_moment (D := E) (k*2)).1).mono'
    ((P.w_cont.smul (by unfold radiusSq; fun_prop :
      Continuous (fun z : E → ℂ => radiusSq z ^ k))).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun z => ?_
  let a (i : I) := (‖herm (P.v i) z‖^2)^(P.p i)
  have he : productWeight P.v q z = gauss z * (∏ i, a i)^2 := by
    rw [productWeight,← prod_pow]
    congr 1
    exact prod_congr rfl fun i _ => by simp only [q,a,Real.rpow_mul (sq_nonneg _),Real.rpow_two]
  rw [smul_eq_mul,Real.norm_of_nonneg (mul_nonneg (P.w_nn z)
    (pow_nonneg (show 0 ≤ radiusSq z by unfold radiusSq; positivity) k)),Pi.add_apply,he,pow_mul]
  change gauss z * (∏ i, a i) * radiusSq z ^ k ≤ _
  rw [mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (by
    linarith [sq_nonneg ((∏ i, a i)-radiusSq z^k),sq_nonneg (∏ i, a i),sq_nonneg (radiusSq z^k)]) (gauss_nonneg z)

theorem L2_coord [Nonempty E] (j : E) : MemLp (fun z => z j) 2 P.μ := by
  apply (memLp_two_iff_integrable_sq_norm (by apply Measurable.aestronglyMeasurable; fun_prop)).mpr
  refine (P.radius_int 1).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),pow_one]
  exact single_le_sum (f := fun k => ‖z k‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)

theorem L2_line [Nonempty E] (h : E → ℂ) : MemLp (herm h) 2 P.μ :=
  memLp_finsetSum univ (fun j _ => (P.L2_coord j).const_mul (star (h j)))

theorem L2_X [Nonempty E] (i : I) : MemLp (P.X i) 2 P.μ := P.L2_line (P.n i)

theorem L2_u (i : I) : MemLp (P.u i) 2 P.μ := by
  let q (j : I) := if j = i then P.p j+2 else P.p j
  have hi := product_integrable P.v P.gram P.pd q (fun j => by
    unfold q
    split <;> linarith [P.pos j])
  apply (memLp_two_iff_integrable_sq (by apply Measurable.aestronglyMeasurable; unfold u X herm dotProduct; fun_prop) ).mpr
  rw [P.integrable]
  refine (hi.div_const ((P.M i i).re^2)).congr ?_
  filter_upwards [P.full] with z hz
  simp only [smul_eq_mul,P.u_eq,w,productWeight,div_pow]
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ (fun j =>
    (‖herm (P.v j) z‖^2)^(P.p j)) (mem_univ i)]
  have he : (∏ j ∈ univ.erase i, (‖herm (P.v j) z‖^2)^q j) =
      ∏ j ∈ univ.erase i, (‖herm (P.v j) z‖^2)^(P.p j) :=
    prod_congr rfl fun j hj => by simp [q,(mem_erase.mp hj).1]
  rw [he,show q i = P.p i+2 by simp [q],
    Real.rpow_add (by have := hz i; positivity : 0 < ‖herm (P.v i) z‖^2),Real.rpow_two]
  ring

end PateAllOrders.Tilt.Model

end
