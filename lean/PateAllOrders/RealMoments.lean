module

public import PateAllOrders.SphericalRatios

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter Real
open scoped Classical ComplexOrder

variable {I D : Type} [Fintype I] [Fintype D]

def radialReal (v : I → D → ℂ) (k : ℕ) (t : ℝ) (z : D → ℂ) :=
  gauss z * (‖value v z‖^2)^t * radiusSq z ^ k

def mass (v : I → D → ℂ) (k : ℕ) (t : ℝ) := ∫ z, radialReal v k t z

theorem radial_nonneg (v : I → D → ℂ) (k : ℕ) (t : ℝ) (z : D → ℂ) :
    0 ≤ radialReal v k t z :=
  mul_nonneg (mul_nonneg (gauss_nonneg _) (rpow_nonneg (sq_nonneg _) _))
    (pow_nonneg (by unfold radiusSq; positivity) _)

theorem radial_nat (v : I → D → ℂ) (k n : ℕ) :
    radialReal v k (n:ℝ) = radialProduct v n k := by
  funext z
  rw [radialReal, rpow_natCast, radialProduct]

theorem radial_continuous (v : I → D → ℂ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Continuous (radialReal v k x) := by
  have h : Continuous (fun z => ‖value v z‖^2) := by unfold value; fun_prop
  have hg : Continuous (gauss (D := D)) := by unfold gauss density; fun_prop
  have hr : Continuous (radiusSq (D := D)) := by unfold radiusSq; fun_prop
  exact (hg.mul (h.rpow_const (fun _ => Or.inr hx))).mul (hr.pow k)

theorem radial_interpolate (v : I → D → ℂ) (k : ℕ) {x y a b : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) (z : D → ℂ) :
    radialReal v k x z ^ a * radialReal v k y z ^ b = radialReal v k (a*x+b*y) z := by
  let r := gauss z * radiusSq z^k
  let u := ‖value v z‖^2
  have hr : 0 ≤ r := mul_nonneg (gauss_nonneg _) (pow_nonneg (by unfold radiusSq; positivity) _)
  have hu : 0 ≤ u := sq_nonneg _
  have he (t : ℝ) : radialReal v k t z = r * u^t := mul_right_comm _ _ _
  rw [he, he, he, mul_rpow hr (rpow_nonneg hu x), mul_rpow hr (rpow_nonneg hu y),
    mul_mul_mul_comm, ← rpow_add_of_nonneg hr ha hb, hab, rpow_one, ← rpow_mul hu,
    ← rpow_mul hu, ← rpow_add_of_nonneg hu (mul_nonneg hx ha) (mul_nonneg hy hb),
    mul_comm x a, mul_comm y b]

variable [DecidableEq I] [Nonempty D] {A : Matrix I I ℂ}

theorem radial_integrable (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag A)
    (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : Integrable (radialReal v k x) := by
  obtain ⟨n,hn⟩ := exists_nat_gt x
  have hi (j : ℕ) : Integrable (radialProduct v j k) :=
    Integrable.of_integral_ne_zero (positive_integral v hv hd j k).ne'
  apply ((hi 0).add (hi n)).mono' (radial_continuous v k hx).aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_of_nonneg (radial_nonneg v k x z)]
  change _ ≤ radialProduct v 0 k z + radialProduct v n k z
  rw [radialReal, radialProduct, radialProduct, pow_zero, ← add_mul, ← mul_add]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by unfold radiusSq; positivity) _)
  apply mul_le_mul_of_nonneg_left _ (gauss_nonneg z)
  rcases le_total (‖value v z‖^2) 1 with h | h
  · exact (rpow_le_one (sq_nonneg _) h hx).trans (le_add_of_nonneg_right (by positivity))
  · have hr := rpow_le_rpow_of_exponent_le h hn.le
    rw [rpow_natCast] at hr
    exact hr.trans (le_add_of_nonneg_left zero_le_one)

theorem mass_pos (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag A)
    (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < mass v k x := by
  have hn := positive_integral v hv hd 1 k
  obtain ⟨z,hz⟩ : ∃ z, radialProduct v 1 k z ≠ 0 := by
    by_contra! h
    rw [show radialProduct v 1 k = fun _ => 0 from funext h, integral_zero] at hn
    exact lt_irrefl _ hn
  apply integral_pos_of_integrable_nonneg_nonzero (x := z) (radial_continuous v k hx)
    (radial_integrable v hv hd k hx) (radial_nonneg v k x)
  rw [radialProduct, pow_one] at hz
  have h0 := left_ne_zero_of_mul hz
  have h1 := left_ne_zero_of_mul h0
  have h2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (right_ne_zero_of_mul h0))
  exact mul_ne_zero (mul_ne_zero h1 (rpow_pos_of_pos h2 x).ne') (right_ne_zero_of_mul hz)

theorem convex_mass (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag A) (k : ℕ) :
    ConvexOn ℝ (Set.Ici 0) (fun x => log (mass v k x)) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have hz : 0 ≤ a*x+b*y := by positivity
  have hp := mass_pos v hv hd k hx'
  have hq := mass_pos v hv hd k hy'
  have hr := mass_pos v hv hd k hz
  let f := radialReal v k
  let p := mass v k x
  let q := mass v k y
  have hp' : 0 < p := hp
  have hq' : 0 < q := hq
  have hi := ((radial_integrable v hv hd k hx').div_const p).const_mul a
  have hj := ((radial_integrable v hv hd k hy').div_const q).const_mul b
  have h : (∫ z, f (a*x+b*y) z / (p^a*q^b)) ≤ ∫ z, a*(f x z / p) + b*(f y z / q) := by
    apply integral_mono ((radial_integrable v hv hd k hz).div_const _) (hi.add hj)
    intro z
    have hu := geom_mean_le_arith_mean2_weighted ha hb
      (div_nonneg (radial_nonneg v k x z) hp'.le)
      (div_nonneg (radial_nonneg v k y z) hq'.le) hab
    rw [div_rpow (radial_nonneg _ _ _ _) hp'.le, div_rpow (radial_nonneg _ _ _ _) hq'.le,
      div_mul_div_comm, radial_interpolate v k hx' hy' ha hb hab] at hu
    exact hu
  rw [integral_div, integral_add hi hj, integral_const_mul, integral_const_mul,
    integral_div, integral_div] at h
  change mass v k (a*x+b*y) / (p^a*q^b) ≤ a*(p/p) + b*(q/q) at h
  rw [div_self hp'.ne', div_self hq'.ne', mul_one, mul_one, hab, div_le_one₀ (by positivity)] at h
  have he := log_le_log hr h
  rw [log_mul (by positivity) (by positivity), log_rpow hp', log_rpow hq'] at he
  exact he

end PateAllOrders.Fock

end
