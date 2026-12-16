module

public import PateAllOrders.RealScaling

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Matrix

variable {I D : Type} [Fintype D]

def herm (x y : D → ℂ) := star x ⬝ᵥ y

theorem herm_star (x y : D → ℂ) : star (herm x y) = herm y x :=
  (Matrix.star_dotProduct y x).symm

theorem herm_sub (x y z : D → ℂ) : herm (x-y) z = herm x z - herm y z := by
  unfold herm
  rw [star_sub, sub_dotProduct]

theorem herm_self (z : D → ℂ) : herm z z = (radiusSq z : ℂ) := by
  simp only [herm, dotProduct, Pi.star_apply, norm_square, radiusSq, Complex.ofReal_sum]

theorem herm_smul_left (a : ℂ) (x y : D → ℂ) :
    herm (a • x) y = star a * herm x y := by
  unfold herm
  rw [star_smul, smul_dotProduct, smul_eq_mul]

theorem herm_smul_right (a : ℂ) (x y : D → ℂ) :
    herm x (a • y) = a * herm x y := by
  unfold herm
  rw [dotProduct_smul, smul_eq_mul]

theorem herm_sub_right (x y z : D → ℂ) : herm x (y-z) = herm x y - herm x z :=
  dotProduct_sub _ _ _

def reflectAlong (u : D → ℂ) (c : ℂ) : (D → ℂ) →ₗ[ℂ] (D → ℂ) where
  toFun x := x - (herm u x / c) • u
  map_add' x y := by
    simp only [herm, dotProduct_add, add_div, add_smul]
    abel
  map_smul' a x := by
    change a • x - (herm u (a • x) / c) • u = a • (x - (herm u x / c) • u)
    rw [herm_smul_right, mul_div_assoc, mul_smul, smul_sub]

theorem reflectAlong_inner (u : D → ℂ) {c : ℂ} (hc : c ≠ 0) (h : herm u u = c + star c)
    (x y : D → ℂ) : herm (reflectAlong u c x) (reflectAlong u c y) = herm x y := by
  change herm (x - (herm u x / c) • u) (y - (herm u y / c) • u) = _
  rw [herm_sub, herm_smul_left, herm_sub_right, herm_sub_right, herm_smul_right,
    herm_smul_right, h, star_div₀, herm_star]
  have hs := star_ne_zero.mpr hc
  field_simp
  ring

/-- The complex reflection carries a prescribed vector to another of equal
length and fixes every vector with equal inner products against the two. -/
theorem align_pair (x y : D → ℂ) (h : herm x x = herm y y) :
    ∃ T : (D → ℂ) →ₗ[ℂ] (D → ℂ), T x = y ∧
      (∀ z w, herm (T z) (T w) = herm z w) ∧ (∀ z, herm x z = herm y z → T z = z) := by
  by_cases he : x = y
  · exact ⟨LinearMap.id,he,fun _ _ => rfl,fun _ _ => rfl⟩
  let u := x-y
  let c := herm u x
  have hu : herm u u = c + star c := by
    unfold c u
    rw [herm_sub_right, herm_sub, herm_sub, star_sub, herm_star, herm_star, h]
    ring
  have hc : c ≠ 0 := by
    intro e
    rw [e,star_zero,add_zero] at hu
    exact he (sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hu))
  refine ⟨reflectAlong u c,?_, reflectAlong_inner u hc hu,?_⟩
  · change x - (c/c) • (x-y) = y
    rw [div_self hc, one_smul, sub_sub_cancel]
  · intro z hz
    change z - (herm (x-y) z / c) • u = z
    rw [herm_sub, hz, sub_self, zero_div, zero_smul, sub_zero]

variable [Fintype I]

theorem align_gram (v w : I → D → ℂ)
    (hv : ∀ i j, herm (v i) (v j) = herm (w i) (w j)) :
    ∃ T : (D → ℂ) →ₗ[ℂ] (D → ℂ), (∀ z t, herm (T z) (T t) = herm z t) ∧
      ∀ i, T (v i) = w i := by
  have h (s : Finset I) : ∃ T : (D → ℂ) →ₗ[ℂ] (D → ℂ),
      (∀ z t, herm (T z) (T t) = herm z t) ∧ ∀ i ∈ s, T (v i) = w i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨LinearMap.id,fun _ _ => rfl,fun _ hi => (notMem_empty _ hi).elim⟩
    | @insert i s _ ih =>
      obtain ⟨T,hT,hs⟩ := ih
      obtain ⟨U,hU,hu,hfix⟩ := align_pair (T (v i)) (w i) ((hT _ _).trans (hv _ _))
      refine ⟨U.comp T,fun z t => (hu _ _).trans (hT z t),?_⟩
      intro j hj
      rw [LinearMap.comp_apply]
      rcases mem_insert.mp hj with rfl | hj'
      · exact hU
      rw [hs j hj']
      apply hfix
      rw [← hs j hj',hT,hs j hj',hv]
  obtain ⟨T,hT,hu⟩ := h univ
  exact ⟨T,hT,fun i => hu i (mem_univ _)⟩

theorem gauss_total (D : Type) [Fintype D] : (∫ z : D → ℂ, gauss z) = 1 := by
  simpa only [pow_zero, mul_one, Nat.ascFactorial_zero, Nat.cast_one] using
    (radius_moment (D := D) 0).2

theorem herm_integral (T : (D → ℂ) →ₗ[ℂ] (D → ℂ))
    (hT : ∀ z t, herm (T z) (T t) = herm z t) (f : (D → ℂ) → ℝ) :
    (∫ z, f (T z)) = ∫ z, f z := by
  let L := T.restrictScalars ℝ
  have hinj : Function.Injective L := by
    intro z w h
    have he : T (z-w) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
    have h0 : herm (z-w) (z-w) = 0 := by
      rw [← hT, he, herm, dotProduct_zero]
    exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp h0)
  have hn : LinearMap.det L ≠ 0 := by
    intro h
    exact (LinearMap.range_lt_top_of_det_eq_zero h).ne
      (LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective hinj))
  let e := (L.equivOfDetNeZero hn).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let c := ENNReal.ofReal |(LinearMap.det L)⁻¹|
  have scale (g : (D → ℂ) → ℝ) : (∫ z, g (T z)) = c.toReal * ∫ z, g z := by
    have h : Measure.map e volume = c • volume :=
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn
    change (∫ z, g (e z)) = _
    rw [← integral_map_equiv e, h, integral_smul_measure, smul_eq_mul]
  have hg (z : D → ℂ) : gauss (T z) = gauss z := by
    have hr := hT z z
    rw [herm_self, herm_self, Complex.ofReal_injective.eq_iff] at hr
    rw [gauss_radius, gauss_radius, hr]
  have hc := scale gauss
  simp only [hg, gauss_total, mul_one] at hc
  rw [scale, ← hc, one_mul]

theorem mass_isometry (v w : I → D → ℂ)
    (hv : ∀ i j, herm (v i) (v j) = herm (w i) (w j)) (t : ℝ) :
    mass v 0 t = mass w 0 t := by
  obtain ⟨T,hT,hw⟩ := align_gram v w hv
  rw [mass, mass, ← herm_integral T hT (radialReal w 0 t)]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  have hr := hT z z
  rw [herm_self, herm_self, Complex.ofReal_injective.eq_iff] at hr
  have he : value w (T z) = value v z := by
    change (∏ i, herm (w i) (T z)) = ∏ i, herm (v i) z
    exact prod_congr rfl fun i _ => by rw [← hw,hT]
  unfold radialReal
  dsimp only
  rw [gauss_radius, gauss_radius, he, hr]

end PateAllOrders.Fock

end
