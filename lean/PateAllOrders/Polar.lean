module

public import PateAllOrders.Moments

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open Set (Ioi)
open Metric (sphere)

variable {I E : Type} [Fintype I] [Fintype E]

abbrev BallSpace (E : Type) [Fintype E] := EuclideanSpace ℂ E

abbrev Dir (E : Type) [Fintype E] := sphere (0 : BallSpace E) 1

def eucl (E : Type) [Fintype E] : (E → ℂ) ≃L[ℝ] BallSpace E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : E => ℂ)).symm

def planar (E : Type) [Fintype E] : Measure (BallSpace E) := volume.map (eucl E)

instance (E : Type) [Fintype E] : (planar E).IsAddHaarMeasure :=
  (eucl E).isAddHaarMeasure_map _

def area (E : Type) [Fintype E] := (planar E).toSphere

def angular (v : I → E → ℂ) (k : ℕ) (x : Dir E) := (‖value v x.val.ofLp‖^2)^k

def average (v : I → E → ℂ) (k : ℕ) : ℝ :=
  (∫ x, angular v k x ∂area E) / (area E).real Set.univ

theorem unit_radius (x : Dir E) : radiusSq x.val.ofLp = 1 := by
  rw [radiusSq,← EuclideanSpace.norm_sq_eq,mem_sphere_zero_iff_norm.mp x.property,one_pow]

theorem scaled_radius (x : Dir E) (r : ℝ) :
    radiusSq (r • x.val).ofLp = r^2 := by
  rw [radiusSq,← EuclideanSpace.norm_sq_eq,norm_smul,mem_sphere_zero_iff_norm.mp x.property,
    mul_one,Real.norm_eq_abs,sq_abs]

variable [Nonempty E]

theorem area_pos (E : Type) [Fintype E] [Nonempty E] : 0 < (area E).real Set.univ := by
  unfold area
  exact ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp
    ((planar E).toSphere_ne_zero)) (measure_ne_top _ _)

theorem polar_separate (f : (E → ℂ) → ℝ) (a : Dir E → ℝ) (b : ℝ → ℝ)
    (hs : ∀ (x : Dir E) (r : ℝ), f (r • x.val).ofLp = a x * b r) :
    (∫ z, f z) = (∫ x, a x ∂area E) *
      ∫ r : Ioi (0 : ℝ), b r ∂Measure.volumeIoiPow (Module.finrank ℝ (BallSpace E) - 1) := by
  let μ := planar E
  let g (z : BallSpace E) := f z.ofLp
  have he : (∫ z, f z) = ∫ z, g z ∂μ :=
    ((eucl E).toHomeomorph.measurableEmbedding.integral_map (μ := volume) g).symm
  rw [he,← restrict_compl_singleton (μ := μ) 0,
    ← integral_subtype_comap (measurableSet_singleton _).compl g]
  let e := homeomorphUnitSphereProd (BallSpace E)
  let p (x : Dir E × Ioi (0:ℝ)) := a x.1 * b x.2
  have hm := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
    e.measurableEmbedding p
  have hx (y : ({0}ᶜ : Set (BallSpace E))) : p (e y) = g y.val := by
    calc
      p (e y) = g (e.symm (e y)).val := (hs (e y).1 (e y).2).symm
      _ = _ := by rw [e.symm_apply_apply]
  refine (integral_congr_ae (Eventually.of_forall fun y => (hx y).symm)).trans ?_
  exact hm.trans (integral_prod_mul a (fun r : Ioi (0:ℝ) => b r))

theorem polar_moment [DecidableEq I] {A : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (k : ℕ) :
    Q A k = radialFactor (Fintype.card I) (Fintype.card E) k * average v k := by
  let n := k * Fintype.card I
  let b (r : ℝ) := Real.exp (-(r^2)) / π^Fintype.card E * (r^2)^n
  have h1 := polar_separate (fun z => gauss z * (‖value v z‖^2)^k) (angular v k) b
    (by
      intro x r
      have hex : (r • x.val).ofLp = fun j => (r:ℂ) * x.val.ofLp j := by
        funext j
        exact Complex.real_smul
      rw [gauss_radius,scaled_radius,hex,homogeneous, mul_pow,← pow_mul,
        Nat.mul_comm (Fintype.card I) k]
      unfold angular b n
      ring)
  have h2 := polar_separate (E := E) (fun z => gauss z * radiusSq z ^ n)
    (fun _ => 1) b (by intro x r; rw [gauss_radius,scaled_radius,one_mul])
  have he : (∫ z, gauss z * (‖value v z‖^2)^k) = F A k := by
    simpa only [radialProduct,pow_zero,mul_one,Nat.ascFactorial_zero,Nat.cast_one,one_mul]
      using radial_product_integral v hv k 0
  rw [he] at h1
  rw [(radius_moment n).2, integral_const,smul_eq_mul,mul_one] at h2
  have hp := area_pos E
  rw [Q,radialFactor,average,h1,show k*Fintype.card I = n from rfl,h2]
  field_simp

theorem angular_limit [DecidableEq I] [Nonempty I] {A : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) :
    Tendsto (fun k : ℕ => average v k ^ (k⁻¹ : ℝ)) atTop (𝓝 (U v)) := by
  have h := (moment_limit v hv).div
    (radialFactor_root (m := Fintype.card I) (d := Fintype.card E)
      Fintype.card_pos Fintype.card_pos) (by positivity)
  rw [R,mul_div_cancel_left₀ _ (by positivity)] at h
  refine h.congr fun k => ?_
  have hp := radialFactor_pos (Fintype.card I) (d := Fintype.card E) Fintype.card_pos k
  simp only [Pi.div_apply]
  rw [← Real.div_rpow (Q_nonneg (of_gram v hv) k) hp.le,polar_moment v hv,
    mul_div_cancel_left₀ _ hp.ne']

end PateAllOrders.Fock

end
