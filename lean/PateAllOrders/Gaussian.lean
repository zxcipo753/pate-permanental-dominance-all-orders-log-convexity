module

public import PateAllOrders.FockSpace

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open MeasureTheory Finset
open scoped Classical ComplexOrder Real

def density (z : ℂ) : ℝ := Real.exp (-(‖z‖^2)) / π

def mixed (a b : ℕ) (z : ℂ) : ℂ := (density z : ℂ) * z^a * star (z^b)

theorem radial_integral (n : ℕ) :
    ∫ z : ℂ, ‖z‖^n * density z = Real.Gamma (((n : ℝ)+2)/2) := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := n)
    (by norm_num) (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  simp only [density, ← mul_div_assoc, integral_div, h]
  field_simp

theorem mixed_integrable (a b : ℕ) : Integrable (mixed a b) := by
  have hc : Continuous (mixed a b) := by unfold mixed density; fun_prop
  apply (integrable_norm_iff hc.aestronglyMeasurable).mp
  have he : (fun z => ‖mixed a b z‖) = fun z => ‖z‖^(a+b) * density z := by
    funext z
    have hd : 0 ≤ density z := by unfold density; positivity
    rw [mixed, norm_mul, norm_mul, norm_star, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hd, pow_add]
    ring
  rw [he]
  apply Integrable.of_integral_ne_zero
  rw [radial_integral]
  exact (Real.Gamma_pos_of_pos (by positivity)).ne'

theorem diagonal_integral (a : ℕ) : ∫ z, mixed a a z = (a.factorial : ℂ) := by
  have he : mixed a a = fun z => ((‖z‖^(2*a) * density z : ℝ) : ℂ) := by
    funext z
    rw [mixed, mul_assoc, mul_comm (z^a), norm_square, norm_pow, ← pow_mul,
      Nat.mul_comm a 2, Complex.ofReal_mul, mul_comm]
  rw [he, integral_complex_ofReal, radial_integral,
    show (((↑(2*a) : ℝ)+2)/2) = (a : ℝ)+1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Complex.ofReal_natCast]

theorem off_diagonal_integral {a b : ℕ} (hab : a ≠ b) : ∫ z, mixed a b z = 0 := by
  let n := a+b+1
  have hn : n ≠ 0 := Nat.succ_ne_zero _
  let ζ := Complex.exp (2 * π * Complex.I / n)
  have hz : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn
  have hζ := hz.norm'_eq_one hn
  let u : Circle := ⟨ζ, mem_sphere_zero_iff_norm.mpr hζ⟩
  let c := ζ^a * star (ζ^b)
  have hc : c ≠ 1 := by
    intro e
    have hh : star (ζ^b) * ζ^b = 1 := by rw [norm_square, norm_pow, hζ]; simp
    apply hab
    apply hz.pow_inj (by unfold n; omega) (by unfold n; omega)
    calc
      ζ^a = c * ζ^b := by unfold c; rw [mul_assoc, hh, mul_one]
      _ = ζ^b := by rw [e, one_mul]
  have shift (z : ℂ) : mixed a b (rotation u z) = c * mixed a b z := by
    change mixed a b (ζ*z) = _
    unfold mixed density c
    rw [norm_mul, hζ, one_mul, mul_pow, mul_pow, star_mul]
    ring
  have h := (rotation u).measurePreserving.integral_comp
    (rotation u).toHomeomorph.measurableEmbedding (mixed a b)
  simp_rw [shift, integral_const_mul] at h
  exact (mul_eq_zero.mp (show (c-1) * (∫ z, mixed a b z) = 0 by
    rw [sub_mul, one_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hc)

variable {D I : Type} [Fintype D]

def gauss (z : D → ℂ) : ℝ := ∏ j, density (z j)
def radiusSq (z : D → ℂ) : ℝ := ∑ j, ‖z j‖^2
def mon (a : D → ℕ) (z : D → ℂ) : ℂ := ∏ j, (z j)^(a j)
def kernel (a b : D → ℕ) (z : D → ℂ) : ℂ := ∏ j, mixed (a j) (b j) (z j)

theorem kernel_eval (a b : D → ℕ) (z : D → ℂ) :
    kernel a b z = (gauss z : ℂ) * mon a z * star (mon b z) := by
  simp only [kernel, mixed, prod_mul_distrib, gauss, mon, Complex.ofReal_prod, star_prod]

theorem kernel_integrable (a b : D → ℕ) : Integrable (kernel a b) :=
  Integrable.fintype_prod (μ := fun _ : D => (volume : Measure ℂ))
    (f := fun j => mixed (a j) (b j)) (fun _ => mixed_integrable _ _)

theorem kernel_integral (a b : D → ℕ) :
    ∫ z, kernel a b z = if a = b then (weight a : ℂ) else 0 := by
  unfold kernel
  rw [integral_fintype_prod_volume_eq_prod (fun j => mixed (a j) (b j))]
  by_cases h : a = b
  · subst b
    simp only [diagonal_integral, weight, Nat.cast_prod, ↓reduceIte]
  rw [ite_eq_right h]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ j) (off_diagonal_integral hj)

theorem diagonal_kernel (a : D → ℕ) (z : D → ℂ) :
    (kernel a a z).re = gauss z * ∏ j, (‖z j‖^2)^(a j) := by
  rw [kernel_eval, mul_assoc, mul_comm (mon a z), norm_square, real_mul_re, Complex.ofReal_re,
    mon, norm_prod, ← prod_pow]
  exact congrArg (gauss z * ·) (prod_congr rfl fun j _ => by
    rw [norm_pow, ← pow_mul, ← pow_mul, Nat.mul_comm])

variable [Fintype I] [DecidableEq I] [DecidableEq D]

def value (v : I → D → ℂ) (z : D → ℂ) : ℂ := ∏ i, ∑ j, star (v i j) * z j

omit [DecidableEq I] in
theorem mon_word (a : I → D) (z : D → ℂ) :
    mon (multiplicity a) z = ∏ i, z (a i) := by
  simpa only [prod_const, card_univ, mon, multiplicity] using Fintype.prod_fiberwise' a z

theorem value_expansion (v : I → D → ℂ) (z : D → ℂ) :
    value v z = ∑ a : I → D, star (word v a) * mon (multiplicity a) z := by
  rw [value, Fintype.prod_sum]
  exact sum_congr rfl fun _ _ => by rw [prod_mul_distrib, mon_word, word, star_prod]

def gaussianTerm (v : I → D → ℂ) (a b : I → D) (z : D → ℂ) :=
  star (word v a) * word v b * kernel (multiplicity a) (multiplicity b) z

theorem density_expansion (v : I → D → ℂ) (z : D → ℂ) :
    ((gauss z * ‖value v z‖^2 : ℝ) : ℂ) =
    ∑ a : I → D, ∑ b : I → D, gaussianTerm v a b z := by
  rw [Complex.ofReal_mul, ← norm_square, mul_comm (star _), value_expansion, star_sum,
    sum_mul, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro b _
  rw [gaussianTerm, kernel_eval, star_mul, star_star]
  ring

theorem gaussian_identity {A : Matrix I I ℂ} (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) :
    ∫ z, gauss z * ‖value v z‖^2 = P A := by
  have hi (a b : I → D) : Integrable (gaussianTerm v a b) :=
    (kernel_integrable _ _).const_mul _
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, P_cast (of_gram v hv), word_permanent v hv]
  simp_rw [density_expansion]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hi a b))]
  apply sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => hi a b)]
  apply sum_congr rfl
  intro b _
  unfold gaussianTerm
  rw [integral_const_mul, kernel_integral, count_pairs, Nat.cast_ite, Nat.cast_zero, mul_comm]

end PateAllOrders.Fock

end
