module

public import PateAllOrders.MatrixBounds

@[expose] public section

noncomputable section

namespace PateAllOrders.Resolvent

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Matrix PateAllOrders.Tilt
open scoped Matrix ComplexOrder ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (A : Matrix I E ℂ) {a : ℝ}

theorem tangent {x t : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    kernel a x ≤ (a*t^2+x)/(1+a*t)^2 := by
  rw [kernel,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (x-t))]

theorem harmonic (ha : 0 < a) (i : I) {u : ℝ} (hu : 0 < u)
    (hm : ((A * Aᴴ) i i).re = u⁻¹) :
    d A a i ≤ 1/(u+a) := by
  let F := decompose A
  have he := F.first_moment (axis i)
  rw [column,axis_herm] at he
  have ht : ∑ j, F.weight (axis i) j * F.L j = u⁻¹ := by
    rw [he,Complex.ofReal_re] at hm
    exact hm
  rw [F.d_eq ha]
  calc
    _ ≤ ∑ j, F.weight (axis i) j * ((a*(u⁻¹)^2+F.L j)/(1+a*u⁻¹)^2) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (tangent ha (F.nn j) (by positivity)) (sq_nonneg _)
    _ = 1/(u+a) := by
      simp only [← mul_div_assoc,mul_add,← sum_div,sum_add_distrib]
      rw [ht,← sum_mul,F.parseval,radius_basis]
      field_simp
      ring

theorem trace_bound (a : ℝ) :
    2*|traceTerm A a| ≤ radiusSq (h A a) + ∑ i, d A a i ^ 2 := by
  rw [traceTerm,radiusSq,← sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,Complex.sq_norm,Complex.normSq_apply]
  nlinarith [sq_abs (d A a i),sq_abs (h A a i).re,
    sq_nonneg (|d A a i| - |(h A a i).re|),sq_nonneg (h A a i).im]

theorem trace_uniform (ha : 0 < a) : |traceTerm A a| ≤ Fintype.card I / a^2 := by
  have hd : (∑ i, d A a i ^ 2) ≤ Fintype.card I / a^2 := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      pow_le_pow_left₀ (diag_bound A ha i).1 (diag_bound A ha i).2 2
    simpa only [sum_const,card_univ,nsmul_eq_mul,div_pow,one_pow,mul_one_div] using hh
  linarith [h_bound A ha,trace_bound A a]

theorem trace_ineq (ha : 0 < a) {u : I → ℝ} (hu : ∀ i, 0 < u i)
    (hm : ∀ i, ((A * Aᴴ) i i).re = (u i)⁻¹) :
    2*traceTerm A a ≤ radiusSq (h A a) + ∑ i, 1/(u i+a)^2 := by
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2)).trans
    ((trace_bound A a).trans (add_le_add le_rfl (sum_le_sum fun i _ => ?_)))
  simpa only [div_pow,one_pow] using
    pow_le_pow_left₀ (diag_bound A ha i).1 (harmonic A ha i (hu i) (hm i)) 2

end PateAllOrders.Resolvent

end
