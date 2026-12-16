module

public import PateAllOrders.MatrixPencil

@[expose] public section

noncomputable section

namespace PateAllOrders.Resolvent

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Matrix PateAllOrders.Tilt
open scoped Matrix ComplexOrder ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E]

def kernel (a x : ℝ) := x/(1+a*x)

theorem kernel_nn {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : 0 ≤ kernel a x := by
  unfold kernel
  positivity

theorem kernel_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : kernel a x ≤ 1/a := by
  rw [kernel,div_le_div_iff₀ (by positivity) ha]
  linarith

theorem kernel_deriv {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    HasDerivAt (fun t => kernel t x) (-(kernel a x)^2) a := by
  convert (hasDerivAt_const a x).div (((hasDerivAt_id' a).mul_const x).const_add 1)
    (by positivity) using 1
  · rfl
  unfold kernel
  rw [div_pow]
  ring

namespace Frame

variable [DecidableEq I] {A : Matrix I E ℂ} (F : Frame A) {a : ℝ}

theorem coord_inv (ha : 0 < a) (x : I → ℂ) (j : I) :
    F.coords ((T A a)⁻¹ *ᵥ x) j = F.coords x j / (1+a*F.L j : ℝ) := by
  have hl := F.nn j
  have he := congrFun (congrArg F.coords (T_cancel A ha x)) j
  rw [T_expand,show ∀ v w, F.coords (v+w) = F.coords v + F.coords w from
    fun _ _ => mulVec_add _ _ _,show ∀ (c : ℂ) v, F.coords (c • v) = c • F.coords v from
    fun _ _ => mulVec_smul _ _ _,F.action,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (by positivity : 1+a*F.L j ≠ 0)),
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,← he]
  ring

theorem resolve (ha : 0 < a) (x : I → ℂ) :
    H A a *ᵥ x = F.U *ᵥ fun j => (kernel a (F.L j) : ℂ) * F.coords x j := by
  rw [H,← mulVec_mulVec,← F.undo ((A * Aᴴ) *ᵥ _),F.action]
  congr 1
  funext j
  rw [F.coord_inv ha,kernel,Complex.ofReal_div]
  ring

theorem k_eq (ha : 0 < a) :
    k A a = ∑ j, F.weight 1 j * kernel a (F.L j) := by
  rw [k,h,F.resolve ha,F.quadratic,Complex.ofReal_re]

theorem diag_eq (ha : 0 < a) (i : I) :
    H A a i i = ((∑ j, F.weight (axis i) j * kernel a (F.L j) : ℝ) : ℂ) := by
  rw [← F.quadratic,← F.resolve ha,column,axis_herm]

theorem d_eq (ha : 0 < a) (i : I) :
    d A a i = ∑ j, F.weight (axis i) j * kernel a (F.L j) := by
  rw [d,F.diag_eq ha,Complex.ofReal_re]

theorem first_moment (x : I → ℂ) :
    herm x ((A * Aᴴ) *ᵥ x) = ((∑ j, F.weight x j * F.L j : ℝ) : ℂ) := by
  rw [← F.undo ((A * Aᴴ) *ᵥ x),F.action,F.quadratic]

theorem square_eq (ha : 0 < a) :
    radiusSq (h A a) = ∑ j, F.weight 1 j * (kernel a (F.L j))^2 := by
  rw [h,F.resolve ha,F.isometry]
  simp only [radiusSq,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,weight]
  apply sum_congr rfl
  intros
  ring

end Frame

end PateAllOrders.Resolvent

end
