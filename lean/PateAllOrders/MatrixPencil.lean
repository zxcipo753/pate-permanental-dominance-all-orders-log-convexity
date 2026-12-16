module

public import PateAllOrders.MatrixFrame

@[expose] public section

noncomputable section

namespace PateAllOrders.Resolvent

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Matrix PateAllOrders.Tilt
open scoped Matrix ComplexOrder ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (A : Matrix I E ℂ) {a : ℝ}

def T (a : ℝ) := 1 + (a:ℂ) • (A * Aᴴ)
def H (a : ℝ) := (A * Aᴴ) * (T A a)⁻¹
def q (a : ℝ) := (T A a)⁻¹ *ᵥ 1
def h (a : ℝ) := H A a *ᵥ 1
def W (a : ℝ) := Aᴴ *ᵥ q A a
def k (a : ℝ) := (herm 1 (h A a)).re
def d (a : ℝ) (i : I) := (H A a i i).re
def traceTerm (a : ℝ) := ∑ i, d A a i * (h A a i).re

theorem T_pos (ha : 0 < a) : (T A a).PosDef :=
  PosDef.one.add_posSemidef
    ((posSemidef_self_mul_conjTranspose A).smul (Complex.zero_le_real.mpr ha.le))

theorem T_det (ha : 0 < a) : IsUnit (T A a).det :=
  (isUnit_iff_isUnit_det _).mp (T_pos A ha).isUnit

theorem T_cancel (ha : 0 < a) (x : I → ℂ) : T A a *ᵥ (T A a)⁻¹ *ᵥ x = x := by
  rw [mulVec_mulVec,mul_nonsing_inv _ (T_det A ha),one_mulVec]

theorem T_expand (a : ℝ) (x : I → ℂ) :
    T A a *ᵥ x = x + (a:ℂ) • ((A * Aᴴ) *ᵥ x) := by
  rw [T,add_mulVec,one_mulVec,smul_mulVec]

theorem T_solve (ha : 0 < a) {x y : I → ℂ} (he : T A a *ᵥ x = y) :
    x = (T A a)⁻¹ *ᵥ y := by
  rw [← he,mulVec_mulVec,nonsing_inv_mul _ (T_det A ha),one_mulVec]

theorem field_eq (a : ℝ) : A *ᵥ W A a = h A a := by
  rw [W,q,h,H,mulVec_mulVec,mulVec_mulVec]

theorem q_eq (ha : 0 < a) : q A a = 1 - (a:ℂ) • h A a := by
  rw [eq_sub_iff_add_eq,h,H,← mulVec_mulVec,q,← T_expand,T_cancel _ ha]

theorem field_sq (ha : 0 < a) :
    radiusSq (W A a) = k A a - a * radiusSq (h A a) := by
  have he : (radiusSq (W A a) : ℂ) =
      herm 1 (h A a) - (a:ℂ) * (radiusSq (h A a) : ℂ) := by
    rw [← herm_self]
    conv_lhs => lhs; rw [W]
    rw [adjoint,field_eq,q_eq A ha,herm_sub,herm_smul_left,herm_self]
    simp
  simpa [k] using congrArg Complex.re he

theorem field_pair (ha : 0 < a) {z : E → ℂ} (hz : A *ᵥ z = 1) :
    (herm z (W A a)).re = Fintype.card I - a*k A a := by
  rw [W,← forward,hz,q_eq A ha,herm_sub_right,herm_self,radius_one,herm_smul_right]
  simp [k]

theorem k_sum (a : ℝ) : k A a = ∑ i, (h A a i).re := by
  simp [k,herm,dotProduct,Complex.re_sum]

end PateAllOrders.Resolvent

end
