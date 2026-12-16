module

public import PateAllOrders.FieldDerivative

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Matrix Resolvent
open scoped Matrix ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) {z : E → ℂ} [DecidableEq I] {a : ℝ}

theorem divergence (hz : z ∈ P.Ω) (ha : 0 < a) :
    ∑ l, P.dW a l z l =
      (a:ℂ) * ∑ i, (d (P.jac z) a i:ℂ)*h (P.jac z) a i := by
  let A := P.jac z
  let U := Aᴴ * (T A a)⁻¹
  have he (l : E) : P.dW a l z l =
      (a:ℂ) * ∑ i, U l i * (h A a i * A i l) := by
    rw [P.dW_eq hz ha,P.dq_solve hz ha,mulVec_smul,mulVec_mulVec,
      Pi.smul_apply,smul_eq_mul]
    rfl
  simp_rw [he]
  rw [← mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  have hh : (A * U) i i = (d A a i:ℂ) := by
    rw [show A * U = H A a by unfold H U; rw [Matrix.mul_assoc],diag_real _ ha]
  change _ = (d A a i:ℂ)*h A a i
  rw [← hh,Matrix.mul_apply,sum_mul]
  apply sum_congr rfl
  intros
  ring

theorem div_re (hz : z ∈ P.Ω) (ha : 0 < a) :
    (∑ l, db (axis l) (fun y => conj (W (P.jac y) a l)) z).re =
      a * traceTerm (P.jac z) a := by
  have he (l) : db (axis l) (fun y => conj (W (P.jac y) a l)) z =
      conj (P.dW a l z l) := db_conj _ ((P.W_smooth hz ha l).differentiableAt one_ne_zero)
  simp_rw [he]
  rw [← map_sum,Complex.conj_re,P.divergence hz ha]
  simp [traceTerm,Complex.re_sum]

omit [DecidableEq I] in
theorem grad_pair {s : ℝ} (he : ∀ i, P.p i = s) (z w : E → ℂ) :
    ∑ l, P.grad P.p (axis l) z * conj (w l) = conj ((s:ℂ) * ∑ i, (P.jac z *ᵥ w) i) := by
  simp only [P.jac_grad he,mul_assoc,← mul_sum,mulVec,dotProduct,map_mul,
    map_sum,Complex.conj_ofReal,sum_mul]
  rw [sum_comm]

theorem drift_pair {s : ℝ} (he : ∀ i, P.p i = s) (hz : z ∈ P.Ω) (ha : 0 < a) :
    (∑ l, P.drift (axis l) z * conj (W (P.jac z) a l)).re =
      Fintype.card I - (s+a) * k (P.jac z) a := by
  simp only [drift,axis_herm,sub_mul,sum_sub_distrib]
  rw [P.grad_pair he,field_eq,Complex.sub_re,Complex.conj_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hh : ∑ l, z l * conj (W (P.jac z) a l) = conj (herm z (W (P.jac z) a)) := by
    simp [herm,dotProduct]
  rw [hh,Complex.conj_re,field_pair _ ha (P.jac_self hz),Complex.re_sum,← k_sum]
  ring

end PateAllOrders.Tilt.Model

end
