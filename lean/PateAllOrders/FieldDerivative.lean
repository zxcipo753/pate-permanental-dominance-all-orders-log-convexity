module

public import PateAllOrders.FieldSmooth
public import PateAllOrders.DzRules

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Matrix Resolvent
open scoped Matrix ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) {z : E → ℂ} [DecidableEq I] {a : ℝ}

def dq (a : ℝ) (l : E) (z : E → ℂ) (i : I) :=
  dz (axis l) (fun y => q (P.jac y) a i) z

def dh (a : ℝ) (l : E) (z : E → ℂ) (i : I) :=
  dz (axis l) (fun y => h (P.jac y) a i) z

def dW (a : ℝ) (l : E) (z : E → ℂ) (j : E) :=
  dz (axis l) (fun y => W (P.jac y) a j) z

theorem dq_eq (hz : z ∈ P.Ω) (ha : 0 < a) (l : E) :
    P.dq a l z = -(a:ℂ) • P.dh a l z := by
  funext i
  have hh := (P.h_smooth hz ha i).differentiableAt one_ne_zero
  simp only [dq,dh,q_eq _ ha,Pi.sub_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul]
  have hc : DifferentiableAt ℝ (fun _ : E → ℂ => (a:ℂ)) z := differentiableAt_const _
  rw [dz_sub _ (differentiableAt_const _) (hc.fun_mul hh),dz_const,dz_mul _ hc hh,dz_const]
  ring

theorem dW_eq (hz : z ∈ P.Ω) (ha : 0 < a) (l : E) :
    P.dW a l z = (P.jac z)ᴴ *ᵥ P.dq a l z := by
  funext j
  have hd (i) := (P.jac_hol hz i j).restrictScalars ℝ
  have hq (i) := (P.q_smooth hz ha i).differentiableAt one_ne_zero
  simp only [dW,W,mulVec,dotProduct,conjTranspose_apply,Complex.star_def]
  rw [dz_sum _ (F := fun i y => conj (P.jac y i j)*q (P.jac y) a i)
    (fun i _ => (diff_conj (hd i)).fun_mul (hq i))]
  refine sum_congr rfl fun i _ => ?_
  rw [dz_mul _ (diff_conj (hd i)) (hq i),dz_conj _ (hd i),db_holo _ (P.jac_hol hz i j),
    map_zero,zero_mul,add_zero]
  rfl

theorem dh_eq (hz : z ∈ P.Ω) (ha : 0 < a) (l : E) :
    P.dh a l z = P.jac z *ᵥ P.dW a l z -
      (fun i => h (P.jac z) a i * P.jac z i l) := by
  funext i
  have hd (j) := (P.jac_hol hz i j).restrictScalars ℝ
  have hw (j) := (P.W_smooth hz ha j).differentiableAt one_ne_zero
  simp only [dh,← field_eq,mulVec,dotProduct,Pi.sub_apply,sum_mul,← sum_sub_distrib]
  rw [dz_sum _ (F := fun j y => P.jac y i j * W (P.jac y) a j)
    (fun j _ => (hd j).fun_mul (hw j))]
  refine sum_congr rfl fun j _ => ?_
  rw [dz_mul _ (hd j) (hw j),P.dz_jac hz]
  unfold dW
  ring

theorem dq_solve (hz : z ∈ P.Ω) (ha : 0 < a) (l : E) :
    P.dq a l z = (a:ℂ) • ((T (P.jac z) a)⁻¹ *ᵥ
      (fun i => h (P.jac z) a i * P.jac z i l)) := by
  rw [← mulVec_smul]
  apply T_solve _ ha
  rw [T_expand,← mulVec_mulVec,← P.dW_eq hz ha l]
  have he := P.dq_eq hz ha l
  rw [P.dh_eq hz ha l,neg_smul,smul_sub] at he
  rw [he]
  abel

end PateAllOrders.Tilt.Model

end
