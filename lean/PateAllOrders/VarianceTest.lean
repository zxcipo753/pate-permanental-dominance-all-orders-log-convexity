module

public import Mathlib

@[expose] public section

noncomputable section

namespace PateAllOrders.Forms

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open scoped InnerProductSpace
open ContinuousLinearMap

variable {E V G X I J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [Fintype I] [Fintype J]

theorem curl (D : I → I → E) :
    (∑ i, ∑ j, ‖D i j‖^2) - (∑ i, ∑ j, (⟪D i j,D j i⟫_ℂ).re) =
      1/2 * ∑ i, ∑ j, ‖D i j - D j i‖^2 := by
  simp only [norm_sub_sq (𝕜 := ℂ),RCLike.re_eq_complex_re,sum_add_distrib,sum_sub_distrib,
    ← mul_sum]
  have he : (∑ i, ∑ j, ‖D j i‖^2) = ∑ j, ∑ i, ‖D j i‖^2 := sum_comm
  rw [he]
  ring

theorem curl_contraction (D : I → I → E) {v w : ℝ}
    (h : v = w + ∑ i, ∑ j, ‖D i j‖^2) :
    w + (∑ i, ∑ j, (⟪D i j,D j i⟫_ℂ).re) ≤ v := by
  have hp : 0 ≤ 1/2 * ∑ i, ∑ j, ‖D i j - D j i‖^2 := by positivity
  rw [← curl D] at hp
  linarith

variable [CompleteSpace V] [CompleteSpace E]

def resolvent (j : V →L[ℂ] E) : E →L[ℂ] E := j.comp (adjoint j)

theorem riesz (j : V →L[ℂ] E) (g : E) :
    ∃! w : V, ∀ v : V, ⟪v,w⟫_ℂ = ⟪j v,g⟫_ℂ := by
  refine ⟨adjoint j g,fun v => adjoint_inner_right j v g,?_⟩
  intro w hw
  apply ext_inner_left ℂ
  intro v
  rw [hw,adjoint_inner_right]

theorem energy (j : V →L[ℂ] E) (g : E) :
    (⟪g,resolvent j g⟫_ℂ).re = ‖adjoint j g‖^2 := by
  rw [resolvent,comp_apply,← adjoint_inner_left,← RCLike.re_eq_complex_re,
    inner_self_eq_norm_sq]

theorem symmetry (j : V →L[ℂ] E) (g h : E) :
    ⟪g,resolvent j h⟫_ℂ = ⟪resolvent j g,h⟫_ℂ := by
  rw [resolvent,comp_apply,comp_apply,← adjoint_inner_left,adjoint_inner_right]

theorem contraction (j : V →L[ℂ] E) (hj : ‖j‖ ≤ 1) (g : E) :
    ‖resolvent j g‖ ≤ ‖adjoint j g‖ ∧ ‖adjoint j g‖ ≤ ‖g‖ := by
  refine ⟨(j.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hj),
    ((adjoint j).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)⟩
  rwa [adjoint.norm_map]

theorem dense_variance (j : V →L[ℂ] E) (F : E) (Y : G)
    (W : X → V) (T : X → G) (hW : DenseRange W)
    (hpair : ∀ x, (⟪Y,T x⟫_ℂ).re = (⟪F,j (W x)⟫_ℂ).re)
    (henergy : ∀ x, ‖T x‖^2 ≤ ‖W x‖^2) :
    (⟪F,resolvent j F⟫_ℂ).re ≤ ‖Y‖^2 := by
  let P (v : V) := 2*(⟪F,j v⟫_ℂ).re - ‖v‖^2 ≤ ‖Y‖^2
  have hP : ∀ v, P v := by
    intro v
    apply hW.induction_on (p := P) v
    · exact isClosed_le (show Continuous (fun v => 2*(⟪F,j v⟫_ℂ).re - ‖v‖^2) by
        fun_prop) continuous_const
    intro x
    have h := sq_nonneg ‖Y-T x‖
    rw [norm_sub_sq (𝕜 := ℂ),RCLike.re_eq_complex_re,hpair] at h
    unfold P
    linarith [henergy x]
  have hh := hP (adjoint j F)
  change 2*(⟪F,resolvent j F⟫_ℂ).re - ‖adjoint j F‖^2 ≤ ‖Y‖^2 at hh
  linarith [energy j F]

theorem variance_test (j : V →L[ℂ] E) (f : J → E) (Y : G)
    (W : X → V) (T : X → G) (D : X → I → I → E) (hW : DenseRange W)
    (hpair : ∀ x, (⟪Y,T x⟫_ℂ).re = (⟪∑ i, f i,j (W x)⟫_ℂ).re)
    (hcomm : ∀ x, ‖T x‖^2 = ‖j (W x)‖^2 +
      ∑ i, ∑ k, (⟪D x i k,D x k i⟫_ℂ).re)
    (hform : ∀ x, ‖W x‖^2 = ‖j (W x)‖^2 + ∑ i, ∑ k, ‖D x i k‖^2) :
    (∑ i, (⟪∑ k, f k,resolvent j (f i)⟫_ℂ).re) ≤ ‖Y‖^2 := by
  rw [← Complex.re_sum,← inner_sum,← map_sum]
  apply dense_variance j _ Y W T hW hpair
  intro x
  rw [hcomm]
  exact curl_contraction (D x) (hform x)

end PateAllOrders.Forms

end
