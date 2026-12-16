module

public import PateAllOrders.VarianceTest

@[expose] public section

noncomputable section

namespace PateAllOrders.Forms

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open scoped InnerProductSpace
open ContinuousLinearMap

variable {H V G X J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype J]

abbrev Family (J H : Type) [Fintype J] [NormedAddCommGroup H] :=
  PiLp 2 (fun _ : J => H)

def familyMap (J : Type) [Fintype J] (j : V →L[ℂ] H) : Family J V →L[ℂ] Family J H where
  toFun v := WithLp.toLp 2 fun k => j (v k)
  map_add' _ _ := PiLp.ext fun _ => map_add j _ _
  map_smul' _ _ := PiLp.ext fun _ => map_smul j _ _
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun k => j.continuous.comp (PiLp.continuous_apply _ _ k))

variable [CompleteSpace V] [CompleteSpace H]

theorem family_resolvent (j : V →L[ℂ] H) (f : Family J H) :
    resolvent (familyMap J j) f = WithLp.toLp 2 (fun k => resolvent j (f k)) := by
  have he : adjoint (familyMap J j) f =
      WithLp.toLp 2 (fun k => adjoint j (f k)) := by
    apply ext_inner_left ℂ
    intro x
    rw [adjoint_inner_right,PiLp.inner_apply,PiLp.inner_apply]
    exact sum_congr rfl fun k _ => (adjoint_inner_right j (x k) (f k)).symm
  rw [resolvent,comp_apply,he]
  rfl

variable [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem family_variance [Nonempty J] (j : V →L[ℂ] H) (f : J → H) (Y : G)
    (w : X → V) (T : (J → X) → G) (D : J → X → H) (hw : DenseRange w)
    (hpair : ∀ v, (⟪Y,T v⟫_ℂ).re = ∑ k, (⟪f k,j (w (v k))⟫_ℂ).re)
    (hcomm : ∀ v, ‖T v‖^2 = (∑ k, ‖j (w (v k))‖^2) +
      ∑ k, ∑ l, (⟪D l (v k),D k (v l)⟫_ℂ).re)
    (hform : ∀ x, ‖w x‖^2 = ‖j (w x)‖^2 + ∑ k, ‖D k x‖^2) :
    (∑ k, (⟪f k,resolvent j (f k)⟫_ℂ).re) ≤ ‖Y‖^2 := by
  let W (v : J → X) : Family J V := WithLp.toLp 2 fun k => w (v k)
  let F : Family J H := WithLp.toLp 2 f
  have hW : DenseRange W := by
    have h : Function.Surjective (@WithLp.toLp 2 (J → V)) := fun v => ⟨v.ofLp,rfl⟩
    exact h.denseRange.comp (DenseRange.piMap (f := fun _ : J => w) (fun _ => hw))
      (PiLp.continuous_toLp 2 _)
  have hp (v) : (⟪Y,T v⟫_ℂ).re =
      (⟪∑ _ : Unit, F,familyMap J j (W v)⟫_ℂ).re := by
    rw [Fintype.sum_unique,PiLp.inner_apply,Complex.re_sum]
    exact hpair v
  let S (x : H) : Family J H := PiLp.single 2 (Classical.arbitrary J) x
  have he (x y : H) : ⟪S x,S y⟫_ℂ = ⟪x,y⟫_ℂ := by
    rw [PiLp.inner_apply,sum_eq_single (Classical.arbitrary J)]
    · simp [S]
    · intro k _ hk
      simp [S,hk]
    simp
  have hn (x : H) : ‖S x‖ = ‖x‖ := PiLp.norm_single _ _ _ _
  have ht := variance_test (familyMap J j) (fun _ : Unit => F) Y W T
    (fun v k l => S (D l (v k))) hW hp
    (fun v => by
      conv_rhs => lhs; rw [PiLp.norm_sq_eq_of_L2]
      simp only [he]
      exact hcomm v)
    (fun v => by
      rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,← sum_add_distrib]
      simp only [hn]
      exact sum_congr rfl fun k _ => hform (v k))
  rw [Fintype.sum_unique,Fintype.sum_unique,family_resolvent,PiLp.inner_apply,Complex.re_sum] at ht
  exact ht

end PateAllOrders.Forms

end
