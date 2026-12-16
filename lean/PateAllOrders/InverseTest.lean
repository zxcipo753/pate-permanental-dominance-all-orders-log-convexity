module

public import PateAllOrders.StochasticOrder

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)
open Stoch Set

def invU (i : I) (b : ℝ) (z : E → ℂ) := 1/(P.u i z+b)
def totalU (i : I) (b : ℝ) := ∫ z, P.invU i b z ∂P.ν

variable [Nonempty I] (i : I) {b : ℝ}

theorem invU_int (hb : 0 < b) : Integrable (P.invU i b) P.μ := by
  refine P.bdd_int i (g := fun x => 1/(x+b)) (C := 1/b) (by fun_prop) ?_
  intro x hx
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le hb (le_add_of_nonneg_left hx.le)

theorem totalU_bound (hb : 0 < b) : 0 ≤ P.totalU i b ∧ P.totalU i b ≤ 1/b := by
  have h (z) (hz : z ∈ P.Ω) : 0 ≤ P.invU i b z ∧ P.invU i b z ≤ 1/b := by
    have hu := P.u_pos hz i
    exact ⟨by unfold invU; positivity,one_div_le_one_div_of_le hb (le_add_of_nonneg_left hu.le)⟩
  refine ⟨integral_nonneg_of_ae (P.aeν.mono fun z hz => (h z hz).1),?_⟩
  exact (integral_mono_ae (P.intν (P.invU_int i hb)) (integrable_const _)
    (P.aeν.mono fun z hz => (h z hz).2)).trans_eq (by simp)

theorem totalU_deriv (hb : 0 < b) : HasDerivAt (P.totalU i) (-P.squareMean i b) b := by
  let G (x : ℝ) (z : E → ℂ) := -Stoch.test x (P.u i z)
  have h0 : 0 < b/2 := by positivity
  have hS : Ioi (b/2) ∈ 𝓝 b := lt_mem_nhds (by linarith)
  have hi : ∀ᶠ x in 𝓝 b, AEStronglyMeasurable (P.invU i x) P.ν := by
    filter_upwards [lt_mem_nhds hb] with x hx
    exact (P.intν (P.invU_int i hx)).aestronglyMeasurable
  have hg : Integrable (G b) P.ν := (P.squareMean_int i hb).neg
  have hm : ∀ᵐ z ∂P.ν, ∀ x ∈ Ioi (b/2), ‖G x z‖ ≤ 1/(b/2)^2 := by
    filter_upwards [P.aeν] with z hz
    intro x hx
    unfold G
    rw [norm_neg]
    exact (test_bound (h0.trans hx) (P.u_pos hz i)).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h0.le (le_of_lt hx) _))
  have hd : ∀ᵐ z ∂P.ν, ∀ x ∈ Ioi (b/2), HasDerivAt (P.invU i · z) (G x z) x := by
    filter_upwards [P.aeν] with z hz
    intro x hx
    have hx' := h0.trans hx
    have hu := P.u_pos hz i
    simpa [G,Stoch.test,invU,one_div,div_eq_mul_inv] using!
      ((hasDerivAt_id' x).const_add (P.u i z)).inv (by positivity)
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := P.invU i) (F' := G)
    hS hi (P.intν (P.invU_int i hb)) hg.aestronglyMeasurable hm (integrable_const _) hd).2
  unfold G at ht
  rw [integral_neg] at ht
  exact ht

end PateAllOrders.Tilt.Model

end
