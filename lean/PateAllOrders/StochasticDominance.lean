module

public import PateAllOrders.StochasticIdentity

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)
open Stoch

variable [Nonempty I] [Nonempty E] (i : I) {f : ℝ → ℝ} {C : ℝ}

theorem bounded_dominance (hf : BoundedTest f C) (hd : AntitoneOn f (Set.Ioi 0)) :
    (∫ z, f (P.u i z) ∂P.ν) ≤ average (P.p i) f ∧
    (StrictAntiOn f (Set.Ioi 0) →
      ((∫ z, f (P.u i z) ∂P.ν) < average (P.p i) f ↔ P.partner i)) := by
  have hs := P.pos i
  have hi := P.bdd_int i hf.meas hf.bound
  have ht := P.test_L2 i (sol_meas hs hf) (sol_bound hs hf)
  have hp := P.radial_sign i (sol_meas hs hf) (P.test_cross_int i ht)
    (P.ae.mono fun _ hz => sol_nonneg hs hf hd (P.u_pos hz i))
  rw [P.stein_identity i hf] at hp
  have he : average (P.p i) f - (∫ z, f (P.u i z) ∂P.ν) =
      (∫ z, centered (P.p i) f (P.u i z) ∂P.μ) / mixedMass P.v P.p := by
    rw [← P.integralν]
    unfold centered
    rw [integral_sub (integrable_const _) (P.intν hi),integral_const,probReal_univ,one_smul]
  rw [← sub_nonneg,← sub_pos,he]
  refine ⟨div_nonneg hp.1 P.mass_pos.le, fun h => ?_⟩
  rw [lt_div_iff₀ P.mass_pos,zero_mul]
  exact hp.2 (P.ae.mono fun _ hz => sol_pos hs hf h (P.u_pos hz i))

-- Only the restriction to the positive half-line matters. Extending it
-- antitonically supplies measurability even at a jump discontinuity.
theorem stochastic_dominance (hb : ∀ x, 0 < x → ‖f x‖ ≤ C)
    (hd : AntitoneOn f (Set.Ioi 0)) :
    (∫ z, f (P.u i z) ∂P.ν) ≤ average (P.p i) f ∧
    (StrictAntiOn f (Set.Ioi 0) →
      ((∫ z, f (P.u i z) ∂P.ν) < average (P.p i) f ↔ P.partner i)) := by
  let g (x : ℝ) := if 0 < x then f x else C
  have he (x) (hx : 0 < x) : g x = f x := by simp [g,hx]
  have hg : Antitone g := by
    intro x y h
    by_cases hx : 0 < x
    · rw [he x hx,he y (hx.trans_le h)]
      exact hd hx (hx.trans_le h) h
    by_cases hy : 0 < y
    · rw [he y hy,show g x = C by simp [g,hx]]
      exact (le_abs_self _).trans (hb y hy)
    simp [g,hx,hy]
  have ht : BoundedTest g C := ⟨hg.measurable,fun x hx => (he x hx).symm ▸ hb x hx⟩
  have ha : average (P.p i) f = average (P.p i) g := by
    unfold Stoch.average
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx =>
      congrArg (Stoch.w (P.p i) x * ·) (he x hx).symm
  have hu : (∫ z, f (P.u i z) ∂P.ν) = ∫ z, g (P.u i z) ∂P.ν :=
    integral_congr_ae (P.aeν.mono fun _ hz => (he _ (P.u_pos hz i)).symm)
  rw [ha,hu]
  have h := P.bounded_dominance i ht (hg.antitoneOn _)
  refine ⟨h.1,fun hs => h.2 ?_⟩
  intro x hx y hy hxy
  rw [he _ hx,he _ hy]
  exact hs hx hy hxy

end PateAllOrders.Tilt.Model

end
