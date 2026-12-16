module

public import PateAllOrders.StochasticDominance

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)
open Stoch

def squareMean (i : I) (b : ℝ) := ∫ z, Stoch.test b (P.u i z) ∂P.ν

variable [Nonempty I] {b : ℝ}

theorem squareMean_int (i : I) (hb : 0 < b) :
    Integrable (fun z => Stoch.test b (P.u i z)) P.ν :=
  P.intν (P.bdd_int i (by unfold Stoch.test; fun_prop) (fun _ => test_bound hb))

theorem squareMean_cont (i : I) : ContinuousOn (P.squareMean i) (Set.Ioi 0) := by
  intro b hb
  have hb' : 0 < b/2 := by exact half_pos hb
  have h : b/2 < b := by exact half_lt_self hb
  refine ContinuousAt.continuousWithinAt (continuousAt_of_dominated
    (F := fun x z => Stoch.test x (P.u i z)) ?_ ?_ (integrable_const (1/(b/2)^2)) ?_)
  · filter_upwards [lt_mem_nhds hb] with x hx
    exact (P.squareMean_int i hx).aestronglyMeasurable
  · filter_upwards [lt_mem_nhds h] with x hx
    filter_upwards [P.aeν] with z hz
    exact (test_bound (hb'.trans hx) (P.u_pos hz i)).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hb'.le (le_of_lt hx) _))
  filter_upwards [P.aeν] with z hz
  have hu := P.u_pos hz i
  have hb0 : 0 < b := hb
  unfold Stoch.test
  fun_prop (disch := positivity)

theorem squareMean_sign [Nonempty E] (i : I) (hb : 0 < b) :
    0 ≤ mean (P.p i) b - P.squareMean i b ∧ (0 < mean (P.p i) b - P.squareMean i b ↔ P.partner i) := by
  have hd : StrictAntiOn (Stoch.test b) (Set.Ioi 0) :=
    fun _ hx _ _ h => test_strict hb hx h
  have ht := P.stochastic_dominance i (f := Stoch.test b)
    (fun _ => test_bound hb) hd.antitoneOn
  rw [average_test] at ht
  exact ⟨sub_nonneg.mpr ht.1,sub_pos.trans (ht.2 hd)⟩

theorem squareMean_scalar {s : ℝ} (hs : 0 < s) (hb : 0 < b) :
    (scalar hs).squareMean () b = mean s b := by
  have h := (scalar hs).squareMean_sign () hb
  have hn : ¬(scalar hs).partner () := by simp [partner]
  exact sub_eq_zero.mp (le_antisymm (le_of_not_gt (mt h.2.mp hn)) h.1) |>.symm

theorem mean_cont {s : ℝ} (hs : 0 < s) : ContinuousOn (mean s) (Set.Ioi 0) :=
  ((scalar hs).squareMean_cont ()).congr fun _ hb => (squareMean_scalar hs hb).symm

end PateAllOrders.Tilt.Model

end
