module

public import PateAllOrders.ScalarEquation
public import PateAllOrders.MatrixIBP
public import PateAllOrders.Resolvent

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Matrix Resolvent
open scoped Matrix ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) [DecidableEq I] {a : ℝ} [Nonempty I]
variable {s : ℝ} (hs : 0 < s)

def difference (a : ℝ) := P.K a - (Fintype.card I : ℝ) * (scalar hs).totalU () a
def remainder (a : ℝ) := P.squareH a + (∑ i, P.squareMean i a) - 2 * P.avgTrace a

theorem remainder_nn (ha : 0 < a) : 0 ≤ P.remainder a := by
  have hi (i : I) := P.squareMean_int i ha
  have hh : ∀ᵐ z ∂P.ν, 2*traceTerm (P.jac z) a ≤
      radiusSq (h (P.jac z) a) + ∑ i, Stoch.test a (P.u i z) := by
    filter_upwards [P.aeν] with z hz
    exact trace_ineq _ ha (fun i => P.u_pos hz i) (P.jac_diag z)
  have ht := integral_mono_ae ((P.trace_int ha).const_mul 2)
    ((P.squareH_int ha).add (integrable_finsetSum _ (fun i _ => hi i))) hh
  rw [integral_const_mul,integral_add' (P.squareH_int ha)
    (integrable_finsetSum _ (fun i _ => hi i)),integral_finsetSum _ (fun i _ => hi i)] at ht
  exact sub_nonneg.mpr ht

theorem difference_bound (ha : 0 < a) : |P.difference hs a| ≤ Fintype.card I / a := by
  obtain ⟨h1,h2⟩ := P.K_bound ha
  obtain ⟨h3,h4⟩ := (scalar hs).totalU_bound () ha
  have hu := mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ Fintype.card I)
  rw [mul_one_div] at hu
  unfold difference
  exact abs_le.mpr ⟨by linarith, (sub_le_self _ (by positivity)).trans h2⟩

variable [Nonempty E] (he : ∀ i, P.p i = s)
include he

theorem difference_ode (ha : 0 < a) :
    HasDerivAt (P.difference hs)
      (2*(s+a)/a * P.difference hs a - (P.gap s a + P.remainder a)) a := by
  have hr := congrArg (fun t : ℝ => (Fintype.card I:ℝ) * t) (reference_equation hs ha)
  have hm := P.matrix_equation he ha
  have hd := (P.K_deriv ha).sub
    ((reference_deriv hs ha).const_mul (Fintype.card I:ℝ))
  convert hd using 1
  · rfl
  unfold difference gap remainder
  field_simp
  linarith

theorem difference_green (ha : 0 < a) :
    (∫ b in Set.Ioi a, green s a b * P.gap s b) ≤ P.difference hs a :=
  (green_bound hs (fun _ => P.difference_bound hs) (fun _ => P.difference_ode hs he)
    (fun _ hb => (P.gap_sign he hb).1) (fun _ => P.remainder_nn)
    (P.gap_cont hs) ha).2.2

theorem difference_slope (hi : IntegrableOn (P.difference hs) (Set.Ioi 0)) :
    1/2 * Real.exp (-4) * (4:ℝ)^(-2*s) * (∫ b in (1:ℝ)..2, P.gap s b) ≤
      ∫ a in Set.Ioi (0:ℝ), P.difference hs a :=
  slope_factor hs (fun _ => P.difference_bound hs) (fun _ => P.difference_ode hs he)
    (fun _ hb => (P.gap_sign he hb).1) (fun _ => P.remainder_nn) (P.gap_cont hs) hi

end PateAllOrders.Tilt.Model

end
