module

public import PateAllOrders.RadialShift

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) (i : I)

-- The free parameter s is kept fixed when shifting the tilt to
-- absorb the polynomial majorant in the limiting argument.
def coeff₁ (s : ℝ) (z : E → ℂ) := 1 - s / P.u i z - P.cross i z
def coeff₂ (s : ℝ) (z : E → ℂ) :=
  P.cross i z * (P.u i z - s) - ‖P.score i z‖^2

variable [Nonempty I] [Nonempty E]

omit [Nonempty E] in
theorem energy_int : Integrable (fun z => ‖P.score i z‖^2) P.μ :=
  (memLp_two_iff_integrable_sq_norm (P.L2_score i).aestronglyMeasurable).mp (P.L2_score i)

omit [Nonempty E] in
theorem coeff_first_int (s : ℝ) : Integrable (P.coeff₁ i s) P.μ := by
  unfold coeff₁
  simp only [div_eq_mul_inv]
  exact ((integrable_const _).sub ((P.int_u_inv i).const_mul s)).sub (P.cross_int i)

theorem cross_centered_int (s : ℝ) :
    Integrable (fun z => P.cross i z * (P.u i z - s)) P.μ := by
  have ht := P.test_linear i (g := id) (C := 1) (D := 0) measurable_id
    (fun x hx => by simp [Real.norm_of_nonneg hx.le])
  simp only [mul_sub]
  exact (P.test_cross_int i ht).sub ((P.cross_int i).mul_const _)

theorem coeff_second_int (s : ℝ) : Integrable (P.coeff₂ i s) P.μ :=
  (P.cross_centered_int i s).sub (P.energy_int i)

omit [Nonempty I] [Nonempty E] in
theorem bump_cross (k : ℕ) : (P.bump i k).cross i = P.cross i := by
  unfold cross
  rw [P.bump_score]
  rfl

omit [Nonempty E] in
theorem coeff_first_shift (k : ℕ) (s : ℝ) :
    Integrable (P.coeff₁ i s) (P.bump i k).μ := by
  have h := (P.bump i k).coeff_first_int i s
  unfold coeff₁ at h
  rw [P.bump_cross] at h
  exact h

theorem coeff_second_shift (k : ℕ) (s : ℝ) :
    Integrable (P.coeff₂ i s) (P.bump i k).μ := by
  have h := (P.bump i k).coeff_second_int i s
  unfold coeff₂ at h
  rw [P.bump_cross,P.bump_score] at h
  exact h

end PateAllOrders.Tilt.Model

end
