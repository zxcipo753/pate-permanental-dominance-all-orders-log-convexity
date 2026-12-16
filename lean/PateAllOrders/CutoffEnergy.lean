module

public import PateAllOrders.TiltCutoff
public import PateAllOrders.TiltFields
public import PateAllOrders.DbarCompact

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)
open Real

theorem db_gauge_bound (h : E → ℂ) {z : E → ℂ} (hz : z ∈ P.Ω) :
    ‖db h (fun y => (P.gauge y : ℂ)) z‖ ≤
      P.gauge z*(‖P.drift h z‖ + ‖herm h z‖) := by
  have hg := (P.gauge_pos hz).le
  have hd := (P.den_pos z).le
  rw [P.db_gauge h hz,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg hg]
  apply mul_le_mul_of_nonneg_left _ hg
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_inv,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hd,Real.norm_of_nonneg hg]
  refine add_le_add (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
    (P.den_ge _))) (mul_le_of_le_one_left (norm_nonneg _) ?_)
  nlinarith [P.gauge_bound z,mul_nonneg hg (radius_nn z)]

theorem db_cut_eventual {z : E → ℂ} (hz : z ∈ P.Ω) (h : E → ℂ) :
    ∀ᶠ m : ℕ in atTop, db h (fun y => (P.cut m y : ℂ)) z = 0 := by
  filter_upwards [P.cut_eventual hz] with m hm
  exact (db_congr h (hm.fun_comp Complex.ofReal)).trans (db_const h _)

theorem db_cut_bound [Nonempty I] [Nonempty E] (h : E → ℂ) :
    ∃ B : (E → ℂ) → ℝ, MemLp B 2 P.μ ∧
      ∀ z ∈ P.Ω, ∀ m, ‖db h (fun y => (P.cut m y : ℂ)) z‖ ≤ B z := by
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hp : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by constructor <;> norm_num))
  refine ⟨fun z => 2*C*(‖P.drift h z‖ + ‖herm h z‖),
    ((P.L2_drift h).norm.add (P.L2_line h).norm).const_mul _,?_⟩
  intro z hz m
  by_cases hl : 2 < m*P.gauge z
  · have he : db h (fun y => (P.cut m y : ℂ)) z = 0 :=
      (db_congr h ((P.cut_eq _ hl).fun_comp Complex.ofReal)).trans (db_const h _)
    rw [he,norm_zero]
    positivity
  have hg := P.gauge_pos hz
  have hm : m * P.gauge z - 1 ∈ Set.Icc (-1:ℝ) 1 :=
    ⟨by linarith [show 0 ≤ m*P.gauge z by positivity],by linarith⟩
  rw [P.db_cut m h hz,norm_mul,Complex.norm_real,norm_mul,
    Real.norm_of_nonneg (Nat.cast_nonneg m)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (hC _ hm) (Nat.cast_nonneg m))
    (P.db_gauge_bound h hz) (norm_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc, mul_assoc C]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt hl) hp]

end PateAllOrders.Tilt.Model

end
