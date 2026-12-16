module

public import PateAllOrders.MatrixScaling
public import PateAllOrders.MatrixLogIntegral
public import PateAllOrders.Diagonal

@[expose] public section

noncomputable section

namespace PateAllOrders

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Real Resolvent
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [Nonempty I] [Nonempty E]

namespace Tilt.Model

variable (P : Model I E) {s : ℝ} (hs : 0 < s) (he : ∀ i, P.p i = s)

include hs he in
theorem slope_estimate :
    1/2 * exp (-4) * (4:ℝ)^(-2*s) * (∫ b in (1:ℝ)..2, P.gap s b) ≤
      log (R P.v) - deriv (logMoment P.v) s := by
  have hh : ∀ᵐ z ∂P.ν, logForm (P.jac z) ≤ log (R P.v) - Y P.v z :=
    P.aeν.mono fun _ hz => P.scaled_log hz
  have ht := integral_mono_ae P.log_int ((integrable_const _).sub P.Y_int) hh
  rw [integral_sub' (integrable_const _) P.Y_int,integral_const,probReal_univ,one_smul] at ht
  rw [P.moment_slope hs he]
  linarith [P.log_slope hs he]

include hs he in
theorem slope_strict (hn : ¬Diag P.M) : deriv (logMoment P.v) s < log (R P.v) := by
  have hg := (P.gap_total he hs).2.mpr hn
  exact sub_pos.mp ((show 0 < 1/2 * exp (-4) * (4:ℝ)^(-2*s) *
    (∫ b in (1:ℝ)..2, P.gap s b) by positivity).trans_le (P.slope_estimate hs he))

end Tilt.Model

namespace Fock

variable {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ k, star (v i k) * v j k) (hd : PositiveDiag M)

include hv hd in
theorem resolved {s : ℝ} (hs : 0 < s) :
    let g (b : ℝ) := Fintype.card I * Stoch.mean s b -
      ∑ i, (∫ z, gauss z * ‖value v z‖^(2*s) / (‖herm (v i) z‖^2/(M i i).re+b)^2) /
        (∫ z, gauss z * ‖value v z‖^(2*s))
    let G := ∫ b in (1:ℝ)..2, g b
    (∀ b, 0 < b → 0 ≤ g b) ∧ 0 ≤ G ∧ (0 < G ↔ ¬Diag M) ∧
    1/2 * exp (-4) * (4:ℝ)^(-2*s) * G ≤ log (R v) - deriv (logMoment v) s ∧
    (Diag M → deriv (logMoment v) s = log (R v)) := by
  let P : Tilt.Model I E := ⟨M,v,hv,hd,fun _ => s,fun _ => hs⟩
  have he (i) : P.p i = s := rfl
  have hh := P.gap_total he hs
  have ht : (∀ b, 0 < b → 0 ≤ P.gap s b) ∧
      (0 ≤ ∫ b in (1:ℝ)..2, P.gap s b) ∧
      ((0 < ∫ b in (1:ℝ)..2, P.gap s b) ↔ ¬Diag M) ∧
      1/2 * exp (-4) * (4:ℝ)^(-2*s) * (∫ b in (1:ℝ)..2, P.gap s b) ≤
        log (R v) - deriv (logMoment v) s ∧
      (Diag M → deriv (logMoment v) s = log (R v)) :=
    ⟨fun _ hb => (P.gap_sign he hb).1,hh.1,hh.2,P.slope_estimate hs he,
      fun h => ((diagonal_slope v hv hd h).2.1 s hs).1⟩
  simp only [P.gap_explicit,P.weight_const he,mixedMass,show P.p = fun _ => s from rfl,
    mixed_const] at ht
  exact ht

end Fock

end PateAllOrders

end
