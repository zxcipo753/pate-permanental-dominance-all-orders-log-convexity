module

public import PateAllOrders.ResolventEstimate

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Real

variable {I E : Type} [Fintype I] [Fintype E] [Nonempty I] [Nonempty E] [DecidableEq I]
    {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ k, star (v i k) * v j k) (hd : PositiveDiag M)
    {a b : ℝ}

include hv hd

-- The mean value point lies strictly above zero even when the left
-- endpoint is zero. This uses only continuity at the endpoint.
theorem resolved_strict (hn : ¬Diag M) (ha : 0 ≤ a) (hab : a < b) :
    normalized v b < R v^(b-a) * normalized v a := by
  have hc : ContinuousOn (logMoment v) (Set.Icc a b) :=
    (continuous_log v hv hd).mono fun _ hx => ha.trans hx.1
  have hf : DifferentiableOn ℝ (logMoment v) (Set.Ioo a b) := fun _ hx =>
    (smooth_log v hv hd (ha.trans_lt hx.1)).differentiableAt.differentiableWithinAt
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope (logMoment v) hab hc hf
  have hs' := ha.trans_lt hs.1
  let P : Tilt.Model I E := ⟨M,v,hv,hd,fun _ => s,fun _ => hs'⟩
  have h : deriv (logMoment v) s < log (R v) :=
    P.slope_strict hs' (fun _ => rfl) hn
  obtain ⟨z,hz⟩ := P.aeν.exists
  have hr : 0 < R v := P.R_pos hz
  have hp := normalized_pos v hv hd ha
  have hq := normalized_pos v hv hd (ha.trans hab.le)
  have hu := mul_pos (rpow_pos_of_pos hr (b-a)) hp
  rw [he,div_lt_iff₀ (sub_pos.mpr hab),mul_comm] at h
  rw [← log_lt_log_iff hq hu,log_mul (rpow_pos_of_pos hr _).ne' hp.ne',
    log_rpow hr,← sub_lt_iff_lt_add]
  exact h

theorem resolved_growth (ha : 0 ≤ a) (hab : a ≤ b) :
    normalized v b ≤ R v^(b-a) * normalized v a ∧
      (a < b → (normalized v b = R v^(b-a) * normalized v a ↔ Diag M)) := by
  rcases hab.eq_or_lt with e | h
  · subst b
    simp
  by_cases hm : Diag M
  · have he := (diagonal_slope v hv hd hm).2.2 a b ha hab
    exact ⟨he.le,fun _ => iff_of_true he hm⟩
  have ht := resolved_strict v hv hd hm ha h
  exact ⟨ht.le,fun _ => iff_of_false ht.ne hm⟩

end PateAllOrders.Fock

end
