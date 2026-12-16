module

public import PateAllOrders.Growth

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open Real

variable {I E : Type} [Fintype I] [Fintype E] [Nonempty I] [Nonempty E] [DecidableEq I]
variable {A : Matrix I I ℂ} (v : I → E → ℂ)
variable (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag A)
variable (hc : ConvexOn ℝ (Set.Ici 0) (logMoment v))

include hv hd hc

theorem midpoint (k : ℕ) :
    Q A (k+1)^2 ≤ Q A k * Q A (k+2) ∧
      (Q A (k+1)^2 < Q A k * Q A (k+2) ↔ ¬ Diag A) := by
  have hp := Q_pos (of_gram v hv) hd
  have h := step_compare v hv hd hc (Nat.cast_nonneg k) (le_add_of_nonneg_right
    (show (0:ℝ) ≤ 1 by norm_num)) zero_le_one
  rw [← Nat.cast_succ,← Nat.cast_succ,normalized_nat v hv,normalized_nat v hv,
    normalized_nat v hv,div_le_div_iff₀ (hp _) (hp _),div_lt_div_iff₀ (hp _) (hp _),
    ← pow_two,mul_comm (Q A (k+1+1))] at h
  simp only [Nat.cast_succ,lt_add_iff_pos_right,zero_lt_one,and_true] at h
  exact h

theorem unit_step {s : ℝ} (hs : 0 ≤ s) :
    P A * normalized v s ≤ normalized v (s+1) ∧
    (P A * normalized v s < normalized v (s+1) ↔ ¬ Diag A ∧ 0 < s) := by
  rw [add_comm s 1]
  simpa only [normalized_one v hv, zero_lt_one, true_and] using
    real_super v hv hd hc zero_le_one hs

theorem ratio_growth {s : ℝ} (hs : 1 ≤ s) :
    Q A 2 / P A ≤ normalized v (s+1) / normalized v s ∧
    (Q A 2 / P A < normalized v (s+1) / normalized v s ↔ ¬ Diag A ∧ 1 < s) := by
  have h := step_compare v hv hd hc zero_le_one hs zero_le_one
  have h2 : normalized v (1+1) = Q A 2 := by norm_num; simpa using normalized_nat v hv 2
  simpa only [h2,normalized_one v hv,zero_lt_one,and_true] using h

theorem strong_sphere :
    P A ≤ Q A 2 / P A ∧ Q A 2 / P A ≤ R v ∧
    (P A < Q A 2 / P A ↔ ¬ Diag A) ∧ (Q A 2 / P A < R v ↔ ¬ Diag A) := by
  have ha := of_gram v hv
  have hp := P_pos ha hd
  have h := upper_growth v hv hd hc zero_le_one (show (1:ℝ) ≤ 2 by norm_num)
  have h2 : normalized v 2 = Q A 2 := by simpa using normalized_nat v hv 2
  rw [show (2:ℝ)-1 = 1 by norm_num, rpow_one, h2,normalized_one v hv,
      and_iff_left (show (1:ℝ) < 2 by norm_num)] at h
  rw [le_div_iff₀ hp,lt_div_iff₀ hp,div_le_iff₀ hp,div_lt_iff₀ hp,← pow_two]
  have h0 := second_floor ha hd
  exact ⟨h0,h.1,⟨fun e hD => e.ne' ((first_center_eq ha hd).mpr hD),
    fun hn => h0.lt_of_ne fun e => hn ((first_center_eq ha hd).mp e.symm)⟩,h.2⟩

omit hc hd in
theorem zero_case {i : I} (hi : A i i = 0) :
    P A = 0 ∧ R v = 0 ∧ (∀ t : ℝ, normalized v t = if t = 0 then 1 else 0) ∧
    (∀ k : ℕ, 1 ≤ k → F A k = 0 ∧ Q A k = 0) := by
  have ha := of_gram v hv
  have hp : P A = 0 := congrArg Complex.re (zero_diagonal ha hi).2.2
  have hq (k : ℕ) (hk : 1 ≤ k) : F A k = 0 ∧ Q A k = 0 := by
    have hf : F A k = 0 := congrArg Complex.re
      (zero_diagonal (copies_psd ha k) (i := (⟨0,hk⟩,i)) hi).2.2
    exact ⟨hf, by rw [Q,hf,zero_div]⟩
  refine ⟨hp,?_,vanishing v hv hi,hq⟩
  refine (sphere_of_eq_powers v hv ?_).trans hp
  intro k hk
  rw [hp,(hq k hk).2,zero_pow (by omega : k ≠ 0)]

omit hc hd in
theorem small_rank_or_diagonal (ha : A.PosSemidef)
    (h : A.rank ≤ 4 ∨ 2*A.rank ≤ Fintype.card I+2 ∨ Diag A ∨ ∃ i, A i i = 0) :
    (∀ k, P A^k ≤ Q A k) ∧ P A ≤ R v ∧
    (PositiveDiag A → ¬ Diag A → P A < R v ∧ ∀ k : ℕ, 2 ≤ k → P A^k < Q A k) := by
  rcases positive_or_zero ha with hd | ⟨i,hi⟩
  · by_cases hD : Diag A
    · exact ⟨fun k => (diagonal_copies ha hD k).ge,
        (sphere_of_eq_powers v hv (fun k _ => diagonal_copies ha hD k)).ge,
        fun _ hn => (hn hD).elim⟩
    have hg : RankCases.Gain A := by
      by_cases h4 : A.rank ≤ 4
      · exact RankCases.all_gains RankCases.four_estimates RankCases.five_estimates ha hd h4
      have hr : 2*A.rank ≤ Fintype.card I + 2 := by
        rcases h with h|h|h|⟨i,hi⟩
        · contradiction
        · exact h
        · contradiction
        · exact (nonzero_diag hd i hi).elim
      exact RankCases.singular_gain ha hd hr (by omega)
    have hp := power_of_ratio ha (RankCases.ordinary ha hg)
    refine ⟨hp,sphere_of_power v hv (fun k _ => hp k),fun _ hn =>
      ⟨RankCases.strict_sphere v hv hd hg hn,?_⟩⟩
    intro k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact (RankCases.strict_steps ha hd hg hn j (by omega)).2
  · obtain ⟨hp,hr,_,hq⟩ := zero_case v hv hi
    refine ⟨?_,hp.le.trans hr.ge,fun hd => (nonzero_diag hd i hi).elim⟩
    intro k
    cases k with
    | zero => rw [pow_zero,Q_zero]
    | succ j => rw [hp,zero_pow (Nat.succ_ne_zero _),(hq _ (by omega)).2]

omit hv hd hc [Nonempty E] [Nonempty I] in
theorem copy_power (A : Matrix I I ℂ) (k : ℕ) :
    (P A ^ k ≤ Q A k ↔ (k.factorial:ℝ)^Fintype.card I * P A^k ≤ F A k) ∧
    (P A ^ k < Q A k ↔ (k.factorial:ℝ)^Fintype.card I * P A^k < F A k) := by
  exact ⟨le_div_iff₀' (by positivity),lt_div_iff₀' (by positivity)⟩

end PateAllOrders.Fock

end
