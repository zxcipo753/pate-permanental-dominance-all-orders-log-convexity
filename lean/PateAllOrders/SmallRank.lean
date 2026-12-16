module

public import PateAllOrders.SphericalRatios

@[expose] public section

noncomputable section

namespace PateAllOrders

open Finset
open scoped Classical ComplexOrder Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

/-- Coordinates outside the support of the spectrum can be discarded.
The remaining index type has cardinality exactly the matrix rank. -/
theorem minimal_gram (ha : A.PosSemidef) :
    ∃ v : I → Fin A.rank → ℂ, ∀ i j, A i j = ∑ k, star (v i k) * v j k := by
  let d := ha.isHermitian.eigenvalues
  let U : Matrix I I ℂ := ha.isHermitian.eigenvectorUnitary.val
  let J := {i // d i ≠ 0}
  let e : Fin A.rank ≃ J :=
    (Fintype.equivFinOfCardEq ha.isHermitian.rank_eq_card_non_zero_eigs.symm).symm
  let v (i k : I) := (Real.sqrt (d k) : ℂ) * star (U i k)
  have spec : A = U * Matrix.diagonal (fun k => (d k : ℂ)) * Uᴴ :=
    ha.isHermitian.spectral_theorem
  refine ⟨fun i k => v i (e k).val, fun i j => ?_⟩
  rw [Equiv.sum_comp e (fun k : J => star (v i k.val) * v j k.val)]
  calc
    A i j = ∑ k, star (v i k) * v j k := by
      conv_lhs => rw [spec, Matrix.mul_apply]
      apply sum_congr rfl
      intro k _
      have hs : (Real.sqrt (d k) : ℂ) * (Real.sqrt (d k) : ℂ) = d k := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ha.eigenvalues_nonneg k)]
      have hr : star (Real.sqrt (d k) : ℂ) = (Real.sqrt (d k) : ℂ) := by simp
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      unfold v
      rw [star_mul, star_star, hr]
      linear_combination (- (U i k) * star (U j k)) * hs
    _ = _ := by
      symm
      apply sum_of_injOn (fun k : J => k.val) Subtype.val_injective.injOn (fun _ _ => mem_univ _)
      · intro k _ hn
        have hz : d k = 0 := by
          by_contra h
          exact hn ⟨⟨k,h⟩,mem_univ _,rfl⟩
        simp [v, hz]
      · exact fun _ _ => rfl

theorem rank_positive [Nonempty I] (ha : A.PosSemidef) (hd : PositiveDiag A) :
    0 < A.rank := by
  obtain ⟨v,hv⟩ := minimal_gram ha
  by_contra h
  have he : IsEmpty (Fin A.rank) := Fintype.card_eq_zero_iff.mp
    ((Fintype.card_fin _).trans (Nat.eq_zero_of_not_pos h))
  obtain ⟨i⟩ := ‹Nonempty I›
  exact nonzero_diag hd i (by rw [hv]; simp)

theorem low_rank_power [Nonempty I] (ha : A.PosSemidef) (hd : PositiveDiag A)
    (hr : 2*A.rank ≤ Fintype.card I+1) :
    (∀ t, Q A (t+1)^2 ≤ Q A t * Q A (t+2)) ∧
    (∀ i j, Q A i * Q A j ≤ Q A (i+j)) ∧
    (∀ t, P A * Q A t ≤ Q A (t+1)) ∧ (∀ t, P A^t ≤ Q A t) := by
  obtain ⟨v,hv⟩ := minimal_gram ha
  let ne : Nonempty (Fin A.rank) := ⟨⟨0, rank_positive ha hd⟩⟩
  have lc := Fock.spherical_lc v hv hd (by rw [Fintype.card_fin]; exact hr)
  obtain ⟨hs,hp⟩ := log_convex_consequences ha hd lc
  refine ⟨lc,hs,fun t => ?_,hp⟩
  simpa only [Q_one, Nat.add_comm 1] using hs 1 t

theorem low_rank_ratios [Nonempty I] (ha : A.PosSemidef)
    (hr : 2*A.rank ≤ Fintype.card I+1) (t : ℕ) :
    P A * Q A t ≤ Q A (t+1) := by
  rcases positive_or_zero ha with hd | ⟨i,hi⟩
  · exact (low_rank_power ha hd hr).2.2.1 t
  have he : P A = 0 := congrArg Complex.re (zero_diagonal ha hi).2.2
  rw [he, zero_mul]
  exact Q_nonneg ha _

theorem rank_four_from_seven (ha : A.PosSemidef) (hr : A.rank ≤ 4)
    (hm : 7 ≤ Fintype.card I) :
    (∀ t, P A * Q A t ≤ Q A (t+1)) ∧ (∀ t, P A ^ t ≤ Q A t) := by
  have ne : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have h := low_rank_ratios ha (by omega)
  exact ⟨h,power_of_ratio ha (fun t _ => h t)⟩

theorem rising_lower_rank [Nonempty I] (ha : A.PosSemidef) (hd : PositiveDiag A) (k : ℕ) :
    ((A.rank.ascFactorial (k*Fintype.card I) : ℝ) /
      (A.rank.ascFactorial (Fintype.card I) : ℝ)^k) * P A^k ≤ F A k := by
  obtain ⟨v,hv⟩ := minimal_gram ha
  let ne : Nonempty (Fin A.rank) := ⟨⟨0, rank_positive ha hd⟩⟩
  simpa only [Fintype.card_fin] using Fock.rising_lower v hv hd k

end PateAllOrders

end
