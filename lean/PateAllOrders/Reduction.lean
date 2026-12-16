module

public import PateAllOrders.SpecGates
public import PateAllOrders.Consequences

@[expose] public section

noncomputable section

namespace PateAllOrders

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open Fock

theorem convex_from_curvature (h : SpecGate.quantitative_curvature) :
    SpecGate.real_log_convexity := by
  intro m d hm hd M v hv hp
  exact (h m d hm hd M v hv hp).2.1

theorem represent_log {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    {M : Matrix (Fin m) (Fin m) ℂ} (v : Fin m → Fin d → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hp : PositiveDiag M)
    (h : SpecGate.real_log_convexity) : ConvexOn ℝ (Set.Ici 0) (logMoment v) := by
  unfold logMoment normalized
  rw [Fintype.card_fin]
  exact h m d hm hd M v hv hp

theorem pate_from_log (h : SpecGate.real_log_convexity) : SpecGate.pate_all_orders := by
  intro m hm M ha
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨v,hv⟩ := gram_vectors ha
  dsimp only
  intro k hk
  simp only [kronecker_copies]
  suffices (k.factorial : ℝ)^Fintype.card (Fin m) * P M^k ≤ F M k ∧
      Q M k^2 ≤ Q M (k-1)*Q M (k+1) ∧
      ((k.factorial : ℝ)^Fintype.card (Fin m) * P M^k < F M k ↔
        PositiveDiag M ∧ ¬ Diag M ∧ 1 < k) ∧
      (Q M k^2 < Q M (k-1)*Q M (k+1) ↔ PositiveDiag M ∧ ¬ Diag M) by
    simpa only [Q,Fintype.card_fin] using! this
  rw [← (copy_power M k).1,← (copy_power M k).2]
  rcases positive_or_zero ha with hp | ⟨i,hi⟩
  · have hc := represent_log hm hm v hv hp h
    have hu := midpoint v hv hp hc (k-1)
    rw [Nat.sub_add_cancel hk,show k-1+2=k+1 by omega] at hu
    have ht := real_power v hv hp hc (t := k) (by exact_mod_cast hk)
    rw [Real.rpow_natCast,normalized_nat v hv] at ht
    simpa only [hp,true_and,Nat.one_lt_cast] using And.intro ht.1 (And.intro hu.1
      (And.intro ht.2 hu.2))
  · obtain ⟨hp,_,_,hq⟩ := zero_case v hv hi
    have hn : ¬PositiveDiag M := fun hD => nonzero_diag hD i hi
    simp [hp,(hq k hk).2,(hq (k+1) (by omega)).2,zero_pow (by omega : k ≠ 0),hn]

theorem sphere_from_log (h : SpecGate.real_log_convexity) : SpecGate.yuan_parrilo := by
  intro m d hm hd M v hv
  let mi : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let di : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have h1 : P M ≤ R v := by
    apply sphere_of_power v hv
    intro k hk
    have e := (pate_from_log h m hm M (of_gram v hv) k hk).1
    apply (copy_power M k).1.mpr
    simpa only [kronecker_copies,Fintype.card_fin] using! e
  dsimp only
  simp only [kronecker_copies]
  refine ⟨?_,?_,fun hp => ?_⟩
  · simpa only [R,Fintype.card_fin] using! sphere_lower v hv
  · simpa only [R,Fintype.card_fin] using! h1
  · have hc := represent_log hm hd v hv hp h
    simpa only [Q,R,Fintype.card_fin] using!
      And.intro (lower_equality v hv hp) (strong_sphere v hv hp hc)

end PateAllOrders

end
