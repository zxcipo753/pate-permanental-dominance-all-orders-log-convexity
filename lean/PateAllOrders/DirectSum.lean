module

public import PateAllOrders.MomentLimit

@[expose] public section

noncomputable section

namespace PateAllOrders

open Equiv Finset
open scoped Classical ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {A : Matrix I I ℂ} {B : Matrix J J ℂ}

theorem permanent_blocks (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    (Matrix.fromBlocks A 0 0 B).permanent = A.permanent * B.permanent := by
  rw [perm_eq_sum, perm_eq_sum, perm_eq_sum]
  symm
  calc
    _ = ∑ p : Perm I × Perm J, mono A p.1 * mono B p.2 := by
      rw [Fintype.sum_prod_type, sum_mul]
      simp only [mul_sum]
    _ = _ := by
      apply sum_of_injOn (Perm.sumCongrHom I J) Perm.sumCongrHom_injective.injOn
        (fun _ _ => mem_univ _)
      · intro σ _ hn
        by_contra he
        apply hn
        have h : Set.MapsTo σ (Set.range Sum.inl) (Set.range Sum.inl) := by
          rintro _ ⟨i,rfl⟩
          cases hx : σ (Sum.inl i) with
          | inl j => exact ⟨j,rfl⟩
          | inr j =>
            exact (he (prod_eq_zero (mem_univ (Sum.inl i)) (by rw [hx]; rfl))).elim
        obtain ⟨p,hp⟩ := MonoidHom.mem_range.mp (Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl h)
        exact ⟨p, mem_univ _, hp⟩
      · rintro ⟨p,q⟩ _
        rw [mono, mono, mono, Fintype.prod_sum_type]
        rfl

theorem P_blocks (ha : A.PosSemidef) (hb : B.PosSemidef) :
    P (Matrix.fromBlocks A 0 0 B) = P A * P B := by
  unfold P
  rw [permanent_blocks, Complex.mul_re, permanent_im_eq_zero ha, permanent_im_eq_zero hb, zero_mul, sub_zero]

theorem F_blocks (ha : A.PosSemidef) (hb : B.PosSemidef) (k : ℕ) :
    F (Matrix.fromBlocks A 0 0 B) k = F A k * F B k := by
  have e : (Matrix.fromBlocks (copies A k) 0 0 (copies B k)).permanent =
      (copies (Matrix.fromBlocks A 0 0 B) k).permanent := by
    apply per_transport (Equiv.prodSumDistrib (Fin k) I J)
    rintro ⟨i,x⟩ ⟨j,y⟩
    cases x <;> cases y <;> rfl
  exact (congrArg Complex.re e.symm).trans (P_blocks (copies_psd ha _) (copies_psd hb _))

theorem Q_blocks (ha : A.PosSemidef) (hb : B.PosSemidef) (k : ℕ) :
    Q (Matrix.fromBlocks A 0 0 B) k = Q A k * Q B k := by
  rw [Q, Q, Q, F_blocks ha hb, Fintype.card_sum, pow_add, div_mul_div_comm]

theorem powers_blocks (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hA : ∀ k, 1 ≤ k → P A ^ k ≤ Q A k) (hB : ∀ k, 1 ≤ k → P B ^ k ≤ Q B k)
    (k : ℕ) (hk : 1 ≤ k) :
    P (Matrix.fromBlocks A 0 0 B) ^ k ≤ Q (Matrix.fromBlocks A 0 0 B) k := by
  rw [Q_blocks ha hb, P_blocks ha hb, mul_pow]
  exact mul_le_mul (hA k hk) (hB k hk)
    (pow_nonneg (permanent_re_nonneg hb) k) (Q_nonneg ha _)

open Fock

theorem direct_sum_sphere [Nonempty I] [Nonempty J]
    {E D H : Type} [Fintype E] [Fintype D] [Fintype H] [Nonempty E] [Nonempty D] [Nonempty H]
    (v : I → E → ℂ) (w : J → D → ℂ) (u : I ⊕ J → H → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    (hw : ∀ i j, B i j = ∑ x, star (w i x) * w j x)
    (hu : ∀ i j, Matrix.fromBlocks A 0 0 B i j = ∑ x, star (u i x) * u j x) :
    R u = R v * R w := by
  have ha := of_gram v hv
  have hb := of_gram w hw
  refine tendsto_nhds_unique (moment_limit u hu) ?_
  refine ((moment_limit v hv).mul (moment_limit w hw)).congr (fun k => ?_)
  rw [Q_blocks ha hb, Real.mul_rpow (Q_nonneg ha k) (Q_nonneg hb k)]

theorem diagonal_copies (ha : A.PosSemidef) (hd : Diag A) (k : ℕ) :
    Q A k = P A ^ k := by
  let f : Fin k × I → I := Prod.snd
  let C := copies A k
  have hc (σ : Perm (Fin k × I)) :
      mono C σ = if ∀ x, f (σ x) = f x then (∏ i, A i i)^k else 0 := by
    by_cases h : ∀ x, f (σ x) = f x
    · rw [ite_eq_left h]
      change (∏ x, A (f x) (f (σ x))) = _
      simp only [h, f, Fintype.prod_prod_type, prod_const, card_univ, Fintype.card_fin]
    · rw [ite_eq_right h]
      obtain ⟨x,hx⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ x) (hd _ _ (Ne.symm hx))
  have hm (i : I) : multiplicity f i = k := by
    let e : {x // f x = i} ≃ Fin k :=
      ⟨fun x => x.val.1, fun j => ⟨(j,i),rfl⟩,
        fun x => Subtype.ext (Prod.ext rfl x.property.symm), fun _ => rfl⟩
    exact (Fintype.card_congr e).trans (Fintype.card_fin k)
  have he : F A k = (k.factorial : ℝ)^Fintype.card I * D A ^ k := by
    apply Complex.ofReal_injective
    rw [F, P_cast (copies_psd ha k), Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_pow, Complex.ofReal_natCast, D_cast ha, perm_eq_sum]
    change (∑ σ, mono C σ) = _
    simp_rw [hc]
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← Fintype.card_subtype, count_pairs,
      ite_eq_left rfl, weight]
    simp only [hm, prod_const, card_univ, Nat.cast_pow]
  rw [Q, he, P_diag ha hd, mul_comm, mul_div_cancel_right₀ _ (by positivity)]

end PateAllOrders

end
