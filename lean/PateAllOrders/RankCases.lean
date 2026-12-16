module

public import PateAllOrders.Strictness
public import PateAllOrders.RankFour

@[expose] public section

noncomputable section

namespace PateAllOrders.RankCases

open Finset Cuts
open scoped Matrix Classical ComplexOrder Kronecker

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

def Steps (A : Matrix I I ℂ) (c : ℝ) :=
  ∀ t : ℕ, 1 ≤ t → c * P A * Q A t ≤ Q A (t+1)

def Gain (A : Matrix I I ℂ) :=
  ∃ c : ℝ, 1 ≤ c ∧ (¬Diag A → 1 < c) ∧ Steps A c

theorem ordinary (ha : A.PosSemidef) (hg : Gain A) (t : ℕ) (ht : 1 ≤ t) :
    P A * Q A t ≤ Q A (t+1) := by
  obtain ⟨c,hc,_,hs⟩ := hg
  have h := le_mul_of_one_le_left (permanent_re_nonneg ha) hc
  exact (mul_le_mul_of_nonneg_right h (Q_nonneg ha t)).trans (hs t ht)

theorem strict_steps (ha : A.PosSemidef) (hd : PositiveDiag A) (hg : Gain A) (hn : ¬Diag A)
    (t : ℕ) (ht : 1 ≤ t) :
    P A * Q A t < Q A (t+1) ∧ P A^(t+1) < Q A (t+1) := by
  have h := power_of_ratio ha (ordinary ha hg) t
  obtain ⟨c,_,hc,hs⟩ := hg
  have hp := P_pos ha hd
  have hu := (mul_lt_mul_of_pos_right (lt_mul_of_one_lt_left hp (hc hn))
    (Q_pos ha hd t)).trans_le (hs t ht)
  refine ⟨hu,?_⟩
  rw [pow_succ']
  exact (mul_le_mul_of_nonneg_left h hp.le).trans_lt hu

theorem strict_sphere [Nonempty I] {D : Type} [Fintype D] [Nonempty D]
    (v : I → D → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    (hd : PositiveDiag A) (hg : Gain A) (hn : ¬Diag A) : P A < Fock.R v := by
  obtain ⟨c,hc,hc',hs⟩ := hg
  exact (lt_mul_of_one_lt_left (P_pos (of_gram v hv) hd) (hc' hn)).trans_le
    (gain_sphere v hv hc hs)

theorem singular_gain [Nonempty I] (ha : A.PosSemidef) (hd : PositiveDiag A)
    (hr : 2*A.rank ≤ Fintype.card I+2) (hs : A.rank < Fintype.card I) : Gain A := by
  have h : 1 < L (Fintype.card I) A.rank / 2^Fintype.card I :=
    (lt_div_iff₀ (by positivity)).mpr (by rw [one_mul]; exact L_strict (rank_positive ha hd) hs)
  exact ⟨_,h.le,fun _ => h,rank_gain ha hd hr⟩

theorem five_small (ha : A.PosSemidef) (hd : PositiveDiag A)
    (hm : Fintype.card I = 5) (hr : A.rank ≤ 3) : Steps A (1+5/64) := by
  have ne : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have h := rank_positive ha hd
  have hl : 1+5/64 ≤ L (Fintype.card I) A.rank / 2^Fintype.card I := by
    rw [hm]
    generalize A.rank = d at hr h ⊢
    interval_cases d <;> norm_num [L, cap, sum_range_succ, Nat.choose]
  intro t ht
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl
    (permanent_re_nonneg ha)) (Q_nonneg ha t)).trans (rank_gain ha hd (by omega) t ht)

theorem pad_psd (ha : A.PosSemidef) (n : ℕ) :
    (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
  obtain ⟨V,hV⟩ := gram_factor ha
  rw [hV]
  simpa [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply] using
    Matrix.posSemidef_conjTranspose_mul_self
      (Matrix.fromBlocks V 0 0 (1 : Matrix (Fin n) (Fin n) ℂ))

omit [Fintype I] [DecidableEq I] in
theorem pad_diag (hd : PositiveDiag A) (n : ℕ) :
    PositiveDiag (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  rintro (i | j)
  · exact hd i
  · change 0 < ((1 : Matrix (Fin n) (Fin n) ℂ) j j).re
    simp

theorem unpad (ha : A.PosSemidef) {n : ℕ}
    (hg : Gain (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin n) (Fin n) ℂ))) : Gain A := by
  let B := (1 : Matrix (Fin n) (Fin n) ℂ)
  have hb : B.PosSemidef := Matrix.PosSemidef.one
  have e : P B = 1 := by simp [P, B]
  have d : Diag B := fun _ _ h => Matrix.one_apply_ne h
  obtain ⟨c,hc,hc',hs⟩ := hg
  refine ⟨c,hc,fun h => hc' (fun hn => h ?_), fun t ht => ?_⟩
  · exact fun i j hij => hn (.inl i) (.inl j) (fun he => hij (Sum.inl.inj he))
  · have h : c * P (Matrix.fromBlocks A 0 0 B) * Q (Matrix.fromBlocks A 0 0 B) t ≤
        Q (Matrix.fromBlocks A 0 0 B) (t+1) := hs t ht
    simp only [P_blocks ha hb, Q_blocks ha hb, diagonal_copies hb d, e, one_pow, mul_one] at h
    exact h

theorem to_four (ha : A.PosSemidef) (hd : PositiveDiag A) (hm : Fintype.card I ≤ 4)
    (h4 : ∀ (J : Type) [Fintype J] [DecidableEq J] (M : Matrix J J ℂ),
       Fintype.card J = 4 → M.PosSemidef → PositiveDiag M → Gain M) : Gain A := by
  let n := 4 - Fintype.card I
  have hcard : Fintype.card (I ⊕ Fin n) = 4 := by
    rw [Fintype.card_sum, Fintype.card_fin]
    unfold n
    omega
  exact unpad ha (h4 (I ⊕ Fin n) _ hcard (pad_psd ha n) (pad_diag hd n))

end PateAllOrders.RankCases

end
