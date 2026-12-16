module

public import PateAllOrders.RankCases

@[expose] public section

noncomputable section

namespace PateAllOrders.RankCases

open Finset Contractions MeasureTheory
open scoped Classical ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

def grad (v : I → Fin 4 → ℂ) (a : Fin 4) (z : Fin 4 → ℂ) :=
  ∑ i, star (v i a) * ∏ j ∈ univ.erase i, ∑ x, star (v j x) * z x

def gradientGram (A : Matrix I I ℂ) (v : I → Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun a b => (∫ z, (Fock.gauss z : ℂ) * star (grad v a z) * grad v b z) / (P A : ℂ)

def defect (A : Matrix I I ℂ) (v : I → Fin 4 → ℂ) : ℝ :=
  ∑ a, ∑ b, ‖(gradientGram A v - 1) a b‖^2

theorem defect_nonneg (A : Matrix I I ℂ) (v : I → Fin 4 → ℂ) : 0 ≤ defect A v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

def FourEstimates :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (M : Matrix J J ℂ),
    Fintype.card J = 4 → M.PosSemidef → PositiveDiag M → ∀ v : J → Fin 4 → ℂ,
    (∀ i j, M i j = ∑ x, star (v i x)*v j x) →
    let δ := defect M v
    (δ = 0 ↔ Diag M) ∧ 1 + δ/8 ≤ ratio M 2 ∧
      ∃ z c : ℕ → ℝ, c 2 = δ ∧
        (∀ k, 2 ≤ k → 0 ≤ z k) ∧
        (∀ k, 2 ≤ k → 4*(c (k+1)-c k) ≤ z k + 4*δ) ∧
        (∀ k : ℕ, 2 ≤ k →
          (2*(k:ℝ)^4 + 4*(k:ℝ)^3 + (k:ℝ)^2/(4*k-3)*z k)*ratio M k ≤
            2*W M k 0 + W M k 1) ∧
        (∀ k : ℕ, 2 ≤ k → W M k 3 + 2*W M k 4 = 4*(k:ℝ)+c (k+1)+2)

def FiveEstimates :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (M : Matrix J J ℂ),
    Fintype.card J = 5 → M.rank = 4 → M.PosSemidef → PositiveDiag M →
    ∃ η x : ℝ, 0 ≤ η ∧ x^2 ≤ 75*η/4 ∧ 1 + 5/64 + η/16 ≤ ratio M 2 ∧
      (∀ k : ℕ, 2 ≤ k →
        (C k + 5*(k:ℝ) + 2 + 10*(k:ℝ)^3/(5*k-1))*ratio M k ≤
          3*W M k 0 + 2*W M k 1 + W M k 2) ∧
      (∀ k : ℕ, 2 ≤ k → W M k 4 + 2*W M k 5 ≤ 25*(k:ℝ)/4 + k*x + 2)

theorem ratio_steps (ha : A.PosSemidef) (hd : PositiveDiag A) {c : ℝ}
    (h : ∀ k : ℕ, 2 ≤ k → c ≤ ratio A k) : Steps A c := by
  intro t ht
  have he := h (t+1) (by omega)
  rw [ratio, Nat.add_sub_cancel, le_div_iff₀ (mul_pos (P_pos ha hd) (Q_pos ha hd _)),
    ← mul_assoc] at he
  exact he

theorem quartic (h4 : FourEstimates) (ha : A.PosSemidef) (hd : PositiveDiag A)
    (hm : Fintype.card I = 4) (v : I → Fin 4 → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x)*v j x) :
    Steps A (1 + defect A v / 32) ∧ (defect A v = 0 ↔ Diag A) := by
  obtain ⟨he,base,z,c,hc,hz,hstep,hp,ht⟩ := h4 I A hm ha hd v hv
  exact ⟨ratio_steps ha hd (quartic_ratios hm z c _ (defect_nonneg A v)
    base hc hz hstep hp ht),he⟩

theorem quartic_gain (h4 : FourEstimates) (hm : Fintype.card I = 4)
    (ha : A.PosSemidef) (hd : PositiveDiag A) : Gain A := by
  obtain ⟨w,hw⟩ := gram_vectors ha
  let e := (Fintype.equivFinOfCardEq hm).symm
  let v (i : I) (j : Fin 4) := w i (e j)
  have hv (i j : I) : A i j = ∑ x, star (v i x)*v j x :=
    (hw i j).trans (Equiv.sum_comp e (fun x => star (w i x)*w j x)).symm
  obtain ⟨hs,he⟩ := quartic h4 ha hd hm v hv
  have hn := defect_nonneg A v
  refine ⟨1 + defect A v / 32,by linarith,fun h => ?_,hs⟩
  have hne : defect A v ≠ 0 := fun hz => h (he.mp hz)
  linarith [lt_of_le_of_ne hn (Ne.symm hne)]

theorem quintic (h5 : FiveEstimates) (ha : A.PosSemidef) (hd : PositiveDiag A)
    (hm : Fintype.card I = 5) (hr : A.rank ≤ 4) : Steps A (1+5/64) := by
  rcases hr.eq_or_lt with h | h
  · obtain ⟨η,x,he,hx,base,hp,ht⟩ := h5 I A hm h ha hd
    apply ratio_steps ha hd
    refine quintic_budget _ _ he base ?_
    intro k hk h1
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hden : 0 < 5*(k:ℝ)-1 := by linarith
    have h2 : 2*(k:ℝ)^2 ≤ 10*(k:ℝ)^3/(5*k-1) := by
      rw [le_div_iff₀ hden]
      nlinarith
    have hu := le_mul_of_one_le_right
      (show 0 ≤ 5*(k:ℝ)+2+10*(k:ℝ)^3/(5*k-1) by positivity) h1
    have hs := eliminate_five (A := A) hm k
    change C k * ratio A (k+1) = _ at hs
    linarith [square_completion hk' hx, hp k hk, ht k hk]
  · exact five_small ha hd hm (by omega)

theorem all_gains (h4 : FourEstimates) (h5 : FiveEstimates)
    (ha : A.PosSemidef) (hd : PositiveDiag A) (hr : A.rank ≤ 4) : Gain A := by
  by_cases h : Fintype.card I ≤ 4
  · exact to_four ha hd h fun _ _ _ _ hm hM hD => quartic_gain h4 hm hM hD
  by_cases h' : Fintype.card I = 5
  · exact ⟨1 + 5/64,by norm_num,fun _ => by norm_num,quintic h5 ha hd h' hr⟩
  have ne : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  exact singular_gain ha hd (by omega) (by omega)

end PateAllOrders.RankCases

end
