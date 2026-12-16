module

public import PateAllOrders.Arrow
public import PateAllOrders.DerivativeCount

@[expose] public section

noncomputable section

namespace PateAllOrders.Bargmann

open Finset Equiv MvPolynomial Contractions
open scoped Classical

variable {D I J : Type} [Fintype D] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def other (b : I → Bool) (v : I → D → ℂ) := part (fun i => !(b i)) v

def entry (u w : D → ℂ) := ∑ a, star (u a)*w a

theorem part_step (v : I → D → ℂ) (b : I → Bool) {i : I} (hi : b i = true)
    (w : J → D → ℂ) (c : J → Bool) (h : ℕ) :
    K h (part b v) (other c w) (part c w) (other b v) =
      ∑ j, entry (v i) (w j) * (if c j && decide (h = 0) then 0 else
        K (h - if c j then 1 else 0) (part (rest i b) (rest i v))
          (other (rest j c) (rest j w)) (part (rest j c) (rest j w))
          (other (rest i b) (rest i v))) := by
  have he : other b v = other (rest i b) (rest i v) := by
    rw [other, part_remove _ _ i, hi]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, one_mul]
    rfl
  rw [he, part_remove _ _ i, hi, ite_eq_left rfl, K_line,
    show other c w = part (fun j => !(c j)) w from rfl, diff_part, K_sum_g]
  have hh (j : J) (x : Bool) (hx : c j = x) :
      part c w = (if x then line (w j) else 1) * part (rest j c) (rest j w) ∧
      other c w = (if !x then line (w j) else 1) * other (rest j c) (rest j w) := by
    constructor
    · rw [part_remove _ _ j,hx]
    · rw [other,part_remove _ _ j,hx]
      rfl
  cases h with
  | zero =>
    rw [ite_eq_left rfl,add_zero]
    apply sum_congr rfl
    intro j _
    cases hj : c j with
    | false =>
      rw [(hh _ _ hj).1,
        show part (rest j fun k => !(c k)) (rest j w) = other (rest j c) (rest j w) from rfl]
      simp [entry]
    | true => simp
  | succ h =>
    rw [ite_eq_right (Nat.succ_ne_zero _), diff_part, K_sum_p, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    cases hj : c j with
    | false =>
      rw [(hh _ _ hj).1,
        show part (rest j fun k => !(c k)) (rest j w) = other (rest j c) (rest j w) from rfl]
      simp [entry]
    | true =>
      have hc : part (fun i => !(c i)) w = other (rest j c) (rest j w) := by
        change other c w = _
        simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, one_mul] using (hh _ _ hj).2
      rw [hc]
      simp [entry]

/-- The fourth slot comprises the unmarked rows and the second the
unmarked columns. The row and column types can shrink independently. -/
theorem marked_wick_aux (n : ℕ) (v : I → D → ℂ) (w : J → D → ℂ)
    (b : I → Bool) (c : J → Bool) (h : ℕ)
    (hc : Fintype.card I = Fintype.card J) (hn : Fintype.card I = n) :
    K h (part b v) (other c w) (part c w) (other b v) =
      ∑ e : I ≃ J, if (∑ i, if b i && c (e i) then 1 else 0) = h then
        ∏ i, entry (v i) (w (e i)) else 0 := by
  induction n using Nat.strong_induction_on generalizing I J h with
  | h n ih =>
    by_cases hm : ∃ i, b i = true
    · obtain ⟨i, hi⟩ := hm
      have ha := arrow_sum i (fun i j => entry (v i) (w j))
        (fun i j => if b i && c j then 1 else 0) (fun t z => if t = h then z else 0)
      rw [part_step _ _ hi, ha]
      apply sum_congr rfl
      intro j _
      have hcard : Fintype.card (Rest i) < n := by
        rw [rest_card, hn]
        have : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
        omega
      have ht := ih (Fintype.card (Rest i)) hcard (rest i v) (rest j w) (rest i b) (rest j c)
        (h - if c j then 1 else 0) (by rw [rest_card, rest_card, hc]) rfl
      rw [ht, hi]
      cases hj : c j <;> cases h <;>
        simp [rest, mul_sum, mul_ite, Nat.add_comm 1]
    · have hz (i : I) : b i = false := Bool.eq_false_iff.mpr (fun hi => hm ⟨i,hi⟩)
      have he : part b v = 1 := by simp [part,hz]
      have hu : other b v = linProd v := by simp [other,part,hz,linProd]
      rw [he,hu,K_unit,other,part_mul,ip_prod_aux _ _ _ hc hn]
      cases h <;> simp [hz,entry]

omit [DecidableEq I] in
theorem lin_hom (v : I → D → ℂ) : (linProd v).IsHomogeneous (Fintype.card I) := by
  have hl (i : I) : (line (v i)).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)
  simpa only [linProd, sum_const, card_univ, smul_eq_mul, mul_one] using
    IsHomogeneous.prod univ (fun i => line (v i)) (fun _ => 1) (fun i _ => hl i)

variable {A : Matrix I I ℂ}

theorem ip_gram (v : I → D → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x)*v j x) :
    ip (linProd v) (linProd v) = A.permanent := by
  rw [ip_prod_aux _ _ _ rfl rfl,perm_eq_sum]
  simp only [mono,hv]

theorem norm_powers (v : I → D → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x)*v j x)
    (k : ℕ) : sq (linProd v ^ k) = F A k := by
  let w : Fin k × I → D → ℂ := fun x => v x.2
  have h : linProd w = linProd v ^ k := by
    simp only [linProd,w,Fintype.prod_prod_type,prod_const,card_univ,Fintype.card_fin]
  rw [← h, sq, ip_gram w (A := copies A k) (fun _ _ => hv _ _)]
  rfl

/-- Identifies each marked permutation weight, including the two extreme
coefficients, with the corresponding normalized derivative sum. -/
theorem mass_eq (v : I → D → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x)*v j x)
    (k h : ℕ) : mass A k h =
      (K h (linProd v) (linProd v ^ k) (linProd v) (linProd v ^ k)).re := by
  let w : Fin (k+1) × I → D → ℂ := fun x => v x.2
  let b : Fin (k+1) × I → Bool := fun x => decide (x.1 = 0)
  have hm : part b w = linProd v := by
    simp [part, w, b, Fintype.prod_prod_type, linProd]
  have hu : other b w = linProd v ^ k := by
    simp [other, part, w, b, Fintype.prod_prod_type, Fin.prod_univ_succ, linProd]
  have e := marked_wick_aux _ w w b b h rfl rfl
  rw [hm,hu] at e
  rw [e,Complex.re_sum,mass]
  apply sum_congr rfl
  intro σ _
  have he : (∑ i, if b i && b (σ i) then 1 else 0) = hits 0 σ := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp [b, hits]
  rw [he]
  split
  · simp only [mono,copies,Matrix.submatrix_apply,hv,entry,w]
  · rfl

end PateAllOrders.Bargmann

end
