module

public import PateAllOrders.TwoCopies
public import PateAllOrders.SmallRank

@[expose] public section

noncomputable section

namespace PateAllOrders.Cuts

open Finset Equiv Fock
open scoped Matrix Classical ComplexOrder

variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]
variable [DecidableEq I] [DecidableEq K] [DecidableEq D] {A : Matrix I I ℂ}

omit [DecidableEq I] [Fintype I] in
theorem mixed_words (v : I → D → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    (u w : K → I) :
    wick A u w = ∑ a : K → D, ∑ b : K → D,
      (if multiplicity a = multiplicity b then (weight (multiplicity a) : ℂ) else 0) *
        (star (word (v ∘ u) a) * word (v ∘ w) b) := by
  have collapse (a : K → D) := sum_pairs a
    (fun b => star (word (v ∘ u) a) * word (v ∘ w) b)
  simp only [count_pairs, Nat.cast_ite, Nat.cast_zero] at collapse
  unfold wick
  simp_rw [collapse]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  simp only [hv]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  unfold word
  rw [prod_mul_distrib, star_prod]
  change (∏ i, star (v (u i) (a i))) * (∏ i, v (w (σ i)) (a i)) = _
  rw [← Equiv.prod_comp σ (fun i => (v ∘ w) i ((a ∘ σ.symm) i))]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

omit [DecidableEq I] [Fintype I] in
theorem wick_rank (v : I → D → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x)*v j x)
    (u : J → K → I) :
    Matrix.rank (fun i j => wick A (u i) (u j)) ≤
      (Fintype.card D + Fintype.card K - 1).choose (Fintype.card K) := by
  let Y := Sym D (Fintype.card K)
  let f (a : K → D) : Y :=
    (Sym.equivNatSumOfFintype D (Fintype.card K)).symm ⟨multiplicity a, degree_word a⟩
  have eq (a b : K → D) : f a = f b ↔ multiplicity a = multiplicity b := by
    simp only [f, Equiv.apply_eq_iff_eq, Subtype.mk.injEq]
  let L : Matrix J Y ℂ := fun i y =>
    ∑ a : K → D, if f a = y then (weight (multiplicity a) : ℂ) * star (word (v ∘ u i) a) else 0
  let R : Matrix Y J ℂ := fun y j =>
    ∑ b : K → D, if y = f b then word (v ∘ u j) b else 0
  have he : (fun i j => wick A (u i) (u j) : Matrix J J ℂ) = L * R := by
    apply Matrix.ext
    intro i j
    rw [mixed_words v hv, Matrix.mul_apply]
    simp only [L, sum_mul, ite_mul, zero_mul]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_ite_eq_of_mem univ (f a) _ (mem_univ _)]
    unfold R
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    by_cases h : f a = f b
    · rw [ite_eq_left ((eq a b).mp h), ite_eq_left h, mul_assoc]
    · rw [ite_eq_right (mt (eq a b).mpr h), ite_eq_right h, mul_zero]
  rw [he, ← Sym.card_sym_eq_choose (α := D)]
  exact (Matrix.rank_mul_le_left _ _).trans L.rank_le_card_width

theorem trace_square {H : Matrix I I ℂ} (hh : H.IsHermitian) :
    H.trace.re ^ 2 ≤ Fintype.card I * (H^2).trace.re := by
  have he : (H^2).trace.re = ∑ i, ∑ j, ‖H j i‖^2 := by
    rw [pow_two, Matrix.trace, Complex.re_sum]
    apply sum_congr rfl
    intro i _
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    exact sum_congr rfl fun j _ => by rw [← hh.apply i j, norm_square, Complex.ofReal_re]
  rw [he, Matrix.trace, Complex.re_sum]
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => (H i i).re)
  rw [card_univ] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i _
  have h1 : (H i i).re ^ 2 ≤ ‖H i i‖^2 := by
    rw [Complex.sq_norm, sq]
    exact Complex.re_sq_le_normSq _
  exact h1.trans (single_le_sum (f := fun j => ‖H j i‖^2) (fun _ _ => sq_nonneg _) (mem_univ i))

theorem product_trace_bound {B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (A*B).trace.re ^ 2 ≤ A.rank * ((A*B)^2).trace.re ∧ 0 ≤ ((A*B)^2).trace.re := by
  obtain ⟨v,hv⟩ := minimal_gram ha
  let V : Matrix (Fin A.rank) I ℂ := fun k i => v i k
  have hA : A = Vᴴ * V := Matrix.ext hv
  have h := trace_square (hb.mul_mul_conjTranspose_same V).isHermitian
  have ht : (V*B*Vᴴ).trace = (A*B).trace := by
    rw [Matrix.trace_mul_cycle, ← hA]
  have hs : ((V*B*Vᴴ)^2).trace = ((A*B)^2).trace := by
    rw [pow_two, pow_two,
      show V*B*Vᴴ*(V*B*Vᴴ) = (V*B*(Vᴴ*V)*B)*Vᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_cycle, ← hA]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, ← hA]
  rw [ht,hs,Fintype.card_fin] at h
  refine ⟨h, ?_⟩
  rw [← hs]
  exact (Complex.nonneg_iff.mp (((hb.mul_mul_conjTranspose_same V).pow 2).trace_nonneg)).1

def cap (m d k : ℕ) := min (m.choose k)
  (min ((d+k-1).choose k) ((d+m-k-1).choose (m-k)))

theorem purity (ha : A.PosSemidef) {k : ℕ} (hk : k ≤ Fintype.card I) :
    (((Fintype.card I).choose k : ℝ)*P A)^2 ≤
      cap (Fintype.card I) A.rank k * ((cutMatrix A k)^2).trace.re := by
  obtain ⟨v,hv⟩ := minimal_gram ha
  let L := LGram A k
  let R := (RGram A k)ᵀ
  have hl : L.PosSemidef := wick_gram ha left
  have hr : R.PosSemidef := (wick_gram ha (right (I := I) (k := k))).transpose
  obtain ⟨t,hp⟩ := product_trace_bound hl hr
  have t' := (product_trace_bound hr hl).1
  have hh : ((R*L)^2).trace = ((L*R)^2).trace := by
    rw [pow_two, pow_two, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm R, hh] at t'
  have tl : L.rank ≤ ((A.rank+k-1).choose k) := by
    change (Matrix.rank fun i j => wick A (left i) (left j)) ≤ _
    simpa only [Fintype.card_fin] using wick_rank v hv (left (I := I) (k := k))
  have tr : R.rank ≤ (A.rank+Fintype.card I-k-1).choose (Fintype.card I-k) := by
    unfold R
    rw [Matrix.rank_transpose, Nat.add_sub_assoc hk]
    change (Matrix.rank fun i j => wick A (right i) (right j)) ≤ _
    simpa only [Fintype.card_fin] using wick_rank v hv (right (I := I) (k := k))
  have tb : L.rank ≤ (Fintype.card I).choose k := by
    rw [← slice_card]
    exact L.rank_le_card_width
  have te : (L*R).trace.re = ((Fintype.card I).choose k : ℝ)*P A := by
    change (cutMatrix A k).trace.re = _
    rw [cut_trace, ← Complex.ofReal_natCast, real_mul_re]
    rfl
  rw [← te]
  have hcap : min L.rank R.rank ≤ cap (Fintype.card I) A.rank k :=
    le_min ((min_le_left _ _).trans tb)
      (le_min ((min_le_left _ _).trans tl) ((min_le_right _ _).trans tr))
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcap) hp)
  rcases le_total L.rank R.rank with h | h
  · rw [min_eq_left h]; exact t
  · rw [min_eq_right h]; exact t'

end PateAllOrders.Cuts

end
