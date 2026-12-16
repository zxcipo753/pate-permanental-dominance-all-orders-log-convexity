module

public import PateAllOrders.Gram

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Equiv Finset
open scoped Classical Matrix ComplexOrder

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]

section

variable [DecidableEq I]

/-- Mixed permanent, the unnormalized inner product of symmetric products. -/
def wick (A : Matrix X X ℂ) (u v : I → X) : ℂ :=
  ∑ σ : Perm I, ∏ i, A (u i) (v (σ i))

/-- A sum over tensors before quotienting words by permutations of their slots. -/
def sym (v : I → X → ℂ) (s : I → X) : ℂ :=
  ∑ g : Perm I, word v (s ∘ g)

theorem sym_pair {D : Type} [Fintype D] (v w : I → D → ℂ) :
    (Fintype.card (Perm I) : ℂ) *
        (∑ σ : Perm I, ∏ i, ∑ k, star (v i k) * w (σ i) k) =
      ∑ s, star (sym v s) * sym w s := by
  let f := fun σ : Perm I => ∏ i, ∑ k, star (v i k) * w (σ i) k
  have hh (g h : Perm I) : f (h⁻¹ * g) =
      ∑ s : I → D, star (word v (s ∘ g)) * word w (s ∘ h) := by
    unfold f
    rw [← Equiv.prod_comp g.symm (fun x => ∑ k, star (v x k) * w ((h⁻¹ * g) x) k)]
    simp only [Perm.mul_apply, Equiv.apply_symm_apply]
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro s _
    unfold word
    rw [prod_mul_distrib, star_prod]
    congr 1
    · rw [← Equiv.prod_comp g (fun x => star (v (g.symm x) (s x)))]
      simp only [Equiv.symm_apply_apply, Function.comp_apply]
    · rw [← Equiv.prod_comp h (fun x => w (h⁻¹ x) (s x))]
      simp only [Perm.inv_def, Equiv.symm_apply_apply, Function.comp_apply]
  have row (h : Perm I) : (∑ g, f (h⁻¹ * g)) = ∑ g, f g :=
    Equiv.sum_comp (Equiv.mulLeft h⁻¹) f
  calc
    _ = ∑ h : Perm I, ∑ g, f (h⁻¹ * g) := by
      change (Fintype.card (Perm I) : ℂ) * (∑ g, f g) = _
      simp only [row, sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ h : Perm I, ∑ s : I → D, star (sym v s) * word w (s ∘ h) := by
      apply sum_congr rfl
      intro h _
      simp only [hh, sym, star_sum, sum_mul]
      exact sum_comm
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun s _ => (mul_sum _ _ _).symm

theorem wick_gram {A : Matrix X X ℂ} (ha : A.PosSemidef) (u : J → I → X) :
    Matrix.PosSemidef (fun i j => wick A (u i) (u j)) := by
  obtain ⟨v,hv⟩ := gram_vectors ha
  let w (i : J) := sym (v ∘ u i)
  let d := Fintype.card (Perm I)
  have hd : 0 < (d : ℝ) := by unfold d; positivity
  have e (i j : J) :
      (d : ℂ) * wick A (u i) (u j) = ∑ s, star (w i s) * w j s := by
    simp only [wick, hv]
    exact sym_pair (v ∘ u i) (v ∘ u j)
  apply of_gram (fun i s => w i s / (Real.sqrt d : ℂ))
  intro i j
  have hs : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = d := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd.le, Complex.ofReal_natCast]
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc : star (Real.sqrt d : ℂ) = (Real.sqrt d : ℂ) := by simp
  simp only [star_div₀, hc, div_mul_div_comm, hs, ← sum_div]
  rw [← e, mul_comm (d : ℂ), mul_div_cancel_right₀ _ hn]

omit [Fintype X] in
theorem wick_permanent (A : Matrix X X ℂ) (u v : I → X) :
    wick A u v = (A.submatrix u v).permanent := by
  rw [wick, perm_eq_sum]
  rfl

def put (i : X) (u : I → X) : Option I → X
  | none => i
  | some a => u a

def marker (A : Matrix X X ℂ) : Matrix (Option X) (Option X) ℂ :=
  fun x y => match x, y with
    | none, none => 1
    | some i, some j => A i j
    | _, _ => 0

theorem marker_psd {A : Matrix X X ℂ} (ha : A.PosSemidef) : (marker A).PosSemidef := by
  obtain ⟨v,hv⟩ := gram_vectors ha
  let w : Option X → Option X → ℂ := fun i k => match i, k with
    | none, none => 1
    | some a, some b => v a b
    | _, _ => 0
  apply of_gram w
  intro i j
  cases i <;> cases j <;> simp [Fintype.sum_option, w, marker, hv]

def hole (u : I → X) (a : I) (i : I) := if i = a then none else some (u i)

def extend (p : Option I × Perm I) : Perm (Option I) :=
  (Equiv.optionCongr p.2) * Equiv.swap none p.1

theorem extend_bijective : Function.Bijective (extend (I := I)) := by
  have hi : Function.Injective (extend (I := I)) := by
    rintro ⟨a,g⟩ ⟨b,h⟩ he
    have eq : a = b := by
      apply (extend (a,g)).injective
      have ha : extend (a,g) a = none := by simp [extend]
      rw [ha, he]
      simp [extend]
    subst b
    have hg : (Equiv.optionCongr g : Perm (Option I)) = Equiv.optionCongr h :=
      mul_right_cancel (show (Equiv.optionCongr g : Perm (Option I)) * Equiv.swap none a =
        Equiv.optionCongr h * Equiv.swap none a from he)
    have : g = h := by
      ext i
      exact Option.some.inj (Equiv.congr_fun hg (some i))
    rw [this]
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨hi, by simp [Fintype.card_perm, Nat.factorial_succ]⟩

omit [Fintype X] in
theorem wick_put (A : Matrix X X ℂ) (i : X) (u v : I → X) :
    wick A (put i u) (put i v) = A i i * wick A u v +
      ∑ a, ∑ b, A (u a) i * A i (v b) * wick (marker A) (hole u a) (hole v b) := by
  let e := Equiv.ofBijective (extend (I := I)) extend_bijective
  unfold wick
  rw [← Equiv.sum_comp e (fun σ => ∏ x, A (put i u x) (put i v (σ x))),
    Fintype.sum_prod_type, Fintype.sum_option]
  congr 1
  · rw [mul_sum]
    apply sum_congr rfl
    intro g _
    simp [e, extend, Fintype.prod_option, put]
  · apply sum_congr rfl
    intro a _
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro g _
    rw [sum_eq_single (g a)]
    · rw [Fintype.prod_option, ← mul_prod_erase _ _ (mem_univ a),
        ← mul_prod_erase _ (fun x => marker A (hole u a x) (hole v (g a) (g x))) (mem_univ a)]
      have he : e (some a,g) none = some (g a) := by simp [e, extend]
      have hf : e (some a,g) (some a) = none := by simp [e, extend]
      rw [he, hf]
      have rem : (∏ x ∈ univ.erase a, A (put i u (some x)) (put i v (e (some a,g) (some x)))) =
          ∏ x ∈ univ.erase a, marker A (hole u a x) (hole v (g a) (g x)) := by
        apply prod_congr rfl
        intro x hx
        have hn := (mem_erase.mp hx).1
        have hs := Equiv.swap_apply_of_ne_of_ne (show some x ≠ none by simp)
          (show some x ≠ some a by simpa using hn)
        simp [e, extend, hs, put, hole, hn, marker]
      rw [rem]
      have hm : marker A (hole u a a) (hole v (g a) (g a)) = 1 := by simp [hole, marker]
      rw [hm, one_mul]
      simp only [put]
      ring
    · intro b _ hb
      have zero : (∏ x, marker A (hole u a x) (hole v b (g x))) = 0 :=
        prod_eq_zero (mem_univ a) (by simp [hole, Ne.symm hb, marker])
      rw [zero, mul_zero]
    · exact fun h => (h (mem_univ _)).elim

end

def form (M : Matrix I I ℂ) (c : I → ℂ) : ℝ :=
  (∑ i, ∑ j, star (c i) * c j * M i j).re

theorem form_pos {M : Matrix I I ℂ} (hm : M.PosSemidef) (c : I → ℂ) : 0 ≤ form M c := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hm).2 c
  have e : form M c = (star c ⬝ᵥ (M *ᵥ c)).re := by
    unfold form Matrix.mulVec dotProduct
    simp only [Pi.star_apply, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e]
  exact (Complex.nonneg_iff.mp h).1

section

variable [DecidableEq I]

def removed (A : Matrix X X ℂ) (u : I → X) : Matrix I I ℂ :=
  fun a b => wick (marker A) (hole u a) (hole u b)

theorem removed_psd {A : Matrix X X ℂ} (ha : A.PosSemidef) (u : I → X) : (removed A u).PosSemidef :=
  wick_gram (marker_psd ha) (hole u)

end

end PateAllOrders.Fock

namespace PateAllOrders

open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

theorem permanent_nonneg (h : A.PosSemidef) : 0 ≤ A.permanent := by
  have hs := Fock.wick_gram h (fun _ : Unit => (id : I → I))
  have hh : 0 ≤ Fock.wick A id id := hs.diag_nonneg (i := ())
  rw [perm_eq_sum]
  exact hh

theorem permanent_re_nonneg (h : A.PosSemidef) : 0 ≤ A.permanent.re :=
  (Complex.nonneg_iff.mp (permanent_nonneg h)).1

theorem permanent_im_eq_zero (h : A.PosSemidef) : A.permanent.im = 0 :=
  (Complex.nonneg_iff.mp (permanent_nonneg h)).2.symm

end PateAllOrders

end
