module

public import PateAllOrders.Wick

@[expose] public section

noncomputable section

namespace PateAllOrders.Cuts

open Equiv Finset Fock
open scoped Classical Matrix

variable {I J K L X : Type}

def glue (e : K ⊕ L ≃ I) (d : J → (K ⊕ L ≃ I)) (x : J × Perm K × Perm L) : Perm I :=
  (e.symm.trans (Equiv.sumCongr x.2.1 x.2.2)).trans (d x.1)

theorem glue_left (e : K ⊕ L ≃ I) (d : J → (K ⊕ L ≃ I)) (x : J × Perm K × Perm L) (i : I) :
    (e.symm ((glue e d x).symm i)).isLeft = ((d x.1).symm i).isLeft := by
  change (e.symm (e ((Equiv.sumCongr x.2.1 x.2.2).symm ((d x.1).symm i)))).isLeft = _
  rw [Equiv.symm_apply_apply]
  cases (d x.1).symm i <;> rfl

theorem glue_injective (e : K ⊕ L ≃ I) (d : J → (K ⊕ L ≃ I))
    (hd : ∀ a b, (∀ i, ((d a).symm i).isLeft = ((d b).symm i).isLeft) → a = b) :
    Function.Injective (glue e d) := by
  rintro ⟨a,u,v⟩ ⟨b,x,y⟩ h
  have hab : a = b := hd a b fun i => by
    rw [← glue_left e d (a,u,v) i, ← glue_left e d (b,x,y) i, h]
  subst b
  have h1 : u = x := by
    apply Equiv.ext
    intro i
    have h' := Equiv.congr_fun h (e (Sum.inl i))
    simp only [glue, Equiv.trans_apply, Equiv.symm_apply_apply] at h'
    exact Sum.inl.inj ((d a).injective h')
  have h2 : v = y := by
    apply Equiv.ext
    intro i
    have h' := Equiv.congr_fun h (e (Sum.inr i))
    simp only [glue, Equiv.trans_apply, Equiv.symm_apply_apply] at h'
    exact Sum.inr.inj ((d a).injective h')
  rw [h1,h2]

variable [Fintype I] [DecidableEq I] [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]

/-- A Laplace expansion whose partitions are indexed by any finite type of
the right size, provided the left halves distinguish its elements. -/
theorem laplace [Fintype J] (A : Matrix X X ℂ) (u v : I → X) (e : K ⊕ L ≃ I)
    (d : J → (K ⊕ L ≃ I))
    (hd : ∀ a b, (∀ i, ((d a).symm i).isLeft = ((d b).symm i).isLeft) → a = b)
    (hc : Fintype.card J * ((Fintype.card K).factorial * (Fintype.card L).factorial) =
      (Fintype.card I).factorial) :
    wick A u v = ∑ a,
      wick A (fun i => u (e (.inl i))) (fun i => v (d a (.inl i))) *
      wick A (fun j => u (e (.inr j))) (fun j => v (d a (.inr j))) := by
  have bij := (Fintype.bijective_iff_injective_and_card (glue e d)).mpr
    ⟨glue_injective e d hd, by simp only [Fintype.card_prod, Fintype.card_perm, hc]⟩
  let f := Equiv.ofBijective (glue e d) bij
  unfold wick
  rw [← Equiv.sum_comp f (fun σ => ∏ i, A (u i) (v (σ i))), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro g _
  rw [mul_sum]
  apply sum_congr rfl
  intro h _
  rw [← Equiv.prod_comp e (fun i => A (u i) (v (f (a,g,h) i))), Fintype.prod_sum_type]
  simp only [f, Equiv.ofBijective_apply, glue, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

abbrev Slice (I : Type) [Fintype I] (k : ℕ) :=
  ↥(powersetCard k (univ : Finset I))

theorem slice_card (I : Type) [Fintype I] (k : ℕ) :
    Fintype.card (Slice I k) = (Fintype.card I).choose k := by
  rw [Fintype.card_coe, card_powersetCard, card_univ]

variable {k : ℕ}

omit [DecidableEq I] in
theorem size (s : Slice I k) : s.val.card = k := (mem_powersetCard.mp s.property).2

def split (s : Slice I k) : Fin k ⊕ Fin (Fintype.card I-k) ≃ I :=
  let p := fun i => i ∈ s.val
  let l : Fin k ≃ {i // p i} :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe s.val).trans (size s))).symm
  let r : Fin (Fintype.card I-k) ≃ {i // ¬ p i} :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, show Fintype.card {i // p i} = k from
        (Fintype.card_coe s.val).trans (size s)])).symm
  (Equiv.sumCongr l r).trans (Equiv.sumCompl p)

theorem split_left (s : Slice I k) (i : I) :
    ((split s).symm i).isLeft = true ↔ i ∈ s.val := by
  by_cases h : i ∈ s.val
  · simp [split, Equiv.sumCompl_symm_apply_of_pos h, h]
  · simp [split, Equiv.sumCompl_symm_apply_of_neg h, h]

theorem split_sep (s t : Slice I k)
    (h : ∀ i, ((split s).symm i).isLeft = ((split t).symm i).isLeft) : s = t := by
  apply Subtype.ext
  exact Finset.ext fun i => by rw [← split_left s, ← split_left t, h]

def splice (s t : Slice I k) (i : I) : I :=
  Sum.elim (fun j => split s (.inl j)) (fun j => split t (.inr j)) ((split s).symm i)

theorem splice_self (s : Slice I k) : splice s s = id := by
  funext i
  obtain ⟨j,rfl⟩ := (split s).surjective i
  cases j <;> simp [splice]

def left (s : Slice I k) (i : Fin k) := split s (.inl i)
def right (s : Slice I k) (j : Fin (Fintype.card I-k)) := split s (.inr j)

def LGram (A : Matrix I I ℂ) (k : ℕ) : Matrix (Slice I k) (Slice I k) ℂ :=
  fun s t => wick A (left s) (left t)

def RGram (A : Matrix I I ℂ) (k : ℕ) : Matrix (Slice I k) (Slice I k) ℂ :=
  fun s t => wick A (right s) (right t)

theorem splice_wick (A : Matrix I I ℂ) (s t : Slice I k) :
    wick A (splice s t) id = (LGram A k * (RGram A k)ᵀ) s t := by
  have hk : k ≤ Fintype.card I := by rw [← size s]; exact card_le_univ _
  have h := laplace A (splice s t) id (split s) split (fun a b => split_sep a b)
    (by rw [slice_card, Fintype.card_fin, Fintype.card_fin, ← mul_assoc,
      Nat.choose_mul_factorial_mul_factorial hk])
  rw [h, Matrix.mul_apply]
  apply sum_congr rfl
  intro u _
  simp only [splice, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, id_eq,
    Matrix.transpose_apply]
  rfl

end PateAllOrders.Cuts

end
