module

public import Mathlib

@[expose] public section

noncomputable section

namespace PateAllOrders

open scoped Classical Matrix ComplexOrder
open Equiv Finset

variable {I J D : Type}

def mono {R : Type} [CommSemiring R] [Fintype I] (A : Matrix I I R) (g : Perm I) : R :=
  ∏ i, A i (g i)

theorem perm_eq_sum {R : Type} [CommSemiring R] [Fintype I] [DecidableEq I] (A : Matrix I I R) :
    A.permanent = ∑ g, mono A g :=
  (Matrix.permanent_transpose A).symm

theorem mono_transport [Fintype I] [Fintype J] {A : Matrix I I ℂ}
    {B : Matrix J J ℂ} (e : I ≃ J) (h : ∀ i j, B (e i) (e j) = A i j)
    {p : Perm I} {q : Perm J} (hp : ∀ i, q (e i) = e (p i)) :
    mono B q = mono A p := by
  unfold mono
  rw [← Equiv.prod_comp e (fun i => B i (q i))]
  exact prod_congr rfl fun i _ => by rw [hp, h]

theorem per_transport [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (e : I ≃ J) (h : ∀ i j, B (e i) (e j) = A i j) :
    B.permanent = A.permanent := by
  rw [perm_eq_sum, perm_eq_sum, ← Equiv.sum_comp (Equiv.permCongr e) (mono B)]
  exact sum_congr rfl fun p _ => mono_transport e h (by simp)

open scoped MatrixOrder in
theorem gram_factor [Fintype I] [DecidableEq I] {A : Matrix I I ℂ} (h : A.PosSemidef) :
    ∃ V : Matrix I I ℂ, A = Vᴴ * V :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg

theorem gram_vectors [Fintype I] {A : Matrix I I ℂ} (h : A.PosSemidef) :
    ∃ v : I → I → ℂ, ∀ i j, A i j = ∑ k, star (v i k) * v j k := by
  obtain ⟨V, rfl⟩ := gram_factor h
  exact ⟨fun i k => V k i, fun _ _ => rfl⟩

theorem of_gram [Fintype I] [Fintype D] {A : Matrix I I ℂ} (v : I → D → ℂ)
    (h : ∀ i j, A i j = ∑ k, star (v i k) * v j k) : A.PosSemidef := by
  let V : Matrix D I ℂ := fun k i => v i k
  have he : A = Vᴴ * V := Matrix.ext h
  rw [he]
  exact Matrix.posSemidef_conjTranspose_mul_self V

theorem psd_star [Fintype I] {A : Matrix I I ℂ} (h : A.PosSemidef) :
    (A.map star).PosSemidef := by
  obtain ⟨v, hv⟩ := gram_vectors h
  apply of_gram (fun i k => star (v i k))
  intro i j
  change star (A i j) = _
  rw [hv, star_sum]
  exact sum_congr rfl fun _ _ => by rw [star_mul, mul_comm]

theorem mono_star [Fintype I] (A : Matrix I I ℂ) (g : Perm I) :
    mono (A.map star) g = star (mono A g) :=
  (star_prod univ (fun i => A i (g i))).symm

def word [Fintype I] (v : I → D → ℂ) (w : I → D) : ℂ :=
  ∏ i, v i (w i)

theorem norm_square (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.sq_norm]
  exact Complex.mul_conj z

theorem real_mul_re (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end PateAllOrders

end
