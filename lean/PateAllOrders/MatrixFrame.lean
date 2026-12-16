module

public import PateAllOrders.TiltAxes

@[expose] public section

noncomputable section

namespace PateAllOrders.Resolvent

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Matrix PateAllOrders.Tilt
open scoped Matrix ComplexOrder ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E]

theorem adjoint (M : Matrix I E ℂ) (x : I → ℂ) (y : E → ℂ) :
    herm (Mᴴ *ᵥ x) y = herm x (M *ᵥ y) := by
  rw [herm,star_mulVec,conjTranspose_conjTranspose,herm,dotProduct_mulVec]

theorem forward (M : Matrix I E ℂ) (x : E → ℂ) (y : I → ℂ) :
    herm (M *ᵥ x) y = herm x (Mᴴ *ᵥ y) := by
  rw [herm,star_mulVec,herm,dotProduct_mulVec]

theorem radius_one : radiusSq (1 : I → ℂ) = Fintype.card I := by simp [radiusSq]

theorem radius_basis (i : I) : radiusSq (axis i) = 1 := by
  rw [radiusSq,sum_eq_single i]
  · simp [axis]
  · intro j _ h
    simp [axis,h]
  · simp

omit [Fintype I] in
theorem column (M : Matrix I E ℂ) (i : E) : M *ᵥ axis i = fun j => M j i := by
  ext j
  simp [Matrix.mulVec,dotProduct,axis]

variable [DecidableEq I]

structure Frame (A : Matrix I E ℂ) where
  U : Matrix I I ℂ
  left : Uᴴ * U = 1
  right : U * Uᴴ = 1
  L : I → ℝ
  nn : ∀ j, 0 ≤ L j
  spectral : A * Aᴴ = U * diagonal (fun j => (L j : ℂ)) * Uᴴ

def decompose (A : Matrix I E ℂ) : Frame A :=
  let h := posSemidef_self_mul_conjTranspose A
  let V := h.isHermitian.eigenvectorUnitary
  ⟨V.val,V.property.1,V.property.2,h.isHermitian.eigenvalues,
    h.eigenvalues_nonneg,h.isHermitian.spectral_theorem⟩

namespace Frame

variable {A : Matrix I E ℂ} (F : Frame A)

def coords (x : I → ℂ) := F.Uᴴ *ᵥ x
def weight (x : I → ℂ) (j : I) := ‖F.coords x j‖^2

theorem undo (x : I → ℂ) : F.U *ᵥ F.coords x = x := by
  rw [coords,mulVec_mulVec,F.right,one_mulVec]

theorem extract (c : I → ℂ) : F.coords (F.U *ᵥ c) = c := by
  rw [coords,mulVec_mulVec,F.left,one_mulVec]

theorem isometry (c : I → ℂ) : radiusSq (F.U *ᵥ c) = radiusSq c := by
  apply Complex.ofReal_injective
  rw [← herm_self,forward,mulVec_mulVec,F.left,one_mulVec,herm_self]

theorem parseval (x : I → ℂ) : ∑ j, F.weight x j = radiusSq x := by
  change radiusSq (F.coords x) = _
  rw [← F.isometry,F.undo]

theorem action (x : I → ℂ) :
    F.coords ((A * Aᴴ) *ᵥ x) = fun j => (F.L j : ℂ)*F.coords x j := by
  rw [F.spectral,← mulVec_mulVec,← mulVec_mulVec,F.extract]
  exact funext (mulVec_diagonal _ _)

theorem diagonalize (c : I → ℂ) :
    (A * Aᴴ) *ᵥ F.U *ᵥ c = F.U *ᵥ (fun j => (F.L j : ℂ)*c j) := by
  rw [← F.undo ((A * Aᴴ) *ᵥ F.U *ᵥ c),F.action,F.extract]

theorem pair (x : I → ℂ) (c : I → ℂ) :
    herm x (F.U *ᵥ c) = herm (F.coords x) c :=
  (adjoint F.U x c).symm

theorem quadratic (x : I → ℂ) (r : I → ℝ) :
    herm x (F.U *ᵥ (fun j => (r j : ℂ)*F.coords x j)) =
      ((∑ j, F.weight x j * r j : ℝ) : ℂ) := by
  rw [F.pair,Complex.ofReal_sum,herm,dotProduct]
  refine sum_congr rfl fun j _ => ?_
  rw [Pi.star_apply,weight,Complex.ofReal_mul,← norm_square]
  ring

end Frame

end PateAllOrders.Resolvent

end
