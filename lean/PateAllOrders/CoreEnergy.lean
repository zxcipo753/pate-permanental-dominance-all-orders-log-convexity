module

public import PateAllOrders.PointEnergy
public import PateAllOrders.FormCommutator

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)
open scoped InnerProductSpace

def derVec (v : P.Core) (z : E → ℂ) (k : E) := db (axis k) v.val z
def dens (v : P.Core) (z : E → ℂ) := energy (v.val z) (P.derVec v z)
def bilinear (v w : P.Core) (z : E → ℂ) :=
  pairing (v.val z) (P.derVec v z) (w.val z) (P.derVec w z)

variable [Nonempty I]

omit [Nonempty I] in
theorem rdot_int {f g : (E → ℂ) → ℂ} (hf : MemLp f 2 P.μ) (hg : MemLp g 2 P.μ) :
    Integrable (fun z => rdot (f z) (g z)) P.μ :=
  (hf.star.integrable_mul hg).re

theorem pair_int (v w : P.Core) : Integrable (P.bilinear v w) P.μ := by
  apply Integrable.add
  · exact P.rdot_int v.property.mem w.property.mem
  exact integrable_finsetSum _ fun k _ => P.rdot_int (v.property.db (k := 1) (axis k)).mem
    (w.property.db (k := 1) (axis k)).mem

theorem pair_eq (v w : P.Core) :
    (⟪P.inc v,P.inc w⟫_ℂ).re = ∫ z, P.bilinear v w z ∂P.μ := by
  have h (k : E) (_ : k ∈ univ) :
      Integrable (fun z => rdot (P.derVec v z k) (P.derVec w z k)) P.μ :=
    P.rdot_int (v.property.db (k := 1) (axis k)).mem
      (w.property.db (k := 1) (axis k)).mem
  unfold bilinear pairing
  rw [integral_add (P.rdot_int v.property.mem w.property.mem) (integrable_finsetSum _ h),
    integral_finsetSum _ h,V_inner,Complex.add_re,Complex.re_sum,j_inc,j_inc,re_as]
  exact congrArg (_ + ·) (sum_congr rfl fun k _ =>
    re_as (v.property.db (k := 1) (axis k)).mem (w.property.db (k := 1) (axis k)).mem)

omit [Nonempty I] in
theorem dens_eq (v : P.Core) : P.dens v = P.bilinear v v := by
  funext z
  simp only [dens,energy,bilinear,pairing,rdot_self]

theorem dens_int (v : P.Core) : Integrable (P.dens v) P.μ := by
  rw [dens_eq]
  exact P.pair_int v v

theorem integral_dens (v : P.Core) :
    ‖P.inc v‖^2 = ∫ z, P.dens v z ∂P.μ := by
  rw [dens_eq,← pair_eq]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (P.inc v)).symm

end PateAllOrders.Tilt.Model

end
