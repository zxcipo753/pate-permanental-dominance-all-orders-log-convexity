module

public import PateAllOrders.TiltCore
public import PateAllOrders.VarianceTest

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)
open scoped InnerProductSpace

abbrev Space := Lp ℂ 2 P.μ
abbrev Product := PiLp 2 (fun _ : Option E => P.Space)

def jet (f : (E → ℂ) → ℂ) : Option E → (E → ℂ) → ℂ
  | none => f
  | some k => db (axis k) f

variable [Nonempty I]

theorem core_mem (v : P.Core) (j : Option E) : MemLp (jet v.val j) 2 P.μ := by
  cases j with
  | none => exact v.property.mem
  | some k => exact (v.property.db (k := 1) (axis k)).mem

def graphMap (v : P.Core) : P.Product :=
  WithLp.toLp 2 fun j => asL2 (P.core_mem v j)

theorem graph_add (v w : P.Core) :
    P.graphMap ⟨_,v.property.add w.property⟩ = P.graphMap v + P.graphMap w := by
  apply PiLp.ext
  intro j
  rw [PiLp.add_apply]
  simp only [graphMap,PiLp.toLp_apply,← asL2_add]
  apply asL2_eq
  cases j with
  | none => exact EventuallyEq.rfl
  | some k =>
    exact Eventually.of_forall fun z => db_add _ (v.property.global.differentiable
      (by norm_num) z) (w.property.global.differentiable (by norm_num) z)

theorem graph_mul (v : P.Core) (c : ℂ) :
    P.graphMap ⟨fun z => c*v.val z,v.property.mul (fun _ _ => contDiffAt_const)⟩ =
      c • P.graphMap v := by
  apply PiLp.ext
  intro j
  rw [PiLp.smul_apply]
  simp only [graphMap,PiLp.toLp_apply,← asL2_mul]
  apply asL2_eq
  cases j with
  | none => exact EventuallyEq.rfl
  | some k =>
    exact Eventually.of_forall fun z => db_const_mul _
      (v.property.global.differentiable (by norm_num) z) _

def raw : Submodule ℂ P.Product where
  carrier := Set.range P.graphMap
  zero_mem' := by
    let v : P.Core := ⟨_,P.test_zero⟩
    exact ⟨_,(P.graph_mul v 0).trans (zero_smul _ _)⟩
  add_mem' := by
    rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
    exact ⟨_,P.graph_add v w⟩
  smul_mem' := by
    rintro c _ ⟨v,rfl⟩
    exact ⟨_,P.graph_mul v c⟩

abbrev V := ↥P.raw.topologicalClosure

instance completeV : CompleteSpace P.V :=
  P.raw.isClosed_topologicalClosure.completeSpace_coe

def inc (v : P.Core) : P.V :=
  ⟨P.graphMap v,P.raw.le_topologicalClosure (show P.graphMap v ∈ P.raw from ⟨v,rfl⟩)⟩

def ev (k : Option E) : P.V →L[ℂ] P.Space :=
  (PiLp.proj 2 _ k).comp P.raw.topologicalClosure.subtypeL

def j := P.ev none

theorem ev_inc (v : P.Core) (k : Option E) :
    P.ev k (P.inc v) = asL2 (P.core_mem v k) := rfl

theorem core_dense : DenseRange P.inc := by
  intro v
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hv : v.val ∈ closure (Set.range P.graphMap) := v.property
  obtain ⟨_,⟨w,rfl⟩,hw⟩ := Metric.mem_closure_iff.mp hv ε hε
  exact ⟨P.inc w,⟨w,rfl⟩,hw⟩

theorem V_inner (v w : P.V) :
    ⟪v,w⟫_ℂ = ⟪P.j v,P.j w⟫_ℂ + ∑ k, ⟪P.ev (some k) v,P.ev (some k) w⟫_ℂ := by
  change ⟪v.val,w.val⟫_ℂ = _
  rw [PiLp.inner_apply,Fintype.sum_option]
  rfl

theorem V_norm (v : P.V) :
    ‖v‖^2 = ‖P.j v‖^2 + ∑ k, ‖P.ev (some k) v‖^2 := by
  change ‖v.val‖^2 = _
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option]
  rfl

end PateAllOrders.Tilt.Model

end
