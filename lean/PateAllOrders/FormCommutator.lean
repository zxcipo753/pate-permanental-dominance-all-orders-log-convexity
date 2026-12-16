module

public import PateAllOrders.FormGraph
public import PateAllOrders.TiltAdjoint

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)
open scoped InnerProductSpace
variable [Nonempty I]

def testAdj (k : E) (v : P.Core) : P.Space :=
  asL2 (v.property.adjoint (axis k)).mem

theorem j_inc (v : P.Core) : P.j (P.inc v) = asL2 v.property.mem := rfl

theorem d_inc (k : E) (v : P.Core) :
    P.ev (some k) (P.inc v) = asL2 (v.property.db (k := 1) (axis k)).mem := rfl

theorem ev_norm_le (v : P.V) : ‖P.j v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [V_norm]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

variable [Nonempty E]

theorem test_pair (k : E) (v w : P.Core) :
    ⟪P.ev (some k) (P.inc v),P.j (P.inc w)⟫_ℂ =
      ⟪P.j (P.inc v),P.testAdj k w⟫_ℂ :=
  P.adjoint_pair (axis k)
    (v.property.lower (by norm_num : (1:WithTop ℕ∞) ≤ 2)).smooth
    (w.property.lower (by norm_num : (1:WithTop ℕ∞) ≤ 2)).smooth
    v.property.mem w.property.mem (v.property.db (k := 1) (axis k)).mem
    (w.property.adjoint (axis k)).mem (.inr w.property.mem)

theorem closed_pair (k : E) (v : P.V) (w : P.Core) :
    ⟪P.ev (some k) v,P.j (P.inc w)⟫_ℂ = ⟪P.j v,P.testAdj k w⟫_ℂ := by
  apply P.core_dense.induction_on (p := fun x =>
    ⟪P.ev (some k) x,P.j (P.inc w)⟫_ℂ = ⟪P.j x,P.testAdj k w⟫_ℂ) v
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  exact fun x => P.test_pair k x w

theorem adjoint_identity (k l : E) (v w : P.Core) :
    ⟪P.testAdj k v,P.testAdj l w⟫_ℂ =
      herm (axis k) (axis l) * ⟪P.j (P.inc v), P.j (P.inc w)⟫_ℂ +
      ⟪P.ev (some l) (P.inc v),P.ev (some k) (P.inc w)⟫_ℂ := by
  have hv := v.property.lower (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have hw := w.property.db (k := 1) (axis k)
  have hu := w.property.adjoint (axis l)
  have h1 := P.adjoint_pair (axis k) hu.smooth hv.smooth hu.mem hv.mem
    (hu.db (k := 0) (axis k)).mem (v.property.adjoint (axis k)).mem (.inr hv.mem)
  have h2 := P.adjoint_pair (axis l) hv.smooth hw.smooth hv.mem hw.mem
    (v.property.db (k := 1) (axis l)).mem (hw.adjoint_zero (axis l)).mem (.inl hv.mem)
  have he := congrArg (starRingEnd ℂ) h1
  rw [inner_conj_symm,inner_conj_symm] at he
  have ht : asL2 (hu.db (k := 0) (axis k)).mem =
      asL2 (hw.adjoint_zero (axis l)).mem + herm (axis k) (axis l) • asL2 w.property.mem := by
    rw [← asL2_mul,← asL2_add]
    exact asL2_eq _ _ (P.ae.mono fun z hz => P.db_adj _ _ hz (w.property.smooth z hz))
  rw [ht,inner_add_right,inner_smul_right,← h2,add_comm] at he
  exact he.symm

end PateAllOrders.Tilt.Model

end
