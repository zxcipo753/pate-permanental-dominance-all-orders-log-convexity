module

public import PateAllOrders.RegularGraph
public import PateAllOrders.GradientFactors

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
open ContinuousLinearMap

theorem core_dir (v : P.Core) (h : E → ℂ) :
    asL2 (v.property.db (k := 1) h).mem =
      ∑ k, conj (h k) • P.ev (some k) (P.inc v) := by
  let F (k : E) (z : E → ℂ) := conj (h k)*db (axis k) v.val z
  have hf (k : E) : MemLp (F k) 2 P.μ :=
    (v.property.db (k := 1) (axis k)).mem.const_mul _
  have he (k : E) : asL2 (hf k) = conj (h k) • P.ev (some k) (P.inc v) :=
    asL2_mul (v.property.db (k := 1) (axis k)).mem _
  simp_rw [← he,← asL2_sum]
  exact asL2_eq _ _ (Eventually.of_forall fun z => db_axes h _ z)

theorem form_equation {w : P.V} {G : P.Space}
    (he : ∀ v : P.Core, ⟪P.inc v,w⟫_ℂ = ⟪P.j (P.inc v),G⟫_ℂ) :
    w = adjoint P.j G := by
  refine (Forms.riesz P.j G).unique ?_ (fun v => adjoint_inner_right P.j v G)
  intro v
  apply P.core_dense.induction_on
    (p := fun y => ⟪y,w⟫_ℂ = ⟪P.j y,G⟫_ℂ) v
  · exact isClosed_eq (continuous_id'.inner (𝕜 := ℂ) (continuous_const (y := w)))
      (P.j.continuous.inner (𝕜 := ℂ) (continuous_const (y := G)))
  exact he

theorem directional_equation [Nonempty E] (h : E → ℂ) (w : P.V) {f : (E → ℂ) → ℂ}
    (hf : ∀ z ∈ P.Ω, ContDiffAt ℝ 1 f z) (hm : MemLp f 2 P.μ)
    (ha : MemLp (P.adj h f) 2 P.μ)
    (hd : ∀ k, P.ev (some k) w = h k • asL2 hm) :
    P.S (P.j w + asL2 ha) = P.j w := by
  have h1 (v : P.Core) : ⟪P.inc v,w⟫_ℂ = ⟪P.j (P.inc v),P.j w + asL2 ha⟫_ℂ := by
    have he := P.adjoint_pair h
      (v.property.lower (by norm_num : (1:WithTop ℕ∞) ≤ 2)).smooth hf v.property.mem hm
      (v.property.db (k := 1) h).mem ha (.inl v.property.mem)
    rw [← P.j_inc] at he
    rw [P.V_inner,inner_add_right]
    rw [← he,core_dir,sum_inner]
    simp only [hd,inner_smul_left,inner_smul_right,starRingEnd_self_apply]
  have hh := P.form_equation h1
  exact congrArg P.j hh.symm

end PateAllOrders.Tilt.Model

end
