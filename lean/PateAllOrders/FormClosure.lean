module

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
variable [Nonempty I]

theorem test_total (f : P.Space) (hf : ∀ v : P.Core, ⟪P.j (P.inc v),f⟫_ℂ = 0) :
    f = 0 := by
  have hi := (Lp.memLp f).integrable (by norm_num)
  have h : ∀ᵐ z ∂P.μ, z ∈ P.Ω → f z = 0 := by
    refine P.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hi.integrableOn.locallyIntegrableOn) ?_
    intro g hg hk hs
    have ht : P.Test 2 (fun z => (g z : ℂ)) :=
      ⟨fun _ _ => smooth_cast (hg.of_le (by norm_num)).contDiffAt,
        hk.comp_left Complex.ofReal_zero,
        Set.Subset.trans (closure_mono (show Function.support (fun z => (g z : ℂ)) ⊆
          Function.support g from fun _ hz e => hz (by simp [e]))) hs⟩
    have he := hf ⟨_,ht⟩
    rw [P.j_inc,L2.inner_def] at he
    refine (integral_congr_ae ?_).trans he
    filter_upwards [asL2_ae (ht.mem (p := 2))] with z hz
    change (asL2 ht.mem) z = (g z : ℂ) at hz
    rw [RCLike.inner_apply',Complex.real_smul]
    simp only [hz,Complex.conj_ofReal]
  refine Lp.ext ?_
  filter_upwards [h,P.ae,Lp.coeFn_zero ℂ 2 P.μ] with z hz hw h0
  exact (hz hw).trans h0.symm

theorem dense_form : DenseRange P.j := by
  let S := P.j.range.topologicalClosure
  have hc : IsClosed (S : Set P.Space) := P.j.range.isClosed_topologicalClosure
  let hC : CompleteSpace S := hc.completeSpace_coe
  have he : S = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff]
    refine (Submodule.eq_bot_iff _).mpr fun f hf => P.test_total f ?_
    intro v
    exact (S.mem_orthogonal f).mp hf _ (P.j.range.le_topologicalClosure
      (show P.j (P.inc v) ∈ P.j.range from ⟨_,rfl⟩))
  intro f
  change f ∈ S
  rw [he]
  exact Submodule.mem_top

theorem closable [Nonempty E] : Function.Injective P.j := by
  apply (injective_iff_map_eq_zero P.j).mpr
  intro v hv
  apply Subtype.ext
  apply PiLp.ext
  intro j
  change P.ev j v = 0
  cases j with
  | none => exact hv
  | some k =>
    apply P.test_total
    intro w
    rw [inner_eq_zero_symm,P.closed_pair,hv,inner_zero_left]

end PateAllOrders.Tilt.Model

end
