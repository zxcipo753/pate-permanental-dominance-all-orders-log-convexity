module

public import PateAllOrders.DbarSecond
public import PateAllOrders.TiltIBP
public import PateAllOrders.TiltAxes
public import PateAllOrders.TiltLp

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)

structure Test (k : WithTop ℕ∞) (f : (E → ℂ) → ℂ) : Prop where
  smooth : ∀ z ∈ P.Ω, ContDiffAt ℝ k f z
  compact : HasCompactSupport f
  supp : tsupport f ⊆ P.Ω

abbrev Core := {f // P.Test 2 f}

variable {P} {f g : (E → ℂ) → ℂ} {k l : WithTop ℕ∞}

theorem Test.global (hf : P.Test k f) : ContDiff ℝ k f := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ P.Ω
  · exact hf.smooth z hz
  exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp fun h => hz (hf.supp h))

theorem Test.lower (hf : P.Test k f) (hl : l ≤ k) : P.Test l f :=
  ⟨fun z hz => (hf.smooth z hz).of_le hl, hf.compact,hf.supp⟩

theorem Test.mem [Nonempty I] (hf : P.Test k f) {p : ENNReal} : MemLp f p P.μ :=
  hf.global.continuous.memLp_of_hasCompactSupport hf.compact

theorem Test.db (hf : P.Test (k+1) f) (v : E → ℂ) : P.Test k (db v f) :=
  ⟨fun z hz => smooth_db v (hf.smooth z hz),
    HasCompactSupport.of_support_subset_isCompact hf.compact
      (Set.Subset.trans (subset_tsupport _) (support_db _)),
    (support_db v).trans hf.supp⟩

theorem Test.restrict (hf : P.Test k f) (hg : ∀ z ∈ P.Ω, ContDiffAt ℝ l g z)
    (hs : tsupport g ⊆ tsupport f) : P.Test l g :=
  ⟨hg,HasCompactSupport.of_support_subset_isCompact hf.compact
    (Set.Subset.trans (subset_tsupport _) hs),hs.trans hf.supp⟩

theorem Test.mul (hf : P.Test k f) (hg : ∀ z ∈ P.Ω, ContDiffAt ℝ k g z) :
    P.Test k (fun z => g z * f z) :=
  hf.restrict (fun z hz => (hg z hz).mul (hf.smooth z hz))
    (closure_mono fun _ h => fun e => h (mul_eq_zero_of_right _ e))

theorem Test.add (hf : P.Test k f) (hg : P.Test k g) :
    P.Test k (fun z => f z + g z) := by
  refine ⟨fun z hz => (hf.smooth z hz).add (hg.smooth z hz),hf.compact.add hg.compact,
    Set.Subset.trans ?_ (Set.union_subset hf.supp hg.supp)⟩
  refine closure_minimal (fun z hz => ?_) ((isClosed_tsupport f).union (isClosed_tsupport g))
  by_cases h : f z = 0
  · exact Or.inr (subset_tsupport g (show g z ≠ 0 from fun e => hz (by simp [h,e])))
  exact Or.inl (subset_tsupport f h)

variable (P)

theorem test_zero : P.Test k (fun _ => 0) :=
  ⟨fun _ _ => contDiffAt_const,by simp [HasCompactSupport],by simp⟩

theorem test_cut (m : ℕ) {r : ℕ∞} (hf : ∀ z ∈ P.Ω, ContDiffAt ℝ (r : WithTop ℕ∞) f z) :
    P.Test (r : WithTop ℕ∞) (fun z => P.χ m z * f z) := by
  refine ⟨fun z hz => (smooth_cast ((P.smooth_cut m).contDiffAt)).mul (hf z hz),
    P.compact_cut_mul f m,Set.Subset.trans (closure_mono ?_) (P.support_cut m)⟩
  intro z hz he
  exact hz (by simp [χ,show P.cut m z = 0 from he])

end PateAllOrders.Tilt.Model

end
