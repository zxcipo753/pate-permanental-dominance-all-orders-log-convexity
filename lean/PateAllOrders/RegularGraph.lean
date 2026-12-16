module

public import PateAllOrders.GraphLimit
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
variable [Nonempty E] {f : (E → ℂ) → ℂ}

theorem cut_jet_limit (hf : ∀ z ∈ P.Ω, ContDiffAt ℝ 2 f z)
    (hm : ∀ j, MemLp (jet f j) 2 P.μ)
    {C : ℝ} (hc : ∀ z ∈ P.Ω, ‖f z‖ ≤ C) (j : Option E) :
    let v (m : ℕ) : P.Core := ⟨_,P.test_cut m (r := 2) hf⟩
    Tendsto (fun m => asL2 (P.core_mem (v m) j)) atTop (𝓝 (asL2 (hm j))) := by
  intro v
  have he : ∀ᵐ z ∂P.μ, ∀ᶠ m in atTop, jet (v m).val j z = jet f j z := by
    filter_upwards [P.ae] with z hz
    filter_upwards [P.cut_eventual hz] with m hm'
    have h : (v m).val =ᶠ[𝓝 z] f := by
      filter_upwards [hm'] with x hx
      change P.χ m x * f x = _
      simp [χ,hx]
    cases j with
    | none => exact h.eq_of_nhds
    | some k => exact db_congr _ h
  have ht (m : ℕ) (z) : ‖P.χ m z‖ ≤ 1 := by
    rw [χ,Complex.norm_real,Real.norm_of_nonneg (P.cut_nn m z)]
    exact P.cut_le m z
  cases j with
  | none =>
    refine asL2_limit _ _ (hm none).norm ?_ he
    exact Eventually.of_forall fun z m => by
      change ‖P.χ m z*f z‖ ≤ ‖f z‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ht m z)
  | some k =>
    obtain ⟨B,hB,hb⟩ := P.db_cut_bound (axis k)
    refine asL2_limit _ _ ((hm (some k)).norm.add (hB.mul_const C)) ?_ he
    filter_upwards [P.ae] with z hz
    intro m
    change ‖db (axis k) (fun y => P.χ m y * f y) z‖ ≤ ‖db (axis k) f z‖+B z*C
    rw [db_mul _ ((P.smooth_χ m (k := 1)).differentiableAt one_ne_zero)
      ((hf z hz).differentiableAt (by norm_num))]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ht m z)
    rw [norm_mul]
    exact mul_le_mul (hb z hz m) (hc z hz) (norm_nonneg _) ((norm_nonneg _).trans (hb z hz m))

theorem regular_graph (hf : ∀ z ∈ P.Ω, ContDiffAt ℝ 2 f z)
    (hf' : MemLp f 2 P.μ) (hd : ∀ k, MemLp (db (axis k) f) 2 P.μ)
    {C : ℝ} (hc : ∀ z ∈ P.Ω, ‖f z‖ ≤ C) :
    ∃ w : P.V, P.j w = asL2 hf' ∧ ∀ k, P.ev (some k) w = asL2 (hd k) := by
  have hm (j : Option E) : MemLp (jet f j) 2 P.μ := by
    cases j with
    | none => exact hf'
    | some k => exact hd k
  obtain ⟨w,hw⟩ := P.graph_limit hm (fun m => ⟨_,P.test_cut m (r := 2) hf⟩)
    (P.cut_jet_limit hf hm hc)
  exact ⟨w,hw none,fun k => hw (some k)⟩

end PateAllOrders.Tilt.Model

end
