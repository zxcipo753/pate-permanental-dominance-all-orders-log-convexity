module

public import PateAllOrders.FormGraph

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open scoped InnerProductSpace

theorem asL2_limit {α : Type} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℂ} {f : α → ℂ} (hF : ∀ n, MemLp (F n) 2 μ) (hf : MemLp f 2 μ)
    {B : α → ℝ} (hB : MemLp B 2 μ) (hb : ∀ᵐ z ∂μ, ∀ n, ‖F n z‖ ≤ B z)
    (he : ∀ᵐ z ∂μ, ∀ᶠ n in atTop, F n z = f z) :
    Tendsto (fun n => asL2 (hF n)) atTop (𝓝 (asL2 hf)) := by
  let D (n : ℕ) (z : α) := ‖F n z - f z‖^2
  have hm (n : ℕ) : AEStronglyMeasurable (D n) μ :=
    ((memLp_two_iff_integrable_sq_norm ((hF n).sub hf).aestronglyMeasurable).mp
      ((hF n).sub hf)).aestronglyMeasurable
  have hi := hB.add hf.norm
  have h1 := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi
  have h2 (n : ℕ) : ∀ᵐ z ∂μ, ‖D n z‖ ≤ (B z+‖f z‖)^2 := by
    filter_upwards [hb] with z hz
    unfold D
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hz n) le_rfl)) 2
  have hl : ∀ᵐ z ∂μ, Tendsto (fun n => D n z) atTop (𝓝 0) := by
    filter_upwards [he] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz] with n hn
    simp [D,hn]
  have ht := (tendsto_integral_of_dominated_convergence _ hm h1 h2 hl).sqrt
  rw [integral_zero,Real.sqrt_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine ht.congr (fun n => ?_)
  rw [← asL2_sub,← Real.sqrt_sq (norm_nonneg _),norm_as]
  rfl

namespace Model

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)
open scoped InnerProductSpace
variable [Nonempty I]

theorem graph_limit {F : (E → ℂ) → ℂ} (hm : ∀ j, MemLp (jet F j) 2 P.μ)
    (v : ℕ → P.Core)
    (ht : ∀ j, Tendsto (fun n => asL2 (P.core_mem (v n) j)) atTop (𝓝 (asL2 (hm j)))) :
    ∃ w : P.V, ∀ j, P.ev j w = asL2 (hm j) := by
  let w : P.Product := WithLp.toLp 2 (fun j => asL2 (hm j))
  have ha : Tendsto (fun n => P.graphMap (v n)) atTop (𝓝 w) :=
    ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr ht)
  have hw : w ∈ P.raw.topologicalClosure :=
    mem_closure_of_tendsto ha (Eventually.of_forall fun n => Set.mem_range_self (v n))
  exact ⟨⟨w,hw⟩,fun _ => rfl⟩

end Model

end PateAllOrders.Tilt

end
