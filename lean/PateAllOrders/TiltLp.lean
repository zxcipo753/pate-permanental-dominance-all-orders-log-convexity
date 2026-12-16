module

public import Mathlib

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open scoped InnerProductSpace ComplexConjugate

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {f g : α → ℂ}

def asL2 (hf : MemLp f 2 μ) := hf.toLp f

theorem asL2_ae (hf : MemLp f 2 μ) : ⇑(asL2 hf) =ᵐ[μ] f := hf.coeFn_toLp

theorem asL2_eq (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (he : f =ᵐ[μ] g) :
    asL2 hf = asL2 hg := hf.toLp_congr hg he

theorem asL2_add (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    asL2 (hf.add hg) = asL2 hf + asL2 hg := hf.toLp_add hg

theorem asL2_sub (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    asL2 (hf.sub hg) = asL2 hf - asL2 hg := hf.toLp_sub hg

theorem asL2_mul (hf : MemLp f 2 μ) (c : ℂ) :
    asL2 (hf.const_mul c) = c • asL2 hf := hf.toLp_const_smul c

theorem asL2_sum {J : Type} (s : Finset J) {F : J → α → ℂ}
    (h : ∀ j, MemLp (F j) 2 μ) :
    asL2 (memLp_finsetSum s fun j _ => h j) = ∑ j ∈ s, asL2 (h j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact MemLp.toLp_zero _
  | @insert j s hj ih =>
    rw [sum_insert hj,← ih,← asL2_add]
    exact asL2_eq _ _ (Eventually.of_forall fun _ => sum_insert hj)

theorem inner_as (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪asL2 hf,asL2 hg⟫_ℂ = ∫ z, conj (f z) * g z ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [asL2_ae hf,asL2_ae hg] with z hz hy
  rw [hz,hy,RCLike.inner_apply']

theorem re_as (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (⟪asL2 hf,asL2 hg⟫_ℂ).re = ∫ z, (conj (f z) * g z).re ∂μ := by
  rw [inner_as]
  exact (integral_re (show Integrable (fun z => conj (f z) * g z) μ from
    hf.star.integrable_mul hg)).symm

theorem norm_as (hf : MemLp f 2 μ) :
    ‖asL2 hf‖^2 = ∫ z, ‖f z‖^2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),RCLike.re_eq_complex_re,re_as]
  congr 1
  funext z
  rw [← RCLike.inner_apply',← RCLike.re_eq_complex_re,inner_self_eq_norm_sq]

end PateAllOrders.Tilt

end
