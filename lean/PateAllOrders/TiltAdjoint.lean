module

public import PateAllOrders.TiltCore

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)
open scoped InnerProductSpace

variable {f g : (E → ℂ) → ℂ}

def adj (h : E → ℂ) (f : (E → ℂ) → ℂ) (z : E → ℂ) :=
  conj (P.drift h z) * f z - dz h f z

theorem adj_support (h : E → ℂ) : tsupport (P.adj h f) ⊆ tsupport f := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport f)
  by_contra hn
  have he : f =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hn
  apply hz
  simp [adj,dz,he.fderiv_eq,he.eq_of_nhds]

theorem Test.adjoint {P : Model I E} (hf : P.Test 2 f) (h : E → ℂ) :
    P.Test 1 (P.adj h f) :=
  hf.restrict (fun z hz =>
    ((smooth_conj (P.smooth_drift h hz)).mul
      ((hf.smooth z hz).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2))).sub
      (smooth_dz h (k := 1) (hf.smooth z hz))) (P.adj_support _)

theorem Test.adjoint_zero {P : Model I E} (hf : P.Test 1 f) (h : E → ℂ) :
    P.Test 0 (P.adj h f) :=
  hf.restrict (fun z hz =>
    ((smooth_conj (P.smooth_drift h hz)).mul ((hf.smooth z hz).of_le zero_le_one)).sub
      (smooth_dz h (k := 0) (hf.smooth z hz))) (P.adj_support _)

theorem db_adj (h l : E → ℂ) {z : E → ℂ} (hz : z ∈ P.Ω) (hf : ContDiffAt ℝ 2 f z) :
    db h (P.adj l f) z = P.adj l (db h f) z + herm h l * f z := by
  have hh := diff_conj ((P.smooth_drift l hz (k := 1)).differentiableAt one_ne_zero)
  have hg := hf.differentiableAt (by norm_num)
  unfold adj
  rw [db_sub h (hh.fun_mul hg) ((smooth_dz l (k := 1) hf).differentiableAt one_ne_zero),
    db_mul h hh hg,P.commutator h l hz,db_dz h l hf]
  ring

variable [Nonempty I] [Nonempty E]

theorem adjoint_pair (h : E → ℂ)
    (hf : ∀ z ∈ P.Ω, ContDiffAt ℝ 1 f z)
    (hg : ∀ z ∈ P.Ω, ContDiffAt ℝ 1 g z)
    (hf' : MemLp f 2 P.μ) (hg' : MemLp g 2 P.μ)
    (hd : MemLp (db h f) 2 P.μ) (ha : MemLp (P.adj h g) 2 P.μ)
    (hb : MemLp f ⊤ P.μ ∨ MemLp g ⊤ P.μ) :
    ⟪asL2 hd,asL2 hg'⟫_ℂ = ⟪asL2 hf',asL2 ha⟫_ℂ := by
  have h1 : Integrable (fun z => conj (db h f z) * g z) P.μ := hd.star.integrable_mul hg'
  have h2 : Integrable (fun z => conj (f z) * P.adj h g z) P.μ := hf'.star.integrable_mul ha
  rw [inner_as,inner_as,← sub_eq_zero,← integral_sub h1 h2]
  apply (starRingEnd ℂ).injective
  rw [← integral_conj,map_zero]
  have hm : MemLp (fun z => f z * conj (g z)) 2 P.μ := by
    rcases hb with h|h
    · exact h.fun_mul hg'.star
    exact hf'.fun_mul h.star
  refine P.ibp h (fun z hz => (hf z hz).mul (smooth_conj (hg z hz))) hm
    ((h1.sub h2).mono (Complex.continuous_conj.comp_aestronglyMeasurable
      (h1.sub h2).aestronglyMeasurable) (Eventually.of_forall fun _ =>
        (Complex.norm_conj _).le)) ?_
  intro z hz
  have hgf := (hg z hz).differentiableAt one_ne_zero
  rw [db_mul h ((hf z hz).differentiableAt one_ne_zero) (diff_conj hgf),db_conj h hgf]
  simp only [adj,map_sub,map_mul,starRingEnd_self_apply]
  ring

end PateAllOrders.Tilt.Model

end
