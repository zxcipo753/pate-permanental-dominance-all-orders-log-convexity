module

public import PateAllOrders.CutoffEnergy

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)

def χ (m : ℕ) (z : E → ℂ) : ℂ := P.cut m z

theorem smooth_χ (m : ℕ) {z : E → ℂ} {k : ℕ∞} :
    ContDiffAt ℝ (k : WithTop ℕ∞) (P.χ m) z :=
  smooth_cast (P.smooth_cut m).contDiffAt

theorem smooth_cut_mul {f : (E → ℂ) → ℂ} {k : ℕ∞}
    (hf : ∀ z ∈ P.Ω, ContDiffAt ℝ (k : WithTop ℕ∞) f z) (m : ℕ) :
    ContDiff ℝ (k : WithTop ℕ∞) (fun z => P.χ m z * f z) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : z ∈ P.Ω
  · exact (P.smooth_χ m).mul (hf z hz)
  have he := notMem_tsupport_iff_eventuallyEq.mp (show z ∉ tsupport (P.cut m)
    from fun h => hz (P.support_cut m h))
  apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [he] with x hx
  simp [χ,hx]

theorem compact_cut_mul (f : (E → ℂ) → ℂ) (m : ℕ) :
    HasCompactSupport (fun z => P.χ m z * f z) :=
  ((P.compact_cut m).comp_left Complex.ofReal_zero).mul_right

theorem ibp_cut (h : E → ℂ) {f G : (E → ℂ) → ℂ}
    (hf : ∀ z ∈ P.Ω, ContDiffAt ℝ 1 f z)
    (he : ∀ z ∈ P.Ω, db h f z - P.drift h z*f z = G z) (m : ℕ) :
    (∫ z, P.χ m z * G z + db h (P.χ m) z * f z ∂P.μ) = 0 := by
  let g (z : E → ℂ) := (P.w z : ℂ)*f z
  have hg (z) (hz : z ∈ P.Ω) : ContDiffAt ℝ 1 g z :=
    (smooth_cast (P.smooth_w hz)).mul (hf z hz)
  have ht := integral_db (μ := volume) h (P.smooth_cut_mul (k := 1) hg m)
    (P.compact_cut_mul g m)
  rw [P.integral]
  refine (integral_congr_ae ?_).trans ht
  filter_upwards [P.full] with z hz
  have hw := diff_cast ((P.smooth_w hz (k := 1)).differentiableAt one_ne_zero)
  have hc := (P.smooth_χ m (k := 1) (z := z)).differentiableAt one_ne_zero
  rw [Complex.real_smul,db_mul h hc ((hg z hz).differentiableAt one_ne_zero),← he z hz]
  unfold g
  rw [db_mul h hw ((hf z hz).differentiableAt one_ne_zero),P.db_w h hz]
  ring

theorem ibp [Nonempty I] [Nonempty E] (h : E → ℂ) {f G : (E → ℂ) → ℂ}
    (hf : ∀ z ∈ P.Ω, ContDiffAt ℝ 1 f z) (hf2 : MemLp f 2 P.μ)
    (hG : Integrable G P.μ) (he : ∀ z ∈ P.Ω, db h f z - P.drift h z*f z = G z) :
    (∫ z, G z ∂P.μ) = 0 := by
  obtain ⟨B,hB,hb⟩ := P.db_cut_bound h
  let F (m : ℕ) (z : E → ℂ) := P.χ m z * G z + db h (P.χ m) z * f z
  have hm (m : ℕ) : AEStronglyMeasurable (F m) P.μ := by
    have hχ : Continuous (P.χ m) := continuous_iff_continuousAt.mpr
      fun _ => (P.smooth_χ m (k := 1)).continuousAt
    have hd : Continuous (db h (P.χ m)) := continuous_iff_continuousAt.mpr
      fun _ => (smooth_db h (k := 0) (P.smooth_χ m (k := 1))).continuousAt
    exact (hχ.aestronglyMeasurable.mul hG.aestronglyMeasurable).add
      (hd.aestronglyMeasurable.mul hf2.aestronglyMeasurable)
  have hi := hG.norm.add (hB.integrable_mul hf2.norm)
  have hb' (m : ℕ) : ∀ᵐ z ∂P.μ, ‖F m z‖ ≤ ‖G z‖ + B z * ‖f z‖ := by
    filter_upwards [P.ae] with z hz
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul,χ,Complex.norm_real,Real.norm_of_nonneg (P.cut_nn m z)]
      exact mul_le_of_le_one_left (norm_nonneg _) (P.cut_le m z)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb z hz m) (norm_nonneg _)
  have hl : ∀ᵐ z ∂P.μ, Tendsto (fun m => F m z) atTop (𝓝 (G z)) := by
    filter_upwards [P.ae] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [P.cut_eventual hz,P.db_cut_eventual hz h] with m hm hd
    change db h (P.χ m) z = 0 at hd
    simp [F,hd,χ,hm.eq_of_nhds]
  have ht := tendsto_integral_of_dominated_convergence _ hm hi hb' hl
  have he' (m : ℕ) : (∫ z, F m z ∂P.μ) = 0 := P.ibp_cut h hf he m
  simp only [he'] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end PateAllOrders.Tilt.Model

end
