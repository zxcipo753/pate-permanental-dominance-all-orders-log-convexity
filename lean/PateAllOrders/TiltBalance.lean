module

public import PateAllOrders.TiltIBP

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)

theorem balance [Nonempty I] [Nonempty E] (h : E → ℂ) {f g k : (E → ℂ) → ℂ}
    {g' k' : (E → ℂ) → ℝ}
    (hf : ∀ z ∈ P.Ω, ContDiffAt ℝ 1 f z) (hf2 : MemLp f 2 P.μ)
    (hg : Integrable g P.μ) (hk : Integrable k P.μ)
    (he : ∀ z ∈ P.Ω, db h f z - P.drift h z*f z = g z - k z)
    (hg' : ∀ z ∈ P.Ω, (g z).re = g' z) (hk' : ∀ z ∈ P.Ω, (k z).re = k' z) :
    (∫ z, g' z ∂P.μ) = ∫ z, k' z ∂P.μ := by
  have ht := P.ibp h hf hf2 (hg.sub hk) he
  rw [integral_sub' hg hk,sub_eq_zero] at ht
  have he' := congrArg (RCLike.re (K := ℂ)) ht
  rw [← integral_re hg,← integral_re hk] at he'
  exact (integral_congr_ae (P.ae.mono hg')).symm.trans
    (he'.trans (integral_congr_ae (P.ae.mono hk')))

variable (i : I)

def test (φ : ℝ → ℝ) (z : E → ℂ) : ℂ := (P.X i z)⁻¹ * (φ (P.u i z) : ℂ)

theorem test_smooth {φ : ℝ → ℝ} (hc : ∀ x, 0 < x → ContDiffAt ℝ 1 φ x)
    (z : E → ℂ) (hz : z ∈ P.Ω) : ContDiffAt ℝ 1 (P.test i φ) z :=
  ((smooth_line _).inv (P.X_ne hz i)).mul
    (smooth_cast ((hc _ (P.u_pos hz i)).comp _ (P.smooth_u i)))

theorem db_test {φ : ℝ → ℝ} {z : E → ℂ} (hz : z ∈ P.Ω) {p : ℝ}
    (hd : HasDerivAt φ p (P.u i z)) : db (P.n i) (P.test i φ) z = p := by
  have hu := (P.smooth_u i (k := 1) (z := z)).differentiableAt one_ne_zero
  have hφ := diff_cast (hd.differentiableAt.comp z hu)
  have hx := P.X_ne hz i
  have ho : DifferentiableAt ℂ (fun y => (P.X i y)⁻¹) z := (hol _).inv hx
  unfold test
  rw [db_mul _ (ho.restrictScalars ℝ) (by exact hφ :
    DifferentiableAt ℝ (fun x => (φ (P.u i x):ℂ)) z),db_holo _ ho,P.db_radial _ _ hd,
    P.unit,map_one]
  field_simp
  ring

theorem test_L2 [Nonempty I] {φ : ℝ → ℝ} {C : ℝ} (hm : Measurable φ)
    (hb : ∀ x, 0 < x → ‖φ x‖ ≤ C) : MemLp (P.test i φ) 2 P.μ := by
  have hm' : Measurable (fun z => (φ (P.u i z) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (hm.comp (by unfold u X herm dotProduct; fun_prop))
  refine (P.L2_inv i).fun_mul (MemLp.of_bound (p := ⊤) hm'.aestronglyMeasurable C ?_)
  filter_upwards [P.ae] with z hz
  simpa using hb _ (P.u_pos hz i)

end PateAllOrders.Tilt.Model

end
