module

public import PateAllOrders.RadialSign
public import PateAllOrders.TiltBalance

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) (i : I)

theorem test_cross (φ : ℝ → ℝ) (z : E → ℂ) :
    (conj (P.test i φ z)*P.score i z).re = P.cross i z*φ (P.u i z) := by
  simp only [test,A,cross,map_mul,map_inv₀,Complex.conj_ofReal]
  rw [mul_right_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

variable [Nonempty I] [Nonempty E]

omit [Nonempty E] in
theorem test_cross_int {φ : ℝ → ℝ} (ht : MemLp (P.test i φ) 2 P.μ) :
    Integrable (fun z => P.cross i z * φ (P.u i z)) P.μ := by
  simp_rw [← P.test_cross]
  exact (ht.star.integrable_mul (P.L2_score i)).re

theorem radial_first {φ g : ℝ → ℝ}
    (hc : ∀ x, 0 < x → ContDiffAt ℝ 1 φ x)
    (ht : MemLp (P.test i φ) 2 P.μ)
    (hg : Integrable (fun z => g (P.u i z)) P.μ)
    (hd : ∀ x, 0 < x → HasDerivAt φ ((1-P.p i/x)*φ x - g x) x) :
    (∫ z, P.cross i z * φ (P.u i z) ∂P.μ) = ∫ z, g (P.u i z) ∂P.μ := by
  refine P.balance (P.n i) (P.test_smooth i hc) ht
    ((P.L2_score i).star.integrable_mul ht) (show Integrable (fun z => (g (P.u i z) : ℂ)) P.μ from hg.ofReal) ?_ ?_ (fun _ _ => Complex.ofReal_re _)
  · intro z hz
    have hx := P.X_ne hz i
    have hy : conj (P.X i z) ≠ 0 := by simpa using hx
    rw [P.db_test i hz (hd _ (P.u_pos hz i)),P.drift_along,Pi.mul_apply,Pi.star_apply,
      Complex.star_def,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_sub,
      Complex.ofReal_one,Complex.ofReal_div,P.u_cast]
    unfold test A
    field_simp
    ring
  · intro z _
    rw [← P.test_cross,Pi.mul_apply,Pi.star_apply,Complex.star_def]
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring

theorem radial_second {φ g : ℝ → ℝ} {C : ℝ}
    (hc : ∀ x, 0 < x → ContDiffAt ℝ 1 φ x) (hm : Measurable φ)
    (hb : ∀ x, 0 < x → ‖φ x‖ ≤ C) (ht : MemLp (P.test i g) 2 P.μ)
    (hd : ∀ x, 0 < x → HasDerivAt φ (((x-P.p i)*φ x - g x)/x) x) :
    (∫ z, ‖P.score i z‖^2 * φ (P.u i z) ∂P.μ) =
      ∫ z, P.cross i z * g (P.u i z) ∂P.μ := by
  let c (z : E → ℂ) : ℂ := φ (P.u i z)
  have hm' := hm.comp (show Measurable (P.u i) by unfold u X herm dotProduct; fun_prop)
  have hb' := P.ae.mono fun z hz => hb _ (P.u_pos hz i)
  have h2 := P.L2_score i
  have hi := ((memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).mp h2).mul_bdd
    hm'.aestronglyMeasurable hb'
  have hc' (z) (hz : z ∈ P.Ω) : ContDiffAt ℝ 1 c z :=
    smooth_cast ((hc _ (P.u_pos hz i)).comp z (P.smooth_u i))
  have hh : MemLp c ⊤ P.μ := MemLp.of_bound
    (P.meas_on fun z hz => (hc' z hz).continuousAt) C
    (by simpa [c] using hb')
  refine P.balance (P.n i) (fun z hz => (P.smooth_score i hz).mul (hc' z hz))
    (h2.fun_mul hh) (show Integrable (fun z => ((‖P.score i z‖^2 * φ (P.u i z):ℝ):ℂ)) P.μ from hi.ofReal)
    (ht.star.integrable_mul h2) ?_
    (fun _ _ => Complex.ofReal_re _) (fun z _ => P.test_cross i g z)
  intro z hz
  have hx := P.X_ne hz i
  have hy : conj (P.X i z) ≠ 0 := by simpa using hx
  have ho := P.score_hol i hz
  rw [db_mul _ (ho.restrictScalars ℝ) ((hc' z hz).differentiableAt one_ne_zero),db_holo _ ho,
    drift_along,Pi.mul_apply,Pi.star_apply,Complex.star_def]
  unfold c test
  rw [P.db_radial _ _ (hd _ (P.u_pos hz i)),P.unit,map_one,Complex.ofReal_div,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_mul,
    ← norm_square,Complex.star_def,map_mul,map_inv₀,Complex.conj_ofReal]
  simp only [P.u_cast i z,A]
  field_simp
  ring

end PateAllOrders.Tilt.Model

end
