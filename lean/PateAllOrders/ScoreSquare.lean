module

public import PateAllOrders.TiltIBP
public import PateAllOrders.RadialPrimitive

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) (h : E → ℂ)

def Hscore (z : E → ℂ) := conj (P.grad P.p h z)
def flow (z : E → ℂ) := (herm h z * P.Hscore h z).re
def rad (z : E → ℂ) := ‖herm h z‖^2

theorem Hscore_eq (z : E → ℂ) :
    P.Hscore h z = ∑ j, (P.p j : ℂ)*(P.X j h / P.X j z) := by
  simp only [Hscore,grad,map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]

theorem smooth_Hscore {z : E → ℂ} (hz : z ∈ P.Ω) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (P.Hscore h) z := by
  rw [show P.Hscore h = _ from funext (P.Hscore_eq h)]
  exact ContDiffAt.sum fun j _ => contDiffAt_const.mul
    (contDiffAt_const.mul ((smooth_line _).inv (P.X_ne hz j)))

theorem meas_flow : Measurable (P.flow h) := by
  unfold flow Hscore grad X herm dotProduct
  fun_prop

variable [Nonempty I]

theorem L2_Hscore : MemLp (P.Hscore h) 2 P.μ := (P.L2_grad P.p h).star

variable [Nonempty E]

theorem flow_int : Integrable (P.flow h) P.μ :=
  ((P.L2_line h).integrable_mul (P.L2_Hscore h)).re

theorem score_square (hh : herm h h = 1) {K g : ℝ → ℝ} {C D : ℝ}
    (hK : ContDiff ℝ 1 K) (hg : Continuous g) (hd : ∀ x, HasDerivAt K (K x-g x) x)
    (hb : ∀ x, 0 ≤ x → ‖K x‖ ≤ C) (hb' : ∀ x, 0 ≤ x → ‖g x‖ ≤ D) :
    (∫ z, P.flow h z * g (rad h z) ∂P.μ) =
      ∫ z, ‖P.Hscore h z‖^2 * K (rad h z) ∂P.μ := by
  let B := P.Hscore h
  let c (φ : ℝ → ℝ) (z : E → ℂ) : ℂ := φ (rad h z)
  have hr : ContDiff ℝ 1 (rad h) :=
    contDiff_iff_contDiffAt.mpr fun _ => (smooth_line _).norm_sq ℂ
  have hk : MemLp (c K) ⊤ P.μ := MemLp.of_bound
    (Complex.continuous_ofReal.comp (hK.continuous.comp hr.continuous)).aestronglyMeasurable C
      (Eventually.of_forall fun z => by simpa [c] using hb (rad h z) (sq_nonneg _))
  have hF (z) (hz : z ∈ P.Ω) : ContDiffAt ℝ 1 (fun y => B y * c K y) z :=
    (P.smooth_Hscore h hz).mul (smooth_cast (hK.comp hr).contDiffAt)
  have hb2 := P.L2_Hscore h
  have h1 : Integrable (fun z => ((‖B z‖^2 * K (rad h z) : ℝ) : ℂ)) P.μ :=
    (((memLp_two_iff_integrable_sq_norm hb2.aestronglyMeasurable).mp hb2).mul_bdd
      (hK.continuous.comp hr.continuous).aestronglyMeasurable
      (Eventually.of_forall fun _ => hb _ (sq_nonneg _))).ofReal
  have h2 : Integrable (fun z => herm h z*B z*c g z) P.μ :=
    ((P.L2_line h).integrable_mul hb2).mul_bdd
      (Complex.continuous_ofReal.comp (hg.comp hr.continuous)).aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa [c] using hb' (rad h z) (sq_nonneg _))
  have ht := P.ibp h hF (hb2.fun_mul hk) (h1.sub h2) (by
    intro z hz
    have ho := P.potential_hol P.p h hz
    have he : db h (c K) z = ((K (rad h z)-g (rad h z):ℝ):ℂ) * herm h z := by
      unfold c
      rw [db_chain _ (hr.differentiable one_ne_zero z) (hd _)]
      have eq : db h (fun y => (rad h y : ℂ)) z = herm h z := by
        unfold rad
        rw [db_line,hh,map_one,one_mul]
      rw [eq]
    have hc : DifferentiableAt ℝ (c K) z :=
      diff_cast ((hK.comp hr).differentiable one_ne_zero z)
    have hd' : P.drift h z = herm h z - conj (B z) := by simp [B,Hscore,drift]
    have hh' : DifferentiableAt ℂ B z := ho
    rw [db_mul h (hh'.restrictScalars ℝ) hc,db_holo _ hh',he,hd',Pi.sub_apply,
      Complex.ofReal_mul,← norm_square,Complex.star_def,Complex.ofReal_sub]
    unfold c
    ring)
  simp only [Pi.sub_apply] at ht
  rw [integral_sub h1 h2,sub_eq_zero,integral_complex_ofReal] at ht
  have he := congrArg Complex.re ht.symm
  rw [Complex.ofReal_re,← RCLike.re_eq_complex_re,← integral_re h2] at he
  simpa only [flow,B,c,RCLike.re_eq_complex_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] using he

end PateAllOrders.Tilt.Model

end
