module

public import PateAllOrders.Dbar
public import PateAllOrders.TiltModel

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate
section

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {z : H} {k : WithTop ℕ∞}

theorem smooth_cast {f : H → ℝ} (hf : ContDiffAt ℝ k f z) :
    ContDiffAt ℝ k (fun x => (f x : ℂ)) z :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp _ hf

theorem diff_cast {f : H → ℝ} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun x => (f x : ℂ)) z :=
  Complex.ofRealCLM.differentiableAt.comp _ hf

theorem smooth_conj {f : H → ℂ} (hf : ContDiffAt ℝ k f z) :
    ContDiffAt ℝ k (fun x => conj (f x)) z :=
  Complex.conjCLE.contDiff.contDiffAt.comp _ hf

theorem diff_conj {f : H → ℂ} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun x => conj (f x)) z :=
  Complex.conjCLE.differentiableAt.comp _ hf

theorem db_sq {f : H → ℂ} (v : H) (hf : DifferentiableAt ℂ f z) :
    db v (fun x => ((‖f x‖^2 : ℝ) : ℂ)) z = conj (fderiv ℂ f z v)*f z := by
  have he : (fun x => ((‖f x‖^2 : ℝ) : ℂ)) = fun x => conj (f x)*f x :=
    funext fun _ => (norm_square _).symm
  have h := hf.restrictScalars ℝ
  rw [he,db_mul v (diff_conj h) h,db_conj v h,db_holo v hf,dz_holo v hf,mul_zero,zero_add]

end

variable {E : Type} [Fintype E] (v h : E → ℂ) {z : E → ℂ}

theorem hol : DifferentiableAt ℂ (herm v) z := by
  unfold herm dotProduct
  fun_prop

theorem smooth_line {k : WithTop ℕ∞} : ContDiffAt ℝ k (herm v) z := by
  unfold herm dotProduct
  fun_prop

theorem fderiv_line : fderiv ℂ (herm v) z h = herm v h := by
  let L : (E → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := herm v
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun c y => herm_smul_right c v y }
  exact DFunLike.congr_fun L.toContinuousLinearMap.hasFDerivAt.fderiv h

theorem db_line : db h (fun x => ((‖herm v x‖^2 : ℝ) : ℂ)) z =
    conj (herm v h) * herm v z := by rw [db_sq h (hol v),fderiv_line]

theorem db_radius :
    db h (fun x => (radiusSq x : ℂ)) z = herm h z := by
  have he : (fun x : E → ℂ => (radiusSq x : ℂ)) =
      fun x => ∑ j, ((‖x j‖^2 : ℝ) : ℂ) := by simp only [radiusSq,Complex.ofReal_sum]
  rw [he,db_sum h (fun i _ => diff_cast (DifferentiableAt.norm_sq ℂ (by fun_prop)))]
  apply sum_congr rfl
  intro j _
  rw [db_sq h (by fun_prop : DifferentiableAt ℂ (fun x : E → ℂ => x j) z)]
  have hder := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : E => ℂ) j).hasFDerivAt
    (x := z)).fderiv
  exact congrArg (fun a => conj a * z j) (DFunLike.congr_fun hder h)

variable {I : Type} [Fintype I] (P : Model I E)

theorem Model.smooth_u (i : I) {k : WithTop ℕ∞} : ContDiffAt ℝ k (P.u i) z :=
  (smooth_line _).norm_sq ℂ

theorem Model.db_u (i : I) : db h (fun x => (P.u i x : ℂ)) z =
    conj (P.X i h) * P.X i z := db_line _ _

theorem Model.db_radial (i : I) {φ : ℝ → ℝ} {p : ℝ}
    (hφ : HasDerivAt φ p (P.u i z)) :
    db h (fun x => (φ (P.u i x) : ℂ)) z = (p:ℂ) * (conj (P.X i h) * P.X i z) := by
  rw [db_chain h ((P.smooth_u i (k := 1)).differentiableAt one_ne_zero) hφ,P.db_u]

end PateAllOrders.Tilt

end
