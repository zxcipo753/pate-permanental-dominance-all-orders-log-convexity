module

public import PateAllOrders.DbarCompact

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open scoped ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} (v w : E) {z : E}

theorem db_const_mul (hf : DifferentiableAt ℝ f z) (a : ℂ) :
    db v (fun x => a*f x) z = a*db v f z := by
  rw [db_mul v (differentiableAt_const _) hf,db_const,zero_mul,add_zero]

theorem dz_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz v (fun x => f x * g x) z = f z * dz v g z + dz v f z * g z := by
  simp only [dz,fderiv_fun_mul hf hg,_root_.add_apply,
    _root_.smul_apply,smul_eq_mul]
  ring

theorem dz_const_mul (hf : DifferentiableAt ℝ f z) (a : ℂ) :
    dz v (fun x => a*f x) z = a*dz v f z := by
  rw [dz_mul v (differentiableAt_const _) hf]
  simp [dz]

theorem d_partial (hf : ContDiffAt ℝ 2 f z) :
    fderiv ℝ (fun x => fderiv ℝ f x v) z w = fderiv ℝ (fderiv ℝ f) z w v := by
  have h := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [fderiv_clm_apply h (differentiableAt_const _)]
  simp

theorem d_db (hf : ContDiffAt ℝ 2 f z) :
    fderiv ℝ (db v f) z w =
      (fderiv ℝ (fderiv ℝ f) z w v + Complex.I * fderiv ℝ (fderiv ℝ f) z w (Complex.I • v))/2 := by
  have h (u : E) := ((hf.fderiv_right (m := 1) le_rfl).clm_apply
    (contDiffAt_const (c := u))).differentiableAt one_ne_zero
  unfold db
  simp only [div_eq_mul_inv]
  rw [fderiv_mul_const ((h v).fun_add ((h _).const_mul _)),
    fderiv_fun_add (h v) ((h _).const_mul _),fderiv_const_mul (h _)]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,d_partial _ _ hf]
  ring

theorem d_dz (hf : ContDiffAt ℝ 2 f z) :
    fderiv ℝ (dz v f) z w =
      (fderiv ℝ (fderiv ℝ f) z w v - Complex.I * fderiv ℝ (fderiv ℝ f) z w (Complex.I • v))/2 := by
  have h (u : E) := ((hf.fderiv_right (m := 1) le_rfl).clm_apply
    (contDiffAt_const (c := u))).differentiableAt one_ne_zero
  unfold dz
  simp only [div_eq_mul_inv]
  rw [fderiv_mul_const ((h v).fun_sub ((h _).const_mul _)),
    fderiv_fun_sub (h v) ((h _).const_mul _),fderiv_const_mul (h _)]
  simp only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul,d_partial _ _ hf]
  ring

theorem db_dz (hf : ContDiffAt ℝ 2 f z) : db v (dz w f) z = dz w (db v f) z := by
  have h := (hf.isSymmSndFDerivAt (by simp)).eq
  conv_lhs => rw [db]
  conv_rhs => rw [dz]
  rw [d_dz _ _ hf,d_dz _ _ hf,d_db _ _ hf,d_db _ _ hf,
    h v w,h v (Complex.I • w),h (Complex.I • v) w,h (Complex.I • v) (Complex.I • w)]
  ring

end PateAllOrders.Tilt

end
