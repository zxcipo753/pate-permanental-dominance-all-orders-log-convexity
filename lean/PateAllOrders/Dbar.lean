module

public import Mathlib

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open scoped ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} (v : E) {z : E}

def db (w : E) (F : E → ℂ) (x : E) :=
  (fderiv ℝ F x w + Complex.I * fderiv ℝ F x (Complex.I • w))/2

def dz (w : E) (F : E → ℂ) (x : E) :=
  (fderiv ℝ F x w - Complex.I * fderiv ℝ F x (Complex.I • w))/2

theorem db_congr (h : f =ᶠ[𝓝 z] g) : db v f z = db v g z := by
  rw [db,db,h.fderiv_eq]

theorem db_const (a : ℂ) : db v (fun _ => a) z = 0 := by simp [db]

theorem db_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    db v (fun x => f x + g x) z = db v f z + db v g z := by
  simp only [db,fderiv_fun_add hf hg,_root_.add_apply]
  ring

theorem db_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    db v (fun x => f x - g x) z = db v f z - db v g z := by
  simp only [db,fderiv_fun_sub hf hg,_root_.sub_apply]
  ring

theorem db_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    db v (fun x => f x * g x) z = f z * db v g z + db v f z * g z := by
  simp only [db,fderiv_fun_mul hf hg,_root_.add_apply,
    _root_.smul_apply,smul_eq_mul]
  ring

theorem db_sum {I : Type} {s : Finset I} {F : I → E → ℂ}
    (h : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) :
    db v (fun x => ∑ i ∈ s, F i x) z = ∑ i ∈ s, db v (F i) z := by
  simp only [db,fderiv_fun_sum h,_root_.sum_apply,mul_sum,← sum_div,← sum_add_distrib]

theorem db_conj (hf : DifferentiableAt ℝ f z) :
    db v (fun x => conj (f x)) z = conj (dz v f z) := by
  have he := (Complex.conjCLE.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  change db v (Complex.conjCLE ∘ f) z = _
  simp only [db,dz,he,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply,map_div₀,map_sub,map_mul,Complex.conj_I,map_ofNat]
  ring

theorem dz_conj (hf : DifferentiableAt ℝ f z) :
    dz v (fun x => conj (f x)) z = conj (db v f z) := by
  have he := (Complex.conjCLE.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  change dz v (Complex.conjCLE ∘ f) z = _
  simp only [db,dz,he,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply,map_div₀,map_add,map_mul,Complex.conj_I,map_ofNat]
  ring

theorem db_holo (hf : DifferentiableAt ℂ f z) : db v f z = 0 := by
  have he := (hf.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [db,he]
  change (fderiv ℂ f z v + Complex.I * fderiv ℂ f z (Complex.I • v))/2 = _
  simp only [map_smul,smul_eq_mul,
    ← mul_assoc,Complex.I_mul_I,neg_one_mul,add_neg_cancel,zero_div]

theorem dz_holo (hf : DifferentiableAt ℂ f z) : dz v f z = fderiv ℂ f z v := by
  have he := (hf.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [dz,he]
  change (fderiv ℂ f z v - Complex.I * fderiv ℂ f z (Complex.I • v))/2 = _
  simp only [map_smul,smul_eq_mul,
    ← mul_assoc,Complex.I_mul_I]
  ring

theorem db_chain {u : E → ℝ} {φ : ℝ → ℝ} {p : ℝ}
    (hu : DifferentiableAt ℝ u z) (h : HasDerivAt φ p (u z)) :
    db v (fun x => (φ (u x) : ℂ)) z = p * db v (fun x => (u x : ℂ)) z := by
  change db v (Complex.ofRealCLM ∘ (φ ∘ u)) z = (p : ℂ)*db v (Complex.ofRealCLM ∘ u) z
  have he := (Complex.ofRealCLM.hasFDerivAt.comp z (h.comp_hasFDerivAt z hu.hasFDerivAt)).fderiv
  have he' := (Complex.ofRealCLM.hasFDerivAt.comp z hu.hasFDerivAt).fderiv
  simp only [db,he,he',ContinuousLinearMap.comp_apply,_root_.smul_apply,
    Complex.ofRealCLM_apply,smul_eq_mul,Complex.ofReal_mul]
  ring

end PateAllOrders.Tilt

end
