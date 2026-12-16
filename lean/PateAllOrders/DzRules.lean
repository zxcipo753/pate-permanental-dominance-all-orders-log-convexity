module

public import PateAllOrders.LogJacobian
public import PateAllOrders.DbarSecond

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f g : V → ℂ} (v : V) {z : V}

theorem dz_congr (h : f =ᶠ[𝓝 z] g) : dz v f z = dz v g z := by
  rw [dz,dz,h.fderiv_eq]

theorem dz_const (a : ℂ) : dz v (fun _ => a) z = 0 := by simp [dz]

theorem dz_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz v (fun x => f x - g x) z = dz v f z - dz v g z := by
  simp only [dz,fderiv_fun_sub hf hg,_root_.sub_apply]
  ring

theorem dz_sum {J : Type} {s : Finset J} {F : J → V → ℂ}
    (h : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) :
    dz v (fun x => ∑ i ∈ s, F i x) z = ∑ i ∈ s, dz v (F i) z := by
  simp only [dz,fderiv_fun_sum h,_root_.sum_apply,mul_sum,← sum_div,← sum_sub_distrib]

end

namespace Model

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) {z : E → ℂ}

-- Differentiate the identity between a row entry times its linear form
-- and the corresponding constant coefficient on the open set of nonzeros.
theorem dz_jac (hz : z ∈ P.Ω) (i : I) (k l : E) :
    dz (axis l) (fun y => P.jac y i k) z = -(P.jac z i l * P.jac z i k) := by
  have he : (fun y => P.jac y i k * P.X i y) =ᶠ[𝓝 z] fun _ => conj (P.n i k) := by
    filter_upwards [P.isOpen.eventually_mem hz] with y hy
    exact div_mul_cancel₀ _ (P.X_ne hy i)
  have hd := dz_congr (axis l) he
  have hx : DifferentiableAt ℂ (P.X i) z := hol _
  rw [dz_mul _ ((P.jac_hol hz i k).restrictScalars ℝ) (hx.restrictScalars ℝ),
    dz_const,dz_holo _ hx,show fderiv ℂ (P.X i) z (axis l) = conj (P.n i l) from
      (fderiv_line _ _).trans (herm_axis _ _)] at hd
  apply mul_right_cancel₀ (P.X_ne hz i)
  rw [neg_mul,mul_right_comm (P.jac z i l),P.jac_apply z i l,
    div_mul_cancel₀ _ (P.X_ne hz i),mul_comm (conj (P.n i l))]
  exact eq_neg_of_add_eq_zero_right hd

end Model

end PateAllOrders.Tilt

end
