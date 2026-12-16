module

public import PateAllOrders.RadialSolution

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)
open scoped InnerProductSpace
variable (i : I) {z : E → ℂ}
open Radial

theorem dz_radial (h : E → ℂ) {φ : ℝ → ℝ} {p : ℝ}
    (hd : HasDerivAt φ p (P.u i z)) :
    dz h (fun x => (φ (P.u i x) : ℂ)) z = (p:ℂ) * (P.X i h * conj (P.X i z)) := by
  have hc := diff_cast (hd.differentiableAt.comp z
    ((P.smooth_u i (k := 1)).differentiableAt one_ne_zero))
  simp only [Function.comp_apply] at hc
  have he := dz_conj h hc
  simp only [Complex.conj_ofReal] at he
  rw [he,P.db_radial _ _ hd,map_mul,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]

theorem dz_inv (h : E → ℂ) (hz : z ∈ P.Ω) : dz h (P.A i) z = 0 := by
  have ho : DifferentiableAt ℂ (fun y => (P.X i y)⁻¹) z := (hol _).inv (P.X_ne hz i)
  have he := dz_conj h (ho.restrictScalars ℝ)
  rw [db_holo _ ho,map_zero] at he
  simp only [map_inv₀] at he
  exact he

theorem dz_wave (hz : z ∈ P.Ω) :
    dz (P.n i) (P.wave i) z =
      -P.A i z * (ell (P.p i) (P.u i z) +
        (1 - P.u i z*beta (P.p i) (P.u i z) +
          (P.u i z-P.p i-1)*ell (P.p i) (P.u i z)) : ℝ) := by
  have hd := ell_ode (P.pos i) (P.u_pos hz i)
  have hc := diff_cast (hd.differentiableAt.comp z
    ((P.smooth_u i (k := 1)).differentiableAt one_ne_zero))
  simp only [Function.comp_apply] at hc
  have ho : DifferentiableAt ℂ (P.X i) z := hol _
  have hx := P.X_ne hz i
  have hy : conj (P.X i z) ≠ 0 := by simpa using hx
  have hi : DifferentiableAt ℝ (P.A i) z := (diff_conj (ho.restrictScalars ℝ)).inv hy
  have h1 : dz (P.n i) (P.X i) z = 1 := by
    rw [dz_holo _ ho,X,fderiv_line]
    exact P.unit i
  have h2 := (ho.restrictScalars ℝ).fun_mul hi
  unfold wave
  rw [dz_mul _ (h2.const_mul _) hc,dz_const_mul _ h2,dz_mul _ (ho.restrictScalars ℝ) hi,
    h1,P.dz_inv _ _ hz,P.dz_radial _ _ hd,P.unit]
  simp only [Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_one,P.u_cast,A]
  field_simp
  ring

theorem adj_wave (hz : z ∈ P.Ω) :
    P.adj (P.n i) (P.wave i) z =
      (P.A i z + P.defect i z) - P.sol i z := by
  have hx := P.X_ne hz i
  have hy : conj (P.X i z) ≠ 0 := by simpa using hx
  rw [adj,P.dz_wave _ hz,P.drift_along,defect,wave,sol,A]
  simp only [map_sub,map_mul,map_add,map_inv₀,starRingEnd_self_apply,Complex.conj_ofReal,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one,P.u_cast]
  field_simp
  ring

end PateAllOrders.Tilt.Model

end
