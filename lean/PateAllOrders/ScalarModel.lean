module

public import PateAllOrders.TiltRadial

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Real ProbabilityTheory

variable {s : ℝ} (hs : 0 < s)

def scalar : Model Unit Unit :=
  ⟨fun _ _ => 1, base, by intros; simp [base], by intro i; simp, fun _ => s, fun _ => hs⟩

theorem scalar_cross (z : Unit → ℂ) : (scalar hs).cross () z = 0 := by
  simp [Model.cross,Model.score]

theorem scalar_u (z : Unit → ℂ) : (scalar hs).u () z = ‖value base z‖^2 := by
  rw [Model.u_eq]
  simp [scalar,value,herm,dotProduct]

theorem scalar_int (f : ℝ → ℝ) :
    (∫ z, f ((scalar hs).u () z) ∂(scalar hs).μ) =
      ∫ z, f (‖value base z‖^2) * exp (s * Y base z) ∂law Unit := by
  rw [Model.integral,law_integral]
  apply integral_congr_ae
  filter_upwards [(scalar hs).full] with z hz
  have hx : herm (base ()) z ≠ 0 := hz ()
  rw [scalar_u]
  simp only [smul_eq_mul,Model.w,productWeight,scalar,Y,value,Fintype.prod_unique,
    show (default : Unit) = () from rfl]
  rw [rpow_def_of_pos (by positivity : 0 < ‖herm (base ()) z‖^2)]
  unfold herm dotProduct
  rw [mul_comm (log _),mul_assoc,mul_comm (exp _)]
  rfl

theorem scalar_mass :
    mixedMass (scalar hs).v (scalar hs).p = mgf (Y base) (law Unit) s := by
  simpa only [Model.mass,one_mul,mgf] using! scalar_int hs (fun _ => 1)

theorem scalar_mean :
    (∫ z, log ((scalar hs).u () z) ∂(scalar hs).μ) =
      deriv logGamma s * mixedMass (scalar hs).v (scalar hs).p := by
  have he : logGamma =ᶠ[𝓝 s] cgf (Y base) (law Unit) := by
    filter_upwards [lt_mem_nhds hs] with x hx
    rw [cgf,gamma_model (le_of_lt hx),logGamma]
  have hi := interior_Y (scalar hs).v (scalar hs).gram (scalar hs).pd hs
  have hn := (scalar hs).mass_pos.ne'
  rw [scalar_mass] at hn
  rw [scalar_int,he.deriv_eq,deriv_cgf (show s ∈ interior (integrableExpSet
    (Y base) (law Unit)) from hi),scalar_mass,div_mul_cancel₀ _ hn]
  rfl

end PateAllOrders.Tilt

end
