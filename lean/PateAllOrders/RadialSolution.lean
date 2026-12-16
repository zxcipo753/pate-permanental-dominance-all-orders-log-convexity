module

public import PateAllOrders.FactorScore
public import PateAllOrders.FormCommutator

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

def sol (z : E → ℂ) := P.X i z * (beta (P.p i) (P.u i z) : ℂ)
def wave (z : E → ℂ) := (-1:ℂ) * (P.X i z * P.A i z) * (ell (P.p i) (P.u i z) : ℂ)
def defect (z : E → ℂ) := -(P.wave i z * P.score i z)
def other (z : E → ℂ) := conj (P.score i z)

theorem sol_smooth (hz : z ∈ P.Ω) : ContDiffAt ℝ 2 (P.sol i) z :=
  (smooth_line _).mul (smooth_cast
    ((beta_smooth (P.pos i) (P.u_pos hz i)).comp z (P.smooth_u i)))

theorem wave_smooth (hz : z ∈ P.Ω) : ContDiffAt ℝ 1 (P.wave i) z :=
  (contDiffAt_const.mul ((smooth_line _).mul
    ((smooth_conj (smooth_line _)).inv (by simpa using P.X_ne hz i :
      conj (P.X i z) ≠ 0)))).mul
    (smooth_cast ((ell_smooth (P.pos i) (P.u_pos hz i)).comp z (P.smooth_u i)))

theorem wave_norm (hz : z ∈ P.Ω) : ‖P.wave i z‖ = ell (P.p i) (P.u i z) := by
  have hx := norm_ne_zero_iff.mpr (P.X_ne hz i)
  rw [wave,norm_mul,norm_mul,norm_neg,norm_one,one_mul,norm_mul,A,norm_inv,Complex.norm_conj,
    mul_inv_cancel₀ hx,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (ell_bound (P.pos i) (P.u_pos hz i)).1.le]

theorem sol_bound (hz : z ∈ P.Ω) : ‖P.sol i z‖ ≤ 2 := by
  have hx := norm_pos_iff.mpr (P.X_ne hz i)
  rw [sol,norm_mul,Complex.norm_real]
  have h := (powBound (P.pos i)).boundK (P.u_pos hz i)
  refine (mul_le_mul_of_nonneg_left h hx.le).trans ?_
  rw [u,Real.sqrt_sq hx.le,one_mul,mul_div_cancel₀ _ hx.ne']

theorem db_sol (h : E → ℂ) (hz : z ∈ P.Ω) :
    db h (P.sol i) z = conj (P.X i h)*P.wave i z := by
  have hd := beta_deriv (P.pos i) (P.u_pos hz i)
  have hc := diff_cast (hd.differentiableAt.comp z
    ((P.smooth_u i (k := 1)).differentiableAt one_ne_zero))
  simp only [Function.comp_apply] at hc
  unfold sol
  have ho : DifferentiableAt ℂ (P.X i) z := hol _
  rw [db_mul h (ho.restrictScalars ℝ) hc,db_holo h ho,P.db_radial _ _ hd,wave,
    Complex.ofReal_div,Complex.ofReal_neg,P.u_cast,A]
  have hx := P.X_ne hz i
  have hy : conj (P.X i z) ≠ 0 := by simpa using hx
  field_simp
  ring

variable [Nonempty I]

theorem sol_L2 : MemLp (P.sol i) 2 P.μ :=
  MemLp.of_bound (P.meas_on fun _ hz => (P.sol_smooth i hz).continuousAt) 2
    (P.ae.mono fun _ hz => P.sol_bound i hz)

theorem wave_lp {p : ENNReal} : MemLp (P.wave i) p P.μ :=
  MemLp.of_bound (P.meas_on fun _ hz => (P.wave_smooth i hz).continuousAt) 1
    (P.ae.mono fun _ hz => (P.wave_norm i hz).le.trans (ell_bound (P.pos i) (P.u_pos hz i)).2)

theorem defect_L2 : MemLp (P.defect i) 2 P.μ :=
  ((P.wave_lp i (p := ⊤)).fun_mul (P.L2_score i)).neg

theorem other_L2 : MemLp (P.other i) 2 P.μ := (P.L2_score i).star

theorem db_sol_L2 (h : E → ℂ) : MemLp (db h (P.sol i)) 2 P.μ :=
  ((P.wave_lp i).const_mul (conj (P.X i h))).ae_eq
    (P.ae.mono fun _ hz => (P.db_sol i h hz).symm)

end PateAllOrders.Tilt.Model

end
