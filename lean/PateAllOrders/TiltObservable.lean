module

public import PateAllOrders.FormCommutator
public import PateAllOrders.BetaTest

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)
open scoped InnerProductSpace
open Real

def centered (α : I → ℝ) (c : ℝ) (z : E → ℂ) : ℂ := (rayY P.v α z : ℂ) - c

theorem centered_smooth (α : I → ℝ) (c : ℝ) {z : E → ℂ} (hz : z ∈ P.Ω) :
    ContDiffAt ℝ 1 (P.centered α c) z :=
  (smooth_cast (P.smooth_Y α hz)).sub contDiffAt_const

theorem centered_deriv (α : I → ℝ) (c : ℝ) (h : E → ℂ) {z : E → ℂ} (hz : z ∈ P.Ω) :
    db h (P.centered α c) z = P.grad α h z := by
  unfold centered
  rw [db_sub h (diff_cast ((P.smooth_Y α hz (k := 1)).differentiableAt one_ne_zero))
    (differentiableAt_const _),P.db_Y α h hz,db_const,sub_zero]

variable [Nonempty I] [Nonempty E]

theorem L2_logline (i : I) : MemLp (fun z => log (‖herm (P.v i) z‖^2)) 2 P.μ := by
  refine ((P.log_L2 i).add (memLp_const (log (P.M i i).re))).ae_eq ?_
  filter_upwards [P.ae] with z hz
  have hx := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hz i))
  rw [Pi.add_apply,P.u_eq,log_div hx.ne' (P.pd i).ne',sub_add_cancel]

theorem L2_Y (α : I → ℝ) : MemLp (rayY P.v α) 2 P.μ :=
  memLp_finsetSum univ fun i _ => (P.L2_logline i).const_mul (α i)

theorem L2_centered (α : I → ℝ) (c : ℝ) : MemLp (P.centered α c) 2 P.μ := by
  refine ((P.L2_Y α).sub (memLp_const c)).mono
    (P.meas_on fun _ hz => (P.centered_smooth α c hz).continuousAt) ?_
  exact Eventually.of_forall fun z => by simp [centered,← Complex.ofReal_sub]

theorem centered_norm (α : I → ℝ) (c : ℝ) :
    ‖asL2 (P.L2_centered α c)‖^2 = ∫ z, (rayY P.v α z - c)^2 ∂P.μ := by
  rw [norm_as]
  simp only [centered,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem centered_pair (α : I → ℝ) (c : ℝ) (k : E) (v : P.Core) :
    ⟪asL2 (P.L2_centered α c), P.testAdj k v⟫_ℂ =
      ⟪asL2 (P.L2_grad α (axis k)),P.j (P.inc v)⟫_ℂ := by
  have he : db (axis k) (P.centered α c) =ᵐ[P.μ] P.grad α (axis k) :=
    P.ae.mono fun _ hz => P.centered_deriv α c (axis k) hz
  have hd := (P.L2_grad α (axis k)).ae_eq (EventuallyEq.symm he)
  have hp := P.adjoint_pair (axis k) (fun _ hz => P.centered_smooth α c hz)
    (v.property.lower (by norm_num : (1:WithTop ℕ∞) ≤ 2)).smooth (P.L2_centered α c)
    v.property.mem hd (v.property.adjoint (axis k)).mem (.inr v.property.mem)
  rw [asL2_eq hd (P.L2_grad α (axis k)) he] at hp
  exact hp.symm

end PateAllOrders.Tilt.Model

end
