module

public import PateAllOrders.TiltScore
public import PateAllOrders.TiltL2

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)
variable {z : E → ℂ} {k : WithTop ℕ∞}

theorem drift_along (i : I) (y : E → ℂ) :
    P.drift (P.n i) y = P.X i y - ((P.p i : ℂ)*P.A i y + conj (P.score i y)) := by
  rw [drift,grad,← add_sum_erase _ _ (mem_univ i),unit,one_div,map_inv₀]
  simp only [score,map_sum,map_mul,Complex.conj_ofReal]
  rfl

theorem score_hol (i : I) (hz : z ∈ P.Ω) : DifferentiableAt ℂ (P.score i) z :=
  DifferentiableAt.fun_sum fun j _ => differentiableAt_const _ |>.fun_mul
    ((differentiableAt_const _).mul ((hol _).inv (P.X_ne hz j)))

theorem smooth_score (i : I) (hz : z ∈ P.Ω) : ContDiffAt ℝ k (P.score i) z :=
  ContDiffAt.sum fun j _ => contDiffAt_const.mul
    (contDiffAt_const.mul ((smooth_line _).inv (P.X_ne hz j)))

theorem smooth_drift (h : E → ℂ) (hz : z ∈ P.Ω) : ContDiffAt ℝ k (P.drift h) z :=
  (smooth_line _).sub (ContDiffAt.sum fun j _ => contDiffAt_const.mul
    (smooth_conj (contDiffAt_const.mul ((smooth_line _).inv (P.X_ne hz j)))))

theorem potential_hol (α : I → ℝ) (h : E → ℂ) (hz : z ∈ P.Ω) :
    DifferentiableAt ℂ (fun y => conj (P.grad α h y)) z := by
  simp only [grad,map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  exact DifferentiableAt.fun_sum fun j _ => (differentiableAt_const _).fun_mul
    ((differentiableAt_const _).mul ((hol _).inv (P.X_ne hz j)))

theorem commutator (h l : E → ℂ) (hz : z ∈ P.Ω) :
    db h (fun y => conj (P.drift l y)) z = herm h l := by
  have hl := (hol l (z := z)).restrictScalars ℝ
  have ho := P.potential_hol P.p l hz
  simp only [drift,map_sub]
  rw [db_sub h (diff_conj hl) (ho.restrictScalars ℝ),db_conj _ hl,
    dz_holo _ (hol _),fderiv_line,db_holo _ ho,sub_zero]
  exact herm_star l h

variable [Nonempty I]

theorem L2_score (i : I) : MemLp (P.score i) 2 P.μ := by
  unfold score
  simp only [div_eq_mul_inv]
  exact memLp_finsetSum _ fun j _ => ((P.L2_inv j).const_mul _).const_mul _

theorem L2_grad (α : I → ℝ) (h : E → ℂ) : MemLp (P.grad α h) 2 P.μ := by
  unfold grad
  simp only [div_eq_mul_inv,map_mul,map_inv₀]
  exact memLp_finsetSum _ fun j _ => ((P.L2_A j).const_mul _).const_mul _

theorem L2_drift [Nonempty E] (h : E → ℂ) : MemLp (P.drift h) 2 P.μ :=
  (P.L2_line h).sub (P.L2_grad P.p h)

omit [Nonempty I] in
theorem meas_on {V : Type} [NormedAddCommGroup V] {f : (E → ℂ) → V}
    (h : ∀ z ∈ P.Ω, ContinuousAt f z) : AEStronglyMeasurable f P.μ := by
  have hc : ContinuousOn f P.Ω := fun z hz => (h z hz).continuousWithinAt
  have he := hc.aestronglyMeasurable (μ := P.μ) P.isOpen.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem P.ae] at he

end PateAllOrders.Tilt.Model

end
