module

public import PateAllOrders.BetaMoment
public import PateAllOrders.RadialBonus
public import PateAllOrders.RealDeficit
public import PateAllOrders.CostTransfer

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) (i : I)

open Radial

def meanBeta := ∫ z, beta (P.p i) (P.u i z) ∂P.μ
def revenue := ∫ z, P.cross i z * profit (P.p i) (P.u i z) ∂P.μ
def charge := ∫ z, ‖P.score i z‖^2 * cost (P.p i) (P.u i z) ∂P.μ
def gain := P.p i * P.meanBeta i + P.revenue i - P.charge i / P.p i
def target := P.p i * mixedMass P.v P.p *
  (iteratedDeriv 2 logGamma (P.p i) + kappa (P.p i) * deficit P.M P.v P.p i)

variable [Nonempty I]

theorem beta_integrable : Integrable (fun z => beta (P.p i) (P.u i z)) P.μ :=
  (P.transK_L2 i (powBound (P.pos i))).integrable (by norm_num)

theorem shape_int :
    Integrable (fun z => P.cross i z*(P.u i z*shape (P.p i) (P.u i z))) P.μ := by
  unfold shape
  have h := P.testK i (logBound (P.pos i))
  exact P.test_cross_int i (φ := fun x => x*transK (logWeight (P.p i)) x) h

theorem revenue_int :
    Integrable (fun z => P.cross i z * profit (P.p i) (P.u i z)) P.μ := by
  have ha := (aval_meas (P.p i)).comp (P.u_meas i)
  have hb : ∀ᵐ z ∂P.μ, ‖1-aval (P.p i) (P.u i z)‖ ≤ 1 := by
    filter_upwards [P.ae] with z hz
    obtain ⟨hl,hm,hr⟩ := ab_order (P.pos i) (P.u_pos hz i)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hr.le)]
    linarith
  have hm : Measurable (fun z => 1-aval (P.p i) (P.u i z)) := measurable_const.sub ha
  have ht := P.testK i (powBound (P.pos i))
  have h := P.test_cross_int i (φ := fun x => x*transK (powWeight (P.p i)) x) ht
  have hi := h.mul_bdd hm.aestronglyMeasurable hb
  unfold profit beta
  refine hi.congr ?_
  filter_upwards with z
  exact mul_assoc _ _ _

variable [Nonempty E]

theorem expectation_beta :
    (∫ z, P.cross i z * (P.u i z * shape (P.p i) (P.u i z)) ∂P.μ) =
      iteratedDeriv 2 logGamma (P.p i) * mixedMass P.v P.p - P.meanBeta i := by
  let c := iteratedDeriv 2 logGamma (P.p i)
  have he := P.beta_stein i (g := fun x => c-beta (P.p i) x) (logBound (P.pos i))
    ((integrable_const c).sub (P.beta_integrable i)) (fun _ hx => shape_eq (P.pos i) hx)
  rw [integral_sub (integrable_const _) (P.beta_integrable i),
    ← show (fun _ : E → ℂ => c*1) = (fun _ => c) by simp,integral_const_mul,P.mass] at he
  exact he

theorem expand_bonus (x t s : ℝ) :
    x * bonus s t = s*(x*profit s t)-s^2*(x*(t*shape s t))-x*fee s t-x*(s^2*kappa s) := by
  unfold bonus
  ring

theorem bonus_int : Integrable (fun z => P.cross i z * bonus (P.p i) (P.u i z)) P.μ := by
  simp_rw [expand_bonus]
  exact ((((P.revenue_int i).const_mul (P.p i)).sub ((P.shape_int i).const_mul
    (P.p i ^ 2))).sub (P.fee_integrable i)).sub ((P.cross_int i).mul_const _)

theorem factor_bonus :
    (∫ z, P.cross i z * bonus (P.p i) (P.u i z) ∂P.μ) = P.p i * (P.gain i-P.target i) := by
  have hf := P.fee_integrable i
  have h1 := (P.revenue_int i).const_mul (P.p i)
  have h2 := (P.shape_int i).const_mul (P.p i ^ 2)
  have h3 := (P.cross_int i).mul_const (P.p i^2*kappa (P.p i))
  simp_rw [expand_bonus]
  rw [integral_sub (by exact (h1.sub h2).sub hf) h3,integral_sub (by exact h1.sub h2) hf,
    integral_sub h1 h2,integral_mul_const,integral_const_mul,integral_const_mul,
    P.expectation_beta,P.deficit_eq,← P.cost_transfer]
  have hs := P.pos i
  change P.p i * P.revenue i - _ - P.charge i - _ = _
  unfold gain target
  linear_combination (mul_div_cancel₀ (P.charge i) hs.ne')

theorem factor_gain :
    P.target i ≤ P.gain i ∧ (P.partner i → P.target i < P.gain i) := by
  have h := P.radial_strict i (bonus_meas (P.p i)) (P.bonus_int i)
    (P.ae.mono fun _ hz => bonus_pos (P.pos i) (P.u_pos hz i))
  rw [P.factor_bonus,mul_pos_iff_of_pos_left (P.pos i)] at h
  exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right h.1 (P.pos i)),
    fun hp => sub_pos.mp (h.2.mpr hp)⟩

end PateAllOrders.Tilt.Model

end
