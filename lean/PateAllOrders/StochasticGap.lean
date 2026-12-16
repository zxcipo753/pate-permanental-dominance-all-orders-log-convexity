module

public import PateAllOrders.StochasticOrder

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E)
open Stoch Set

def gap (s b : ℝ) := (Fintype.card I:ℝ) * mean s b - ∑ i, P.squareMean i b

theorem gap_eq (s b : ℝ) :
    P.gap s b = ∑ i, (mean s b - P.squareMean i b) := by
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,gap]

variable [Nonempty I] {s b : ℝ}

theorem gap_cont (hs : 0 < s) : ContinuousOn (P.gap s) (Ioi 0) :=
  (continuousOn_const.mul (mean_cont hs)).sub (continuousOn_finsetSum _ fun i _ => P.squareMean_cont i)

theorem gap_explicit (s b : ℝ) :
    P.gap s b = (Fintype.card I:ℝ) * mean s b -
      ∑ i, (∫ z, P.w z / (‖herm (P.v i) z‖^2/(P.M i i).re + b)^2) / mixedMass P.v P.p := by
  simp only [gap,squareMean,Stoch.test,squareν]

variable [Nonempty E] (he : ∀ i, P.p i = s)
include he

theorem gap_sign (hb : 0 < b) :
    0 ≤ P.gap s b ∧ (0 < P.gap s b ↔ ¬Diag P.M) := by
  have h (i : I) := P.squareMean_sign i hb
  simp only [he] at h
  rw [gap_eq]
  refine ⟨sum_nonneg fun i _ => (h i).1,?_⟩
  rw [Finset.sum_pos_iff_of_nonneg (fun i _ => (h i).1)]
  simp only [Finset.mem_univ,true_and,fun i => (h i).2,partner,Diag,not_forall,exists_prop]

theorem gap_total (hs : 0 < s) :
    (0 ≤ ∫ b in (1:ℝ)..2, P.gap s b) ∧
    ((0 < ∫ b in (1:ℝ)..2, P.gap s b) ↔ ¬Diag P.M) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
  have hi : IntegrableOn (P.gap s) (Ioc (1:ℝ) 2) :=
    ((P.gap_cont hs).mono (show Icc (1:ℝ) 2 ⊆ Ioi 0 from
      fun _ h => zero_lt_one.trans_le h.1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ht (x) (hx : x ∈ Ioc (1:ℝ) 2) := P.gap_sign he (zero_lt_one.trans hx.1)
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (1:ℝ) 2)] P.gap s :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx => (ht x hx).1
  refine ⟨integral_nonneg_of_ae hn,fun h hd => ?_,fun h => ?_⟩
  · have hz : P.gap s =ᵐ[volume.restrict (Ioc (1:ℝ) 2)] fun _ => 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact le_antisymm (le_of_not_gt fun hp => (ht x hx).2.mp hp hd) (ht x hx).1
    rw [integral_congr_ae hz,integral_zero] at h
    exact h.false
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn hi).mpr
  have hf : Ioc (1:ℝ) 2 ⊆ Function.support (P.gap s) :=
    fun x hx => ((ht x hx).2.mpr h).ne'
  rw [inter_eq_self_of_subset_right hf,Real.volume_Ioc]
  norm_num

end PateAllOrders.Tilt.Model

end
