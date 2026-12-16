module

public import PateAllOrders.SpectralSupport
public import PateAllOrders.KernelLog

@[expose] public section

noncomputable section

namespace PateAllOrders.Resolvent

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Matrix PateAllOrders.Tilt
open scoped Matrix ComplexOrder ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
open Set Real

def centeredK (A : Matrix I E ℂ) (a : ℝ) :=
  k A a - Fintype.card I * (1/(1+a))

def logForm (A : Matrix I E ℂ) := ∫ a in Ioi (0:ℝ), centeredK A a

namespace Frame

variable {A : Matrix I E ℂ} (F : Frame A) {z : E → ℂ}

def part (j : I) (a : ℝ) := F.weight 1 j * diffKernel (F.L j) a

theorem expanded :
    centeredK A =ᵐ[volume.restrict (Ioi (0:ℝ))] fun a => ∑ j, F.part j a := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  simp only [centeredK,F.k_eq ha,part,diffKernel,mul_sub,sum_sub_distrib,
    ← sum_mul,F.parseval,radius_one]

theorem part_integral (hz : A *ᵥ z = 1) (j : I) :
    IntegrableOn (F.part j) (Ioi 0) ∧
    (∫ a in Ioi (0:ℝ), F.part j a) = F.weight 1 j * log (F.L j) ∧
    (∫ a in Ioi (0:ℝ), ‖F.part j a‖) = F.weight 1 j * |log (F.L j)| := by
  rcases (F.nn j).eq_or_lt with hj | hj
  · have he : F.part j = fun _ => 0 := by
      funext a
      simp [part,weight,F.zero_coeff hz hj.symm]
    simp [he,weight,F.zero_coeff hz hj.symm]
  obtain ⟨hi,he,ht⟩ := diffKernel_integral hj
  refine ⟨hi.const_mul _,?_,?_⟩
  · simp only [part,integral_const_mul,he]
  simp only [part,norm_mul,integral_const_mul,ht,
    Real.norm_of_nonneg (show 0 ≤ F.weight 1 j from sq_nonneg _)]

theorem log_eq (hz : A *ᵥ z = 1) : logForm A = ∑ j, F.weight 1 j * log (F.L j) := by
  rw [logForm,integral_congr_ae F.expanded,
    integral_finsetSum _ (fun j _ => (F.part_integral hz j).1)]
  exact sum_congr rfl fun j _ => (F.part_integral hz j).2.1

end Frame

theorem absolute_log {A : Matrix I E ℂ} {z : E → ℂ} (hz : A *ᵥ z = 1) :
    IntegrableOn (centeredK A) (Ioi (0:ℝ)) ∧
    (∫ a in Ioi (0:ℝ), ‖centeredK A a‖) ≤
      Fintype.card I * ((∑ i, ((A * Aᴴ) i i).re) + radiusSq z) := by
  let F := decompose A
  have hi (j) := (F.part_integral hz j).1
  have ht := (integrable_finsetSum _ fun j _ => hi j).congr F.expanded.symm
  refine ⟨ht,?_⟩
  have hh : ∀ᵐ a ∂volume.restrict (Ioi (0:ℝ)), ‖centeredK A a‖ ≤ ∑ j, ‖F.part j a‖ := by
    filter_upwards [F.expanded] with a ha
    rw [ha]
    exact norm_sum_le _ _
  refine (integral_mono_ae ht.norm (integrable_finsetSum _ fun j _ => (hi j).norm)
    hh).trans ?_
  rw [integral_finsetSum _ (fun j _ => (hi j).norm)]
  exact (sum_congr rfl fun j _ => (F.part_integral hz j).2.2).trans_le (F.log_domination hz)

end PateAllOrders.Resolvent

end
