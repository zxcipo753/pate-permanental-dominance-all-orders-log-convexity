module

public import PateAllOrders.FieldDivergence
public import PateAllOrders.FieldIntegrable
public import PateAllOrders.MatrixExpectation

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock Matrix Resolvent
open scoped Matrix ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) {z : E → ℂ} [DecidableEq I] {a : ℝ} [Nonempty I] [Nonempty E]

theorem matrix_equation {s : ℝ} (he : ∀ i, P.p i = s) (ha : 0 < a) :
    (Fintype.card I : ℝ) = (s+a) * P.K a + a * P.avgTrace a := by
  let F (l : E) (z : E → ℂ) := conj (W (P.jac z) a l)
  let G (l : E) (z : E → ℂ) := db (axis l) (F l) z
  let J (l : E) (z : E → ℂ) := P.drift (axis l) z * F l z
  have hf (l) (y) (hy : y ∈ P.Ω) : ContDiffAt ℝ 1 (F l) y :=
    smooth_conj (P.W_smooth hy ha l)
  have hf2 (l) : MemLp (F l) 2 P.μ := (P.W_L2 ha l).star
  have hg (l) : Integrable (G l) P.μ := by
    have hh : Integrable (fun z => conj (P.dW a l z l)) P.μ :=
      Complex.conjCLE.integrable_comp_iff.mpr (P.dW_int ha l)
    refine hh.congr ?_
    filter_upwards [P.ae] with y hy
    exact (db_conj (axis l) ((P.W_smooth hy ha l).differentiableAt one_ne_zero)).symm
  have hj (l) : Integrable (J l) P.μ :=
    (P.L2_drift (axis l)).integrable_mul (hf2 l)
  have hbal (l) : (∫ z, (G l z).re ∂P.μ) = ∫ z, (J l z).re ∂P.μ :=
    P.balance (axis l) (hf l) (hf2 l) (hg l) (hj l)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have ht : (∫ z, (∑ l, G l z).re ∂P.ν) = ∫ z, (∑ l, J l z).re ∂P.ν := by
    simp only [P.integralν,Complex.re_sum]
    have ig (l) : Integrable (fun z => (G l z).re) P.μ := (hg l).re
    have ij (l) : Integrable (fun z => (J l z).re) P.μ := (hj l).re
    rw [integral_finsetSum _ (fun l _ => ig l),integral_finsetSum _ (fun l _ => ij l)]
    simp_rw [hbal]
  have hd : (fun z => (∑ l, G l z).re) =ᵐ[P.ν] fun z => a * traceTerm (P.jac z) a :=
    P.aeν.mono fun _ hz => P.div_re hz ha
  have hw : (fun z => (∑ l, J l z).re) =ᵐ[P.ν] fun z =>
      Fintype.card I - (s+a) * k (P.jac z) a :=
    P.aeν.mono fun _ hz => P.drift_pair he hz ha
  rw [integral_congr_ae hd,integral_congr_ae hw,
    integral_sub (integrable_const _) ((P.k_int ha).const_mul _),
    integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul] at ht
  unfold K avgTrace
  linarith

end PateAllOrders.Tilt.Model

end
