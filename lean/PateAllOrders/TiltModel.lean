module

public import PateAllOrders.RayVariance

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E]

structure Model (I E : Type) [Fintype I] [Fintype E] where
  M : Matrix I I ℂ
  v : I → E → ℂ
  gram : ∀ i j, M i j = ∑ k, star (v i k) * v j k
  pd : PositiveDiag M
  p : I → ℝ
  pos : ∀ i, 0 < p i

namespace Model

variable (P : Model I E)

def Ω : Set (E → ℂ) := {z | ∀ i, herm (P.v i) z ≠ 0}
def len (i : I) := Real.sqrt (P.M i i).re
def n (i : I) := (P.len i : ℂ)⁻¹ • P.v i
def X (i : I) := herm (P.n i)
def u (i : I) (z : E → ℂ) := ‖P.X i z‖^2
def A (i : I) (z : E → ℂ) := (conj (P.X i z))⁻¹

theorem len_pos (i : I) : 0 < P.len i := Real.sqrt_pos.mpr (P.pd i)

theorem len_ne (i : I) : (P.len i : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (P.len_pos i).ne'

theorem len_sq (i : I) : P.len i ^ 2 = (P.M i i).re := Real.sq_sqrt (P.pd i).le

theorem X_eq (i : I) (z : E → ℂ) : P.X i z = herm (P.v i) z / P.len i := by
  simp [X,n,herm_smul_left,div_eq_mul_inv,mul_comm]

theorem unit (i : I) : P.X i (P.n i) = 1 := by
  have he : herm (P.v i) (P.v i) = (P.len i : ℂ)^2 := by
    rw [← Complex.ofReal_pow,P.len_sq,herm_diag P.v P.gram,herm_self]
  rw [X_eq,n,herm_smul_right,he]
  have h := P.len_ne i
  field_simp

theorem u_eq (i : I) (z : E → ℂ) :
    P.u i z = ‖herm (P.v i) z‖^2/(P.M i i).re := by
  rw [u,X_eq,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,len_sq]

theorem u_cast (i : I) (z : E → ℂ) : (P.u i z : ℂ) = conj (P.X i z) * P.X i z :=
  (norm_square _).symm

theorem X_ne {z : E → ℂ} (hz : z ∈ P.Ω) (i : I) : P.X i z ≠ 0 := by
  rw [X_eq]
  exact div_ne_zero (hz i) (P.len_ne i)

theorem u_pos {z : E → ℂ} (hz : z ∈ P.Ω) (i : I) : 0 < P.u i z :=
  sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (P.X_ne hz i))

theorem X_ne_iff (j i : I) : P.X j (P.n i) ≠ 0 ↔ P.M i j ≠ 0 := by
  have he : herm (P.v j) (P.v i) = star (P.M i j) := by
    rw [show P.M i j = herm (P.v i) (P.v j) from P.gram _ _,herm_star]
  rw [X_eq,n,herm_smul_right,he,div_ne_zero_iff,mul_ne_zero_iff]
  simp [P.len_ne]

theorem isOpen : IsOpen P.Ω := by
  rw [Ω,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun (by unfold herm dotProduct; fun_prop) continuous_const

theorem full : ∀ᵐ z ∂volume, z ∈ P.Ω := all_nonzero P.v P.gram P.pd

def w := productWeight P.v P.p
def μ : Measure (E → ℂ) := volume.withDensity fun z => ENNReal.ofReal (P.w z)

theorem w_cont : Continuous P.w :=
  mixed_continuous P.v P.p fun i => (P.pos i).le

theorem w_nn (z : E → ℂ) : 0 ≤ P.w z := mixed_nonneg _ _ _

theorem ae : ∀ᵐ z ∂P.μ, z ∈ P.Ω := (withDensity_absolutelyContinuous _ _).ae_le P.full

theorem integral {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : (E → ℂ) → V) :
    (∫ z, f z ∂P.μ) = ∫ z, P.w z • f z := by
  rw [μ,integral_withDensity_eq_integral_toReal_smul P.w_cont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (P.w_nn _)]

theorem integrable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : (E → ℂ) → V) :
    Integrable f P.μ ↔ Integrable (fun z => P.w z • f z) := by
  rw [μ,integrable_withDensity_iff_integrable_smul' P.w_cont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (P.w_nn _)]

instance finite [Nonempty I] : IsFiniteMeasure P.μ := by
  rw [← integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0),P.integrable]
  simpa only [smul_eq_mul,mul_one,w] using!
    product_integrable P.v P.gram P.pd P.p (fun i => (P.pos i).le)

end Model

end PateAllOrders.Tilt

end
