module

public import PateAllOrders.TiltProbability

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) (i : I)

-- Increasing the exponent of one factor leaves the score from the
-- other factors unchanged. This supplies all polynomial moments
-- against both the inverse weight and the score energy.
def bump (k : ℕ) : Model I E where
  M := P.M
  v := P.v
  gram := P.gram
  pd := P.pd
  p j := if j = i then P.p j + k else P.p j
  pos j := by split <;> have := P.pos j <;> positivity

theorem bump_score (k : ℕ) : (P.bump i k).score i = P.score i := by
  funext z
  unfold score
  exact sum_congr rfl fun j hj => by simp [bump,(mem_erase.mp hj).1,X,n,len]

theorem bump_weight (k : ℕ) {z : E → ℂ} (hz : z ∈ P.Ω) :
    (P.bump i k).w z = P.w z * (P.M i i).re ^ k * (P.u i z)^k := by
  have h : ((P.bump i k).drop i).w z = (P.drop i).w z := by
    unfold w productWeight
    congr 1
    exact prod_congr rfl fun j _ => by simp [drop,bump,j.property]
  rw [(P.bump i k).drop_weight i,h,P.drop_weight i]
  change _ * ((P.M i i).re ^ (P.bump i k).p i * P.u i z ^ (P.bump i k).p i) = _
  rw [show (P.bump i k).p i = P.p i + k by simp [bump],
    Real.rpow_add (P.pd i),Real.rpow_add (P.u_pos hz i),Real.rpow_natCast,Real.rpow_natCast]
  ring

theorem bump_int (k : ℕ) {g : (E → ℂ) → ℝ} (hg : Integrable g (P.bump i k).μ) :
    Integrable (fun z => g z * P.u i z ^ k) P.μ := by
  rw [(P.bump i k).integrable] at hg
  rw [P.integrable]
  refine (hg.div_const ((P.M i i).re ^ k)).congr ?_
  filter_upwards [P.full] with z hz
  rw [P.bump_weight i k hz,smul_eq_mul,smul_eq_mul]
  have := P.pd i
  field_simp

theorem poly_majorant {g : (E → ℂ) → ℝ} (k : ℕ) (C : ℝ)
    (hg : Integrable g P.μ) (hg' : Integrable g (P.bump i k).μ) :
    Integrable (fun z => ‖g z‖ * (C*(2+P.u i z^k))) P.μ := by
  have ht := P.bump_int i k hg'
  refine ((hg.norm.mul_const (2*C)).add (ht.norm.mul_const C)).congr ?_
  filter_upwards [P.ae] with z hz
  rw [Pi.add_apply,norm_mul,Real.norm_of_nonneg (pow_nonneg (P.u_pos hz i).le k)]
  ring

end PateAllOrders.Tilt.Model

end
