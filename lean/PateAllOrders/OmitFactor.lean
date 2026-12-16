module

public import PateAllOrders.ScoreSquare

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) (i : I)

def drop : Model {j : I // j ≠ i} E where
  M := P.M.submatrix Subtype.val Subtype.val
  v j := P.v j
  gram j k := P.gram j k
  pd j := P.pd j
  p j := P.p j
  pos j := P.pos j

def cross (z : E → ℂ) := (P.A i z * P.score i z).re
def partner := ∃ j, i ≠ j ∧ P.M i j ≠ 0

theorem drop_score (z : E → ℂ) :
    (P.drop i).Hscore (P.n i) z = P.score i z := by
  rw [Hscore_eq,score,sum_subtype (p := fun j => j ≠ i) _ (fun _ => by simp)]
  rfl

theorem drop_weight (z : E → ℂ) :
    P.w z = (P.drop i).w z * ((P.M i i).re ^ P.p i * (P.u i z)^P.p i) := by
  have hx : (P.M i i).re * P.u i z = ‖herm (P.v i) z‖^2 := by
    rw [P.u_eq,mul_div_cancel₀ _ (P.pd i).ne']
  rw [← Real.mul_rpow (P.pd i).le (show 0 ≤ P.u i z from sq_nonneg _),hx]
  unfold w productWeight
  rw [← prod_erase_mul _ _ (mem_univ i),prod_subtype (p := fun j => j ≠ i) _ (fun _ => by simp),
    ← mul_assoc]
  rfl

theorem cross_eq {z : E → ℂ} (hz : z ∈ P.Ω) :
    P.cross i z = (P.drop i).flow (P.n i) z / P.u i z := by
  have he : P.A i z * P.score i z = P.X i z * P.score i z / (P.u i z : ℂ) := by
    have hn := P.X_ne hz i
    have hc : conj (P.X i z) ≠ 0 := by simpa using hn
    rw [A,u_cast]
    field_simp
  rw [cross,he,Complex.div_ofReal_re,flow,P.drop_score]
  rfl

theorem drop_partner (h : P.partner i) : ∃ j, (P.drop i).X j (P.n i) ≠ 0 := by
  obtain ⟨j,hj,hx⟩ := h
  exact ⟨⟨j,Ne.symm hj⟩,(P.X_ne_iff _ _).mpr hx⟩

theorem no_score (h : ¬ P.partner i) (z : E → ℂ) : P.score i z = 0 := by
  refine sum_eq_zero fun j hj => ?_
  have he : P.X j (P.n i) = 0 := not_not.mp
    fun hn => h ⟨j,(mem_erase.mp hj).1.symm,(P.X_ne_iff j i).mp hn⟩
  rw [he,zero_div,mul_zero]

theorem transfer (φ : ℝ → ℝ) :
    (fun z => P.w z • (P.cross i z * φ (P.u i z))) =ᵐ[volume]
      fun z => (P.M i i).re ^ P.p i * ((P.drop i).w z •
        ((P.drop i).flow (P.n i) z * ((P.u i z)^P.p i / P.u i z * φ (P.u i z)))) := by
  filter_upwards [P.full] with z hz
  rw [smul_eq_mul,smul_eq_mul,P.drop_weight i,P.cross_eq i hz]
  ring

end PateAllOrders.Tilt.Model

end
