module

public import PateAllOrders.GramIsometry
public import PateAllOrders.SmallRank

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder

variable {I D E : Type} [Fintype I] [Fintype D] [Fintype E]

def join (x : D → ℂ) (y : E → ℂ) : D ⊕ E → ℂ := Sum.elim x y

theorem herm_join (x z : D → ℂ) (y w : E → ℂ) :
    herm (join x y) (join z w) = herm x z + herm y w := by
  rw [herm, dotProduct, Fintype.sum_sum_type]
  rfl

theorem gauss_join (x : D → ℂ) (y : E → ℂ) :
    gauss (join x y) = gauss x * gauss y := by
  rw [gauss, Fintype.prod_sum_type]
  rfl

theorem integral_join (g : (D ⊕ E → ℂ) → ℝ)
    (h : (D → ℂ) → ℝ) (k : (E → ℂ) → ℝ)
    (he : ∀ x y, g (join x y) = h x * k y) :
    (∫ z, g z) = (∫ x, h x) * ∫ y, k y := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : D ⊕ E => ℂ)).symm
  have hp : MeasurePreserving e volume volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : D ⊕ E => ℂ)
  rw [← hp.integral_comp e.measurableEmbedding g, ← integral_prod_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  have hz : e z = join z.1 z.2 := by
    funext i
    cases i <;> rfl
  dsimp only
  rw [hz, he]

theorem value_join (v : I → D → ℂ) (w : I → E → ℂ) (x : D → ℂ) (y : E → ℂ) :
    value (fun i => join (v i) (w i)) (join x y) =
      ∏ i, (herm (v i) x + herm (w i) y) := by
  change (∏ i, herm (join (v i) (w i)) (join x y)) = _
  simp_rw [herm_join]

theorem mass_left (v : I → D → ℂ) (E : Type) [Fintype E] (t : ℝ) :
    mass (fun i => join (v i) (0 : E → ℂ)) 0 t = mass v 0 t := by
  have he (x : D → ℂ) (y : E → ℂ) :
      radialReal (fun i => join (v i) (0 : E → ℂ)) 0 t (join x y) =
        radialReal v 0 t x * gauss y := by
    have hv : value (fun i => join (v i) (0 : E → ℂ)) (join x y) = value v x := by
      rw [value_join v (fun _ => 0)]
      change _ = ∏ i, herm (v i) x
      simp only [herm, star_zero, zero_dotProduct, add_zero]
    rw [radialReal, radialReal, hv, gauss_join, pow_zero, pow_zero, mul_one, mul_one,
      mul_right_comm]
  simpa only [mass, gauss_total, mul_one] using integral_join _ _ _ he

theorem mass_right (D : Type) [Fintype D] (w : I → E → ℂ) (t : ℝ) :
    mass (fun i => join (0 : D → ℂ) (w i)) 0 t = mass w 0 t := by
  have he (x : D → ℂ) (y : E → ℂ) :
      radialReal (fun i => join (0 : D → ℂ) (w i)) 0 t (join x y) =
        gauss x * radialReal w 0 t y := by
    have hw : value (fun i => join (0 : D → ℂ) (w i)) (join x y) = value w y := by
      rw [value_join (fun _ => 0) w]
      change _ = ∏ i, herm (w i) y
      simp only [herm, star_zero, zero_dotProduct, zero_add]
    rw [radialReal, radialReal, hw, gauss_join, pow_zero, pow_zero, mul_one, mul_one,
      mul_assoc]
  simpa only [mass, gauss_total, one_mul] using integral_join _ _ _ he

variable {A : Matrix I I ℂ}

theorem mass_gram (v : I → D → ℂ) (w : I → E → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    (hw : ∀ i j, A i j = ∑ x, star (w i x) * w j x) (t : ℝ) :
    mass v 0 t = mass w 0 t := by
  rw [← mass_left v E t, ← mass_right D w t]
  apply mass_isometry
  intro i j
  have h : herm (v i) (v j) = herm (w i) (w j) := (hv i j).symm.trans (hw i j)
  rw [herm_join, herm_join, h]
  simp only [herm, dotProduct_zero, add_zero, zero_add]

theorem mass_zero_weight (v : I → D → ℂ) (t : ℝ) :
    mass v 0 t = ∫ z, gauss z * ‖value v z‖^(2*t) := by
  have he (z : D → ℂ) : radialReal v 0 t z = gauss z * ‖value v z‖^(2*t) := by
    rw [radialReal, pow_zero, mul_one, Real.rpow_mul (norm_nonneg _), Real.rpow_two]
  simp only [mass, he]

theorem continuous_rank [DecidableEq I] [Nonempty I] (ha : A.PosSemidef)
    (v : I → D → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    (hd : PositiveDiag A) (hr : 2*A.rank ≤ Fintype.card I+1) :
    ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => Real.log
      ((∫ z, gauss z * ‖value v z‖^(2*t)) / Real.Gamma (1+t)^Fintype.card I)) := by
  obtain ⟨w,hw⟩ := minimal_gram ha
  let ne : Nonempty (Fin A.rank) := ⟨⟨0,rank_positive ha hd⟩⟩
  apply (continuous_log_convexity w hw hd (by rwa [Fintype.card_fin])).congr
  intro t _
  dsimp only
  rw [← mass_zero_weight, ← mass_zero_weight, mass_gram w v hw hv]

end PateAllOrders.Fock

end
