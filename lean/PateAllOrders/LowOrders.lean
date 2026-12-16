module

public import PateAllOrders.Defect
public import PateAllOrders.ProjectedWeights
public import PateAllOrders.GradientBounds

@[expose] public section

noncomputable section

namespace PateAllOrders.RankCases

open Bargmann Contractions
open scoped Classical ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

theorem power_trace (ha : A.PosSemidef) (hd : PositiveDiag A)
    (v : I → Fin 4 → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x)*v j x) (k : ℕ) :
    tr (gamma (linProd v ^ k)) = Fintype.card I * (k:ℝ) ∧
    sizeSq (gamma (linProd v ^ k)) ≤ ((Fintype.card I:ℝ) * k)^2 := by
  have hp : 0 < Bargmann.sq (linProd v ^ k) := by rw [norm_powers v hv]; exact F_pos ha hd _
  have h := (lin_hom v).pow k
  simpa only [tr,Nat.cast_mul] using And.intro (gamma_trace h hp) (gamma_bound h hp)

theorem four_estimates : FourEstimates := by
  intro J _ _ M hm ha hd v hv
  let G (k : ℕ) := gamma (linProd v ^ k)
  let U := gamma (linProd v)
  have hG (k : ℕ) : tr (G k) = 4*(k:ℝ) := by
    simpa only [hm,Nat.cast_ofNat] using (power_trace ha hd v hv k).1
  have hU : tr U = 4 := by simpa only [G,pow_one,Nat.cast_one,mul_one] using hG 1
  have hd' : defect M v = sizeSq (U-1) := by
    unfold U
    rw [gamma_eq v hv]
    rfl
  have he (k : ℕ) : W M k 3 = cross U (G k) := W_next v hv hm _
  have hbase : 1 + defect M v/8 ≤ ratio M 2 := by
    have hb := four_start ha hd hm
    have hz : G 1 = U := by simp [G,U]
    rw [he, hz, Bargmann.cross_self] at hb
    rw [hd',← center_one,centered_size,hU]
    linarith
  let c (i : ℕ) := cross U (G (i-1)) - 4*((i-1:ℕ):ℝ)
  refine ⟨⟨defect_zero v hv hd,?_⟩,hbase,changeSq (linProd v),c,?_,
    fun _ _ => size_nn _,?_,four_projection ha hd hm v hv,?_⟩
  · intro h
    have hr : ratio M 2 = 1 := by
      have hp := P_pos ha hd
      rw [ratio,diagonal_copies ha h,diagonal_copies ha h]
      rw [show 2-1 = (1:ℕ) by decide,pow_one,pow_two,div_self (mul_ne_zero hp.ne' hp.ne')]
    linarith [defect_nonneg M v]
  · have hz : G (2-1) = U := by simp [G,U]
    unfold c
    rw [hz, Bargmann.cross_self, hd', ← center_one, centered_size, hU]
    norm_num
  · intro k hk
    have hs := hG (k-1)
    rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at hs
    simp only [c,Nat.add_sub_cancel,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,hd']
    exact four_cross U _ _ hU (hG k) hs
  · intro k _
    have h := W_top v hv hd k
    rw [hm] at h
    rw [he,h]
    simp only [c,Nat.add_sub_cancel]
    ring

theorem five_estimates : FiveEstimates := by
  intro J _ _ M hm hr ha hd
  obtain ⟨v,hv⟩ : ∃ v : J → Fin 4 → ℂ, ∀ i j, M i j = ∑ x, star (v i x)*v j x := by
    rw [← hr]
    exact minimal_gram ha
  let U := gamma (linProd v)
  let η := sizeSq (center U (5/4))
  have ht (k : ℕ) : tr (gamma (linProd v ^ k)) = 5*(k:ℝ) ∧
      sizeSq (gamma (linProd v ^ k)) ≤ (5*(k:ℝ))^2 := by
    simpa only [hm,Nat.cast_ofNat] using power_trace ha hd v hv k
  have hu : tr U = 5 := by simpa only [pow_one,Nat.cast_one,mul_one] using (ht 1).1
  have hn : 0 ≤ η := size_nn _
  refine ⟨η,Real.sqrt (75*η/4),hn,(Real.sq_sqrt (by positivity)).le,?_,
    five_projection ha hd hm v hv,?_⟩
  · have hb := five_start ha hd hm
    rw [W_next v hv (n := 4) hm, pow_one, Bargmann.cross_self] at hb
    unfold η
    rw [centered_size,hu]
    unfold U
    linarith
  · intro k _
    have h := W_top v hv hd k
    rw [hm] at h
    rw [h,W_next v hv (n := 4) hm,mul_one]
    exact add_le_add (five_cross U _ (Nat.cast_nonneg k) hu (ht k).1 (ht k).2) le_rfl

end PateAllOrders.RankCases

end
