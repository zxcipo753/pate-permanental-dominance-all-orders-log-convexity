module

public import PateAllOrders.TopWeights

@[expose] public section

noncomputable section

namespace PateAllOrders.Bargmann

open Finset
open scoped Classical

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

def tr (U : Mat) := ∑ i, (U i i).re

def center (U : Mat) (c : ℝ) : Mat := fun i j => U i j - (if i = j then (c:ℂ) else 0)

theorem size_nn (U : Mat) : 0 ≤ sizeSq U :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem cross_cs (U V : Mat) : cross U V ^ 2 ≤ sizeSq U * sizeSq V := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  intro i _
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
  intro j _
  have h := Complex.re_sq_le_normSq (star (U i j) * V i j)
  rwa [← pow_two, ← Complex.sq_norm, norm_mul, norm_star, mul_pow] at h

theorem cross_sub (U V W : Mat) : cross U (V-W) = cross U V - cross U W := by
  simp only [cross,Matrix.sub_apply,mul_sub,Complex.sub_re,sum_sub_distrib]

theorem cross_one (U : Mat) : cross U 1 = tr U := by
  unfold cross tr
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact (h (mem_univ _)).elim

theorem cross_comm (U V : Mat) : cross U V = cross V U := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

theorem cross_center (U V : Mat) (a : ℝ) :
    cross U (center V a) = cross U V - a*tr U := by
  have e (i j : Fin 4) :
      (star (U i j) * center V a i j).re =
        (star (U i j) * V i j).re - if i = j then a*(U i i).re else 0 := by
    by_cases h : i = j
    · subst j
      rw [center,ite_eq_left rfl,ite_eq_left rfl,mul_sub,Complex.sub_re,
        Complex.re_mul_ofReal,Complex.star_def,Complex.conj_re,mul_comm a]
    · simp [center,h]
  rw [cross, cross]
  simp_rw [e, sum_sub_distrib]
  simp [tr, mul_sum]

theorem tr_center (U : Mat) (a : ℝ) : tr (center U a) = tr U - 4*a := by
  simp [tr,center,sum_sub_distrib]

theorem centered (U V : Mat) (a b : ℝ) :
    cross (center U a) (center V b) = cross U V - a*tr V - b*(tr U - 4*a) := by
  rw [cross_center, cross_comm _ V, cross_center, cross_comm V U, tr_center]

theorem centered_size (U : Mat) (a : ℝ) :
    sizeSq (center U a) = sizeSq U - a*tr U - a*(tr U - 4*a) := by
  rw [← cross_self,centered,cross_self]

theorem center_one (U : Mat) : center U 1 = U - 1 := by
  ext i j : 1
  simp [center,Matrix.one_apply]

theorem four_cross (U V W : Mat) {k : ℝ} (hu : tr U = 4)
    (hv : tr V = 4*k) (hw : tr W = 4*(k-1)) :
    4*((cross U V-4*k)-(cross U W-4*(k-1))) ≤
      sizeSq (V-W-1) + 4*sizeSq (U-1) := by
  let Y := U - 1
  let Z := V-W-1
  have ht : tr Z = 0 := by
    unfold Z
    rw [← center_one,tr_center]
    have h : tr (V-W) = tr V-tr W := by
      simp only [tr,Matrix.sub_apply,Complex.sub_re,sum_sub_distrib]
    rw [h,hv,hw]
    ring
  have he : cross Y Z = cross U V - cross U W - 4 := by
    unfold Y
    rw [cross_comm,cross_sub,cross_one,ht,sub_zero,cross_comm]
    unfold Z
    rw [cross_sub,cross_sub,cross_one,hu]
  have ha := cross_cs Y Z
  have h : 4 * cross Y Z ≤ sizeSq Z + 4 * sizeSq Y := by
    by_contra! h
    have hp : 0 ≤ sizeSq Z + 4 * sizeSq Y := by linarith [size_nn Z,size_nn Y]
    nlinarith [sq_nonneg (sizeSq Z-4*sizeSq Y),
      pow_lt_pow_left₀ h hp (by decide : (2:ℕ) ≠ 0)]
  rw [he] at h
  change _ ≤ sizeSq Z + 4*sizeSq Y
  linarith

theorem five_cross (U V : Mat) {k : ℝ} (hk : 0 ≤ k) (hu : tr U = 5)
    (hv : tr V = 5*k) (hb : sizeSq V ≤ (5*k)^2) :
    cross U V ≤ 25*k/4 + k*Real.sqrt (75*sizeSq (center U (5/4))/4) := by
  let y := sizeSq (center U (5/4))
  have hy : 0 ≤ y := size_nn _
  have hv' : sizeSq (center V (5*k/4)) ≤ 75*k^2/4 := by
    rw [centered_size,hv]
    linarith
  have h := (cross_cs (center U (5/4)) (center V (5*k/4))).trans
    (mul_le_mul_of_nonneg_left hv' hy)
  have hs : y * (75*k^2/4) = (k * Real.sqrt (75*y/4))^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  rw [hs,centered,hu,hv] at h
  have hel := (le_abs_self _).trans (sq_le_sq.mp h)
  rw [abs_of_nonneg (by positivity : 0 ≤ k * Real.sqrt (75*y/4))] at hel
  change _ ≤ 25*k/4 + k*Real.sqrt (75*y/4)
  linarith

end PateAllOrders.Bargmann

end
