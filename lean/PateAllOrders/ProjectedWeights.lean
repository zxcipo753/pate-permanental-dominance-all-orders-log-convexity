module

public import PateAllOrders.Projections
public import PateAllOrders.RankFour

@[expose] public section

noncomputable section

namespace PateAllOrders.Bargmann

open Contractions
open scoped Classical ComplexOrder

theorem four_arith {p a b k y z u : ℝ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (hk : 1 ≤ k) (h0 : a^2 ≤ b*y)
    (h1 : (a/(k*b)*b)^2*z ≤ (4*k-3)*b *
      (u-2*(a/(k*b))*(4*a)+(a/(k*b))^2*(4*k*b))) :
    (2*k^4 + 4*k^3 + k^2/(4*k-3)*z) * (a/(k^4*p*b)) ≤
      2*(y/(p*a)) + u/(p*a) := by
  have hk0 : 0 < k := by linarith
  have hs : 0 < 4*k-3 := by linarith
  have h : a^2*z + 4*k*(4*k-3)*a^2 ≤ k^2*(4*k-3)*b*u := by
    have ht := mul_le_mul_of_nonneg_left h1 (sq_nonneg k)
    have e : k^2 * ((4*k-3)*b * (u-2*(a/(k*b))*(4*a)+(a/(k*b))^2*(4*k*b))) =
        k^2*(4*k-3)*b*u - 4*k*(4*k-3)*a^2 := by field_simp; ring
    rw [e,show k^2*((a/(k*b)*b)^2*z) = a^2*z by field_simp] at ht
    linarith
  have hnum : 2*k^4 + 4*k^3 + k^2/(4*k-3)*z =
      ((2*k^4 + 4*k^3)*(4*k-3) + k^2*z)/(4*k-3) := by
    apply mul_right_cancel₀ hs.ne'
    rw [add_mul, mul_right_comm (k^2 / (4*k-3)) z (4*k-3), div_mul_cancel₀ _ hs.ne',
      div_mul_cancel₀ _ hs.ne']
  rw [hnum]
  apply le_of_mul_le_mul_left _ (show 0 < k^2*(4*k-3)*b*p*a by positivity)
  calc
    _ = 2*k^2*(4*k-3)*a^2 + (a^2*z + 4*k*(4*k-3)*a^2) := by
      have h1' : k^2*(4*k-3)*b*p*a * (((2*k^4 + 4*k^3)*(4*k-3) + k^2*z)/(4*k-3) * (a/(k^4*p*b))) =
          ((4*k-3) * (((2*k^4 + 4*k^3)*(4*k-3) + k^2*z)/(4*k-3))) * (k^2*b*p*a * (a/(k^4*p*b))) := by ring
      rw [h1', mul_div_cancel₀ _ hs.ne']
      field_simp [hk0.ne', hp.ne', ha.ne', hb.ne']
      ring
    _ ≤ 2*k^2*(4*k-3)*(b*y) + k^2*(4*k-3)*b*u :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity)) h
    _ = _ := by field_simp [hk0.ne', hp.ne', ha.ne', hb.ne']

theorem five_arith {p a b k y u w : ℝ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (hk : 1 ≤ k) (h0 : a^2 ≤ b*y)
    (h1 : (5*a)^2 ≤ (5*k-1)*b*u)
    (h2 : (4*5*a)^2 ≤ (5*k)*(5*k-1)*b*(2*w)) :
    (C k + 5*k + 2 + 10*k^3/(5*k-1)) * (a/(k^5*p*b)) ≤
      3*(y/(p*a)) + 2*(u/(p*a)) + w/(p*a) := by
  have hk0 : 0 < k := by linarith
  have hs : 0 < 5*k-1 := by linarith
  have e : C k + 5*k + 2 + 10*k^3/(5*k-1) =
      (3*k^5*(5*k-1) + 50*k^5 + 40*k^4)/(5*k-1) := by
    unfold C
    apply mul_right_cancel₀ hs.ne'
    simp only [add_mul, div_mul_cancel₀ _ hs.ne']
    ring
  rw [e]
  apply le_of_mul_le_mul_left _ (show 0 < k*(5*k-1)*b*p*a by positivity)
  calc
    _ = 3*k*(5*k-1)*a^2 + 2*k*(5*a)^2 + (4*5*a)^2/10 := by
      have h1' : k*(5*k-1)*b*p*a * ((3*k^5*(5*k-1) + 50*k^5 + 40*k^4)/(5*k-1) * (a/(k^5*p*b))) =
          ((5*k-1) * ((3*k^5*(5*k-1) + 50*k^5 + 40*k^4)/(5*k-1))) * (k*b*p*a * (a/(k^5*p*b))) := by ring
      rw [h1', mul_div_cancel₀ _ hs.ne']
      field_simp [hk0.ne', hp.ne', ha.ne', hb.ne']
      ring
    _ ≤ 3*k*(5*k-1)*(b*y) + 2*k*((5*k-1)*b*u) + (5*k)*(5*k-1)*b*(2*w)/10 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity))
        (mul_le_mul_of_nonneg_left h1 (by positivity))) (div_le_div_of_nonneg_right h2 (by norm_num))
    _ = _ := by
      field_simp [hk0.ne', hp.ne', ha.ne', hb.ne']
      ring

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

theorem raw_ratio (A : Matrix I I ℂ) (t : ℕ) :
    ratio A (t+1) = F A (t+1) / (((t:ℝ)+1)^Fintype.card I * P A * F A t) := by
  rw [ratio,Nat.add_sub_cancel,Q,Q,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_pow,
    ← mul_div_assoc (P A),div_mul_eq_div_div (F A (t+1)),div_div_div_cancel_right₀
      (show (t.factorial:ℝ)^Fintype.card I ≠ 0 by positivity),div_div, mul_assoc]

def changeSq (p : Form (Fin 4)) (k : ℕ) :=
  sizeSq (gamma (p^k) - gamma (p^(k-1)) - 1)

theorem four_projection (ha : A.PosSemidef) (hd : PositiveDiag A) (hm : Fintype.card I = 4)
    (v : I → Fin 4 → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x)*v j x)
    (k : ℕ) (hk : 2 ≤ k) :
    (2*(k:ℝ)^4 + 4*(k:ℝ)^3 + (k:ℝ)^2/(4*k-3)*changeSq (linProd v) k) *
      ratio A k ≤ 2*W A k 0 + W A k 1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  let f := linProd v
  have hf : f.IsHomogeneous 4 := by simpa [hm] using lin_hom v
  have e (j : ℕ) : sq (f^j) = F A j := norm_powers v hv j
  have hp : 0 < sq (f*f^t) := by rw [← pow_succ',e]; exact F_pos ha hd _
  have hg : 0 < sq (f^t) := by rw [e]; exact F_pos ha hd _
  let r := F A (t+1) / (((t:ℝ)+1)*F A t)
  have hr : ((t:ℝ)+1)*r*sq (f^t) = sq (f*f^t) := by
    rw [← pow_succ',e,e]
    have h := F_pos ha hd t
    unfold r
    field_simp
  have h0 := projection_zero f (f^t)
  have h1 := projection_error hf t hp hg hr
  rw [← pow_succ',e,e] at h0
  simp only [← pow_succ',e,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at h1
  rw [show 4*(t:ℝ)+1 = 4*((t:ℝ)+1)-3 by ring,
    show 4+4*(t:ℝ) = 4*((t:ℝ)+1) by ring] at h1
  rw [raw_ratio, hm, Nat.cast_succ, changeSq, Nat.succ_sub_one, W, W, mass_eq v hv, mass_eq v hv]
  exact four_arith (P_pos ha hd) (F_pos ha hd _) (F_pos ha hd _)
    (by linarith [(Nat.cast_nonneg (α := ℝ) t)]) h0 h1

theorem five_projection (ha : A.PosSemidef) (hd : PositiveDiag A) (hm : Fintype.card I = 5)
    (v : I → Fin 4 → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x)*v j x)
    (k : ℕ) (hk : 2 ≤ k) :
    (C k + 5*(k:ℝ) + 2 + 10*(k:ℝ)^3/(5*k-1))*ratio A k ≤
      3*W A k 0 + 2*W A k 1 + W A k 2 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  let f := linProd v
  have hf : f.IsHomogeneous 5 := by simpa [hm] using lin_hom v
  have e (j : ℕ) : sq (f^j) = F A j := norm_powers v hv j
  have h0 := projection_zero f (f^t)
  have h1 := projection_one hf (hf.pow t)
  have h2 := projection_two (m := 4) hf (hf.pow t)
  simp only [← pow_succ',e,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,
    show 4+5*(t:ℝ) = 5*((t:ℝ)+1)-1 by ring] at h0 h1 h2
  rw [sub_add_cancel,show (4:ℝ)+1 = 5 by norm_num] at h2
  rw [raw_ratio,hm,Nat.cast_succ,W,W,W,mass_eq v hv,mass_eq v hv,mass_eq v hv]
  exact five_arith (P_pos ha hd) (F_pos ha hd _) (F_pos ha hd _)
    (by linarith [(Nat.cast_nonneg (α := ℝ) t)]) h0 h1 h2

end PateAllOrders.Bargmann

end
