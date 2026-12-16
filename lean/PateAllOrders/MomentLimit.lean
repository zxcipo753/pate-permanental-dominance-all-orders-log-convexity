module

public import PateAllOrders.Sphere

@[expose] public section

noncomputable section

namespace PateAllOrders

open Finset Filter
open scoped Topology Classical ComplexOrder

theorem root_of_ratios {a : ℕ → ℝ} {r : ℝ} (ha : ∀ k, 0 < a k) (h0 : a 0 = 1)
    (hr : 0 < r) (ht : Tendsto (fun k => a (k+1) / a k) atTop (𝓝 r)) :
    Tendsto (fun k => a k ^ (k⁻¹ : ℝ)) atTop (𝓝 r) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp (ht.log hr.ne').cesaro
  rw [Real.exp_log hr] at h
  refine h.congr (fun k => ?_)
  dsimp only [Function.comp_apply]
  have e (i : ℕ) : Real.log (a (i+1) / a i) =
      Real.log (a (i+1)) - Real.log (a i) := Real.log_div (ha _).ne' (ha _).ne'
  simp_rw [e, sum_range_sub (fun i => Real.log (a i)), h0, Real.log_one, sub_zero]
  rw [Real.rpow_def_of_pos (ha k), mul_comm]

def radialFactor (m d k : ℕ) : ℝ :=
  (d.ascFactorial (k*m) : ℝ) / (k.factorial : ℝ)^m

theorem radialFactor_pos (m : ℕ) {d : ℕ} (hd : 0 < d) (k : ℕ) : 0 < radialFactor m d k := by
  have hp := (pow_pos hd (k*m)).trans_le (Nat.pow_succ_le_ascFactorial d _)
  unfold radialFactor
  positivity

theorem radialFactor_ratio (m : ℕ) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    radialFactor m d (k+1) / radialFactor m d k =
    ∏ i ∈ range m, ((d : ℝ) + k*m + i) / (k+1 : ℝ) := by
  have hp : 0 < (d.ascFactorial (k*m) : ℝ) := by
    exact_mod_cast (pow_pos hd (k*m)).trans_le (Nat.pow_succ_le_ascFactorial d _)
  have hp' : 0 < (k.factorial : ℝ) := by positivity
  have he : (∏ i ∈ range m, ((d : ℝ) + k*m + i)) = ((d+k*m).ascFactorial m : ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    exact prod_congr rfl fun _ _ => by simp only [Nat.cast_add, Nat.cast_mul]
  rw [radialFactor, radialFactor, Nat.add_one_mul, ← Nat.ascFactorial_mul_ascFactorial,
    Nat.factorial_succ, prod_div_distrib, he, prod_const, card_range]
  push_cast
  rw [mul_pow]
  field_simp

theorem radialFactor_root {m d : ℕ} (hm : 0 < m) (hd : 0 < d) :
    Tendsto (fun k : ℕ => radialFactor m d k ^ (k⁻¹ : ℝ)) atTop (𝓝 ((m : ℝ)^m)) := by
  apply root_of_ratios (radialFactor_pos m hd) (by simp [radialFactor]) (by positivity)
  have h (i : ℕ) : Tendsto (fun k : ℕ => ((d : ℝ) + k*m + i) / (k+1 : ℝ))
      atTop (𝓝 (m : ℝ)) := by
    have h1 := (tendsto_natCast_div_add_atTop (1 : ℝ)).mul_const (m : ℝ)
    have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ((d : ℝ) + i)
    have h3 := h1.add h2
    rw [one_mul, zero_mul, add_zero] at h3
    refine h3.congr (fun k => ?_)
    ring
  simp_rw [radialFactor_ratio m hd]
  simpa only [prod_const, card_range] using tendsto_finsetProd (range m) (fun i _ => h i)

namespace Fock

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [Nonempty D]
variable {A : Matrix I I ℂ}

theorem power_evaluation (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (k : ℕ) (hk : k ≠ 0) :
    radialFactor (Fintype.card I) 1 k * U v ^ k ≤ Q A k := by
  let w : Fin k × I → D → ℂ := fun p => v p.2
  have hw (x y : Fin k × I) : copies A k x y = ∑ j, star (w x j) * w y j := hv _ _
  let C := ((k * Fintype.card I).factorial : ℝ)
  have hc : 0 < C := by unfold C; positivity
  have hf : 0 ≤ F A k := permanent_re_nonneg (of_gram w hw)
  have h : U v ≤ (F A k / C) ^ (k⁻¹ : ℝ) := by
    apply csSup_le (exists_unit v)
    rintro _ ⟨z,hz,rfl⟩
    have e := evaluation w hw z hz
    have ev : value w z = value v z ^ k := by
      simp only [value, w, Fintype.prod_prod_type, prod_const, card_univ, Fintype.card_fin]
    rw [ev, norm_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul,
      Fintype.card_prod, Fintype.card_fin] at e
    have hh : (‖value v z‖^2)^k ≤ F A k / C := (le_div_iff₀' hc).mpr e
    have hh' := Real.rpow_le_rpow (pow_nonneg (sq_nonneg _) _) hh
      (inv_nonneg.mpr (Nat.cast_nonneg k))
    rwa [Real.pow_rpow_inv_natCast (sq_nonneg _) hk] at hh'
  have e := pow_le_pow_left₀ (U_nonneg v) h k
  rw [Real.rpow_inv_natCast_pow (div_nonneg hf hc.le) hk, le_div_iff₀' hc] at e
  rw [radialFactor, Nat.one_ascFactorial, div_mul_eq_mul_div, Q]
  exact div_le_div_of_nonneg_right e (by positivity)

variable [Nonempty I]

theorem moment_limit (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) :
    Tendsto (fun k : ℕ => Q A k ^ (k⁻¹ : ℝ)) atTop (𝓝 (R v)) := by
  let m := Fintype.card I
  have hm : 0 < m := Fintype.card_pos
  have hd : 0 < Fintype.card D := Fintype.card_pos
  have lim (d : ℕ) (h : 0 < d) :
      Tendsto (fun k : ℕ => (radialFactor m d k * U v ^ k) ^ (k⁻¹ : ℝ)) atTop (𝓝 (R v)) := by
    refine ((radialFactor_root hm h).mul_const (U v)).congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with k hk
    rw [Real.mul_rpow (radialFactor_pos _ h _).le (pow_nonneg (U_nonneg v) _),
      Real.pow_rpow_inv_natCast (U_nonneg v) hk]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim 1 Nat.one_pos) (lim _ hd) ?_ ?_
  · filter_upwards [eventually_ne_atTop (0 : ℕ)] with k hk
    exact Real.rpow_le_rpow (mul_nonneg (radialFactor_pos _ Nat.one_pos _).le
      (pow_nonneg (U_nonneg v) _)) (power_evaluation v hv k hk) (by positivity)
  · apply Eventually.of_forall
    intro k
    apply Real.rpow_le_rpow (Q_nonneg (of_gram v hv) k) _ (by positivity)
    rw [radialFactor, div_mul_eq_mul_div, Q]
    exact div_le_div_of_nonneg_right (radial_upper v hv k) (by positivity)

theorem sphere_lower (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) :
    ((Fintype.card I).factorial : ℝ) / (Fintype.card I : ℝ)^Fintype.card I * R v ≤ P A := by
  have h : 0 < (Fintype.card I : ℝ) := by positivity
  rw [R, ← mul_assoc, div_mul_cancel₀ _ (pow_pos h _).ne']
  exact factorial_lower v hv

theorem sphere_of_power (v : I → D → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    (h : ∀ k, 1 ≤ k → P A ^ k ≤ Q A k) : P A ≤ R v := by
  apply ge_of_tendsto (moment_limit v hv)
  filter_upwards [eventually_ge_atTop 1] with k hk
  have h0 : 0 ≤ P A := permanent_re_nonneg (of_gram v hv)
  have hp := Real.rpow_le_rpow (pow_nonneg h0 _) (h k hk) (inv_nonneg.mpr (Nat.cast_nonneg k))
  rwa [Real.pow_rpow_inv_natCast h0 (by omega)] at hp

end Fock

end PateAllOrders

end
