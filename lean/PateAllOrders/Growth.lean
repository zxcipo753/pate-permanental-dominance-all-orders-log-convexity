module

public import PateAllOrders.SharpSphere
public import PateAllOrders.LogVariance
public import PateAllOrders.Extremes
public import PateAllOrders.Increments

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open Real

variable {I E : Type} [Fintype I] [Fintype E] [Nonempty I] [Nonempty E] [DecidableEq I]
variable {A : Matrix I I ℂ} (v : I → E → ℂ)
variable (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag A)
variable (hc : ConvexOn ℝ (Set.Ici 0) (logMoment v))

omit [Nonempty I] [Nonempty E] [DecidableEq I] in
theorem origin : logMoment v 0 = 0 := by rw [logMoment,normalized_zero,log_one]

include hv hd hc

theorem strict_log (hn : ¬ Diag A) : StrictConvexOn ℝ (Set.Ici 0) (logMoment v) := by
  have ha := of_gram v hv
  have h : P A^2 < Q A 2 := lt_of_le_of_ne (second_floor ha hd)
    (fun he => hn ((first_center_eq ha hd).mp he.symm))
  apply Secant.strict_of_midpoint hc (continuous_log v hv hd) (fun _ hx => smooth_log v hv hd hx)
  have hh := log_lt_log (pow_pos (P_pos ha hd) 2) h
  rw [log_pow] at hh
  have he : normalized v 2 = Q A 2 := by simpa using normalized_nat v hv 2
  rw [origin,zero_add,logMoment,logMoment,normalized_one v hv,he]
  simpa using hh

omit [Nonempty E] [Nonempty I] hc in
theorem diagonal_log (h : Diag A) {s : ℝ} (hs : 0 ≤ s) :
    logMoment v s = s * log (P A) := by
  rw [logMoment,orthogonal_moment v hv h hs,log_rpow (P_pos (of_gram v hv) hd)]

theorem step_compare {x y t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (ht : 0 ≤ t) :
    normalized v (x+t) / normalized v x ≤ normalized v (y+t) / normalized v y ∧
    (normalized v (x+t) / normalized v x < normalized v (y+t) / normalized v y ↔
      ¬ Diag A ∧ x < y ∧ 0 < t) := by
  have hp := fun {s} h => normalized_pos v hv hd (s := s) h
  have hy := hx.trans hxy
  have h1 := hp (add_nonneg hx ht)
  have h2 := hp (add_nonneg hy ht)
  rw [← log_le_log_iff (div_pos h1 (hp hx)) (div_pos h2 (hp hy)),
      ← log_lt_log_iff (div_pos h1 (hp hx)) (div_pos h2 (hp hy)),
      log_div h1.ne' (hp hx).ne',log_div h2.ne' (hp hy).ne']
  refine ⟨Secant.monotone_step hc hx hxy ht,?_,?_⟩
  · intro h
    change logMoment v (x+t) - logMoment v x < logMoment v (y+t) - logMoment v y at h
    refine ⟨fun hD => ?_,hxy.lt_of_ne (by intro e; rw [e] at h; exact lt_irrefl _ h),?_⟩
    · rw [diagonal_log v hv hd hD (add_nonneg hx ht),diagonal_log v hv hd hD hx,
        diagonal_log v hv hd hD (add_nonneg hy ht),diagonal_log v hv hd hD hy] at h
      linarith
    · exact ht.lt_of_ne (fun e => by simp [← e] at h)
  · rintro ⟨hn,hx',ht'⟩
    exact Secant.strict_step (strict_log v hv hd hc hn) hx hx' ht'

theorem real_super {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    normalized v x * normalized v y ≤ normalized v (x+y) ∧
    (normalized v x * normalized v y < normalized v (x+y) ↔ ¬ Diag A ∧ 0 < x ∧ 0 < y) := by
  have h := step_compare v hv hd hc le_rfl hx hy
  rwa [zero_add,normalized_zero,div_one,le_div_iff₀' (normalized_pos v hv hd hx),
    lt_div_iff₀' (normalized_pos v hv hd hx)] at h

theorem real_power {t : ℝ} (ht : 1 ≤ t) :
    (P A)^t ≤ normalized v t ∧ ((P A)^t < normalized v t ↔ ¬ Diag A ∧ 1 < t) := by
  have hp := P_pos (of_gram v hv) hd
  have ht' := zero_le_one.trans ht
  have h1 := rpow_pos_of_pos hp t
  have h2 := normalized_pos v hv hd ht'
  rw [← log_le_log_iff h1 h2,← log_lt_log_iff h1 h2,log_rpow hp,← normalized_one v hv]
  refine ⟨Secant.linear_lower hc (origin v) ht,?_,?_⟩
  · intro h
    rw [normalized_one v hv] at h
    change _ < logMoment v t at h
    exact ⟨fun hD => by rw [diagonal_log v hv hd hD ht'] at h; exact lt_irrefl _ h,
      ht.lt_of_ne fun e => by rw [← e,one_mul,logMoment,normalized_one v hv] at h; exact lt_irrefl _ h⟩
  · rintro ⟨hn,ht1⟩
    exact Secant.linear_strict (strict_log v hv hd hc hn) (origin v) ht1

theorem powers (k : ℕ) (hk : 1 ≤ k) : P A ^ k ≤ Q A k := by
  have h := (real_power v hv hd hc (t := k) (by exact_mod_cast hk)).1
  rwa [rpow_natCast,normalized_nat v hv] at h

theorem sphere_pos : 0 < R v :=
  (P_pos (of_gram v hv) hd).trans_le (sphere_of_power v hv (powers v hv hd hc))

theorem asymptotic_slope :
    Tendsto (fun k : ℕ => logMoment v k / (k:ℝ)) atTop (𝓝 (log (R v))) := by
  refine ((normalized_limit v hv).log (sphere_pos v hv hd hc).ne').congr fun k => ?_
  rw [log_rpow (normalized_pos v hv hd (Nat.cast_nonneg _)),logMoment,div_eq_mul_inv,mul_comm]

theorem upper_growth {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    normalized v y ≤ (R v)^(y-x) * normalized v x ∧
    (normalized v y < (R v)^(y-x) * normalized v x ↔ ¬ Diag A ∧ x < y) := by
  have hr := sphere_pos v hv hd hc
  have hp := normalized_pos v hv hd hx
  have hq := normalized_pos v hv hd (hx.trans hxy)
  have hu := mul_pos (rpow_pos_of_pos hr (y-x)) hp
  rw [← log_le_log_iff hq hu,← log_lt_log_iff hq hu,
    log_mul (rpow_pos_of_pos hr _).ne' hp.ne',log_rpow hr,
    ← sub_le_iff_le_add,← sub_lt_iff_lt_add]
  have hl := asymptotic_slope v hv hd hc
  refine ⟨Secant.upper hc hl hx hxy,?_,?_⟩
  · intro h
    change logMoment v y - logMoment v x < _ at h
    refine ⟨fun hD => ?_,hxy.lt_of_ne (fun e => by simp [e] at h)⟩
    have he := sphere_of_eq_powers v hv (fun k _ => diagonal_copies (of_gram v hv) hD k)
    rw [he,diagonal_log v hv hd hD (hx.trans hxy),diagonal_log v hv hd hD hx] at h
    linarith
  · rintro ⟨hn,hxy'⟩
    have h1 := Secant.strict_step (strict_log v hv hd hc hn) hx
      (show x < x+1 by linarith) (sub_pos.mpr hxy')
    have h2 := Secant.upper hc hl (show 0 ≤ x+1 by linarith)
      (show x+1 ≤ y+1 by linarith)
    rw [show x+(y-x)=y by ring,show x+1+(y-x)=y+1 by ring] at h1
    rw [show y+1-(x+1) = y-x by ring] at h2
    exact h1.trans_le h2

theorem slope_bound {s : ℝ} (hs : 0 < s) :
    deriv (logMoment v) s ≤ log (R v) ∧ (¬ Diag A → deriv (logMoment v) s < log (R v)) := by
  have h := hc.deriv_le_slope hs.le (show s+1 ∈ Set.Ici (0:ℝ) from by
    rw [Set.mem_Ici]; linarith) (by linarith) (smooth_log v hv hd hs).differentiableAt
  rw [slope_def_field,add_sub_cancel_left,div_one] at h
  have hl := asymptotic_slope v hv hd hc
  have h2 := Secant.upper hc hl hs.le (show s ≤ s+1 by linarith)
  rw [add_sub_cancel_left,one_mul] at h2
  refine ⟨h.trans h2,fun hn => ?_⟩
  have h3 := Secant.strict_step (strict_log v hv hd hc hn) hs.le
    (show s < s+1 by linarith) zero_lt_one
  have h4 := Secant.upper hc hl (by linarith : 0 ≤ s+1) (show s+1 ≤ s+1+1 by linarith)
  rw [add_sub_cancel_left,one_mul] at h4
  exact h.trans_lt (h3.trans_le h4)

end PateAllOrders.Fock

end
