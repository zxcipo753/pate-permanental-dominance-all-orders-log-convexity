module

public import PateAllOrders.Consequences

@[expose] public section

noncomputable section

namespace PateAllOrders

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

theorem strict_pair {m a b s t : ℝ} (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (ha' : a < m) (hab : a+b ≤ 2*m) (hs : 0 < s) (hst : s < t) (ht : t ≤ 1) :
    (m+(a-m)*t)*(m+(b-m)*t) < (m+(a-m)*s)*(m+(b-m)*s) := by
  have he : 0 < m*(2*m-a-b) - (s+t)*(a-m)*(b-m) := by
    rcases lt_or_ge m b with h | h
    · have h1 := mul_neg_of_neg_of_pos (sub_neg.mpr ha') (sub_pos.mpr h)
      have h2 := mul_neg_of_pos_of_neg (show 0 < s+t by linarith) h1
      nlinarith [mul_nonneg hm.le (show 0 ≤ 2*m-a-b by linarith)]
    · have h0 := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha'.le) (sub_nonpos.mpr h)
      have h1 := mul_le_mul_of_nonneg_right (show s+t ≤ 2 by linarith) h0
      nlinarith [mul_pos hb (sub_pos.mpr ha'),mul_nonneg ha.le (sub_nonneg.mpr h)]
  nlinarith [mul_pos (sub_pos.mpr hst) he]

theorem bFactor_strict {m d : ℕ} (hd : 0 < d) (hr : 2*d ≤ m+2) (hm : d < m) :
    StrictMono (bFactor m d) := by
  intro p q hpq
  let x (t i : ℕ) := ((m:ℝ)*t + d+i)/((t:ℝ)+1)
  have he (t : ℕ) : bFactor m d t ^ 2 =
      ∏ i ∈ range (m-1), x t i * x t (m-1-1-i) := by
    rw [prod_mul_distrib, prod_range_reflect, pow_two]
    rfl
  have ex (t i : ℕ) :
      x t i = (m:ℝ)+((d:ℝ)+i-m)*(1/((t:ℝ)+1)) := by
    unfold x
    field_simp
    ring
  have hl (i : ℕ) (hi : i ∈ range (m-1)) :
      ((d:ℝ)+i)+((d:ℝ)+(m-1-1-i:ℕ)) ≤ 2*m := by
    have := mem_range.mp hi
    exact_mod_cast (show d+i+(d+(m-1-1-i)) ≤ 2*m by omega)
  have ht : 1/((q:ℝ)+1) < 1/((p:ℝ)+1) :=
    one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hpq 1)
  have hp : 1/((p:ℝ)+1) ≤ 1 := (div_le_one₀ (by positivity)).mpr (by simp)
  have h : bFactor m d p ^ 2 < bFactor m d q ^ 2 := by
    rw [he,he]
    apply prod_lt_prod₀ (fun _ _ => by unfold x; positivity)
    · intro i hi
      simp only [ex]
      exact reflected_pair (Nat.cast_nonneg m) (by positivity) (by positivity) (hl i hi)
        (by positivity) ht.le (ht.le.trans hp) hp
    · have hi : 0 ∈ range (m-1) := mem_range.mpr (by omega)
      refine ⟨0,hi,?_⟩
      simp only [ex]
      exact strict_pair (m := (m:ℝ)) (by exact_mod_cast hd.trans hm) (by positivity) (by positivity)
        (by simpa only [Nat.cast_zero,add_zero] using (show (d:ℝ) < m by exact_mod_cast hm))
        (hl 0 hi) (by positivity) ht hp
  by_contra! hn
  exact h.not_ge (pow_le_pow_left₀ (bFactor_pos m hd q).le hn _)

theorem root_ratio_ceiling {q : ℕ → ℝ} {r : ℝ} (hp : ∀ n, 0 < q n)
    (ht : Tendsto (fun k : ℕ => q k ^ (k⁻¹:ℝ)) atTop (𝓝 r))
    (h : Monotone (fun n => q (n+1)/q n)) (j : ℕ) :
    q (j+1)/q j ≤ r := by
  let b := q (j+1)/q j
  let c := q j/b^j
  have hb : 0 < b := div_pos (hp _) (hp _)
  have hc : 0 < c := div_pos (hp _) (pow_pos hb j)
  have hg (k : ℕ) (hk : j ≤ k) : c*b^k ≤ q k := by
    induction k, hk using Nat.le_induction with
    | base => exact (div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')).le
    | succ k hk ih =>
      rw [pow_succ,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right ih hb.le).trans ((le_div_iff₀' (hp k)).mp (h hk))
  have hl : Tendsto (fun k : ℕ => c ^ (k⁻¹:ℝ)) atTop (𝓝 1) := by
    have h' := (Real.continuous_const_rpow hc.ne').continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa only [Function.comp_def,Real.rpow_zero] using h'
  have hh := hl.mul_const b
  rw [one_mul] at hh
  apply le_of_tendsto_of_tendsto hh ht
  filter_upwards [eventually_ge_atTop j,eventually_ne_atTop (0:ℕ)] with k hk hk'
  have hu := Real.rpow_le_rpow (mul_pos hc (pow_pos hb _)).le (hg k hk)
    (inv_nonneg.mpr (Nat.cast_nonneg k))
  rwa [Real.mul_rpow hc.le (pow_pos hb k).le,Real.pow_rpow_inv_natCast hb.le hk'] at hu

variable {I E : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype E] [Nonempty E]
  {A : Matrix I I ℂ}

theorem all_ratio_bounds (v : I → E → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x)
    (hd : PositiveDiag A) (hr : 2*A.rank ≤ Fintype.card I+2) (j : ℕ) :
    Q A (j+1)/Q A j ≤ Fock.R v ∧
    (A.rank < Fintype.card I →
      Q A (j+1)^2 < Q A j*Q A (j+2) ∧ Q A (j+1)/Q A j < Fock.R v) := by
  have ha := of_gram v hv
  have hp := Q_pos ha hd
  have h : Monotone (fun n => Q A (n+1)/Q A n) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [div_le_div_iff₀ (hp _) (hp _),← pow_two,mul_comm (Q A (n+1+1))]
    exact sharp_lc ha hd hr n
  have hb := root_ratio_ceiling hp (Fock.moment_limit v hv) h
  refine ⟨hb j,fun hm => ?_⟩
  have hd' := rank_positive ha hd
  have hu := (one_lt_div (bFactor_pos _ hd' j)).mpr
    (bFactor_strict hd' hr hm (Nat.lt_succ_self j))
  have hq := (lt_mul_of_one_lt_right (div_pos (hp (j+1)) (hp j)) hu).trans_le
    (corrected_ratio ha hd j)
  refine ⟨?_,hq.trans_le (hb (j+1))⟩
  rwa [div_lt_div_iff₀ (hp _) (hp _),← pow_two,mul_comm (Q A (j+2))] at hq

end PateAllOrders

end
