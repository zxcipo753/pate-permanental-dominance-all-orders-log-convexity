module

public import PateAllOrders.TopWeights

@[expose] public section

noncomputable section

namespace PateAllOrders.Bargmann

open Finset MvPolynomial
open scoped Classical

variable {D : Type} [Fintype D] {n : ℕ} {f : Form D}

theorem diff_mul (v : D → ℂ) (p q : Form D) :
    diff v (p*q) = diff v p * q + p * diff v q := by
  simp only [diff,pderiv_mul,mul_add,sum_add_distrib,sum_mul,mul_sum,mul_assoc]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem diff_line (v w : D → ℂ) : diff v (line w) = C (entry w v) := by
  simp only [diff,d_line,entry,map_sum,map_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem entry_self (v : D → ℂ) :
    entry v v = ((∑ i, ‖v i‖^2 : ℝ) : ℂ) := by
  simp only [entry,norm_square,Complex.ofReal_sum]

theorem line_norm (v : D → ℂ) (p : Form D) :
    sq (line v*p) = (∑ i, ‖v i‖^2) * sq p + sq (diff v p) := by
  rw [sq,line_adj,diff_mul,diff_line,entry_self,ip_add,ip_scale,Complex.add_re,real_mul_re,
    ← flip (line v * diff v p) p,line_adj,← sq_cast]
  simp only [sq, Complex.star_def, Complex.conj_re, Complex.ofReal_re]

theorem diff_bound (hf : f.IsHomogeneous n) (v : D → ℂ) :
    sq (diff v f) ≤ (∑ i, ‖v i‖^2) * (n * sq f) := by
  let q := diff v f
  have hq := sq_nn q
  rcases hq.eq_or_lt with hz | hh
  · rw [show sq (diff v f) = 0 from hz.symm]
    exact mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (sq_nn f))
  have hu : ‖ip q q‖ ^ 2 ≤ (∑ i, ‖v i‖^2) * ∑ i, ‖ip q (pderiv i f)‖^2 := by
    have he : ip q q = ∑ i, v i * ip q (pderiv i f) := by
      change ip q (∑ i, C (v i) * pderiv i f) = _
      simp only [ip_sum, ip_scale]
    rw [he]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    simp only [norm_mul]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  rw [← sq_cast,Complex.norm_real,Real.norm_of_nonneg hq,pow_two] at hu
  apply le_of_mul_le_mul_left _ hh
  rw [mul_left_comm (sq q),← energy_eq hf,mul_sum _ _ (sq q)]
  exact hu.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => cs _ _)
    (sum_nonneg fun _ _ => sq_nonneg _))

theorem coordinate_bound (hf : f.IsHomogeneous n) (p : Form D) :
    ∑ i, ‖ip (X i*f) p‖^2 ≤ ((n:ℝ)+1) * sq f * sq p := by
  let z (i : D) := ip (X i * f) p
  let v (i : D) := star (z i)
  let s := ∑ i, ‖z i‖^2
  have hs : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  have hu : sq (line v*f) ≤ s * (((n:ℝ)+1)*sq f) := by
    rw [line_norm]
    have hd := diff_bound hf v
    have e : (∑ i, ‖v i‖^2) = s := by simp only [v,s,norm_star]
    rw [e] at hd ⊢
    linarith
  have he : ip (line v*f) p = (s:ℂ) := by
    rw [line,sum_mul,ip_sum',show (s:ℂ) = ∑ i, ((‖z i‖^2 : ℝ) : ℂ) from Complex.ofReal_sum ..]
    exact sum_congr rfl fun i _ => by rw [mul_assoc,ip_scale',star_star]; exact norm_square _
  have h := (cs (line v*f) p).trans (mul_le_mul_of_nonneg_right hu (sq_nn p))
  rw [he,Complex.norm_real,Real.norm_of_nonneg hs,pow_two,mul_assoc s] at h
  rcases hs.eq_or_lt with ht | ht
  · change s ≤ _
    rw [← ht]
    exact mul_nonneg (mul_nonneg (by positivity) (sq_nn _)) (sq_nn _)
  exact le_of_mul_le_mul_left h ht

theorem coordinate_ip (p : Form D) (i j : D) :
    ip (X i * p) (X j * p) =
      (if j = i then ip p p else 0) + gramD p j i := by
  rw [lower,pderiv_mul,ip_add,raise]
  by_cases h : j = i
  · subst j; rw [pderiv_X_self,one_mul,ite_eq_left rfl]; rfl
  · rw [pderiv_X_of_ne h,zero_mul,ip_zero,ite_eq_right h]; rfl

theorem coordinate_energy (hf : f.IsHomogeneous n) :
    ∑ i, sq (X i*f) = ((Fintype.card D : ℝ) + n) * sq f := by
  have he (i : D) : sq (X i*f) = sq f + sq (pderiv i f) := by
    rw [sq,coordinate_ip,ite_eq_left rfl,Complex.add_re]; rfl
  simp_rw [he,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,energy_eq hf,add_mul]

theorem diff_hom (hf : f.IsHomogeneous n) (v : D → ℂ) :
    (diff v f).IsHomogeneous (n-1) :=
  IsHomogeneous.sum _ _ _ fun _ _ => hf.pderiv.C_mul _

theorem diff_const (v : D → ℂ) (c : ℂ) : diff v (C c) = 0 := by
  simp [diff]

theorem diff_scale (v : D → ℂ) (c : ℂ) (p : Form D) :
    diff v (C c * p) = C c * diff v p := by rw [diff_mul,diff_const,zero_mul,zero_add]

theorem diff_add (v : D → ℂ) (p q : Form D) :
    diff v (p+q) = diff v p + diff v q := by simp [diff,mul_add,sum_add_distrib]

/-- A nonzero homogeneous polynomial cannot have a factor with nonzero
directional derivative if the product is constant in that direction. -/
theorem factor_rigidity (hf : f.IsHomogeneous n) (hn : f ≠ 0) (v w : D → ℂ)
    {a : ℂ} (ha : a ≠ 0)
    (h : C a * f + line w * diff v f = 0) (hc : ∀ j : ℕ, a + j * entry w v ≠ 0) :
    False := by
  induction n generalizing f a with
  | zero =>
    obtain ⟨b,rfl⟩ := constant_of hf
    rw [diff_const,mul_zero,add_zero] at h
    exact hn ((mul_eq_zero.mp h).resolve_left (C_ne_zero.mpr ha))
  | succ n ih =>
    have hd : diff v f ≠ 0 := by
      intro hz
      rw [hz,mul_zero,add_zero] at h
      exact hn ((mul_eq_zero.mp h).resolve_left (C_ne_zero.mpr ha))
    have he := congrArg (diff v) h
    rw [diff_add,diff_scale,diff_mul,diff_line,← add_assoc,← add_mul,← map_add,
      show diff v 0 = 0 by simp [diff]] at he
    refine ih (f := diff v f) (a := a + entry w v) ?_ hd ?_ he ?_
    · simpa only [Nat.add_sub_cancel] using diff_hom hf v
    · simpa only [Nat.cast_one,one_mul] using hc 1
    · intro j
      convert hc (j+1) using 1
      push_cast
      ring

end PateAllOrders.Bargmann

end
