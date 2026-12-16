module

public import PateAllOrders.MarkedWick

@[expose] public section

noncomputable section

namespace PateAllOrders.Bargmann

open Finset MvPolynomial Contractions
open scoped Classical ComplexOrder

variable {D : Type} [Fintype D] {f p : Form D} {n : ℕ}

theorem euler_eq (hf : f.IsHomogeneous n) : ∑ i, X i * pderiv i f = (n : Form D)*f := by
  rw [hf.sum_X_mul_pderiv, nsmul_eq_mul]

theorem degree_ip (hf : f.IsHomogeneous n) (g : Form D) :
    ∑ i, ip (pderiv i g) (pderiv i f) = n * ip g f := by
  simp_rw [← raise, ← ip_sum,euler_eq hf,ip_nat]

theorem energy_eq (hf : f.IsHomogeneous n) :
    ∑ i, sq (pderiv i f) = n * sq f := by
  simpa only [sq,Complex.re_sum,← Complex.ofReal_natCast,real_mul_re] using
    congrArg Complex.re (degree_ip hf f)

omit [Fintype D] in
theorem constant_of (hf : f.IsHomogeneous 0) : ∃ z, f = C z := by
  by_cases h0 : f = 0
  · exact ⟨0, by simp [h0]⟩
  · exact ⟨_, totalDegree_eq_zero_iff_eq_C.mp (hf.totalDegree h0)⟩

omit [Fintype D] in
theorem d_hom (hf : f.IsHomogeneous (n+1)) (i : D) :
    (pderiv i f).IsHomogeneous n := by
  simpa only [Nat.add_sub_cancel] using hf.pderiv (i := i)

theorem sq_faithful (hf : f.IsHomogeneous n) (h : sq f = 0) : f = 0 := by
  induction n generalizing f with
  | zero =>
    obtain ⟨a,rfl⟩ := constant_of hf
    have he : ip (C a : Form D) (C a) = ((‖a‖^2 : ℝ) : ℂ) := by
      simpa only [mul_one] using (show ip (C a * (1 : Form D)) (C a * 1) =
        ((‖a‖^2 : ℝ) : ℂ) by rw [ip_scale',ip_scale,ip_one,mul_one,norm_square])
    rw [sq,he,Complex.ofReal_re] at h
    rw [norm_eq_zero.mp (sq_eq_zero_iff.mp h),map_zero]
  | succ n ih =>
    have he := energy_eq hf
    rw [h,mul_zero] at he
    have hz (i : D) : pderiv i f = 0 := ih (d_hom hf i)
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nn _)).mp he i (mem_univ _))
    have hu := euler_eq hf
    simp only [hz,mul_zero,sum_const_zero] at hu
    exact (mul_eq_zero.mp hu.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

theorem K_top (hf : f.IsHomogeneous n) (g : Form D) :
    K n f g f g = ip f f * ip g g := by
  induction n generalizing f with
  | zero =>
    obtain ⟨a,rfl⟩ := constant_of hf
    have he : ip (C a : Form D) (C a) = star a * a := by
      simpa only [mul_one] using (show ip (C a * (1 : Form D)) (C a * 1) =
        star a * a by rw [ip_scale',ip_scale,ip_one,mul_one])
    rw [K_zero,ip_scale,apply_ann,ip_scale',he]
    ring
  | succ n ih =>
    rw [K_succ]
    simp_rw [fun i => ih (d_hom hf i), ← sum_mul, degree_ip hf, Nat.cast_succ]
    rw [div_eq_iff (by exact_mod_cast Nat.succ_ne_zero n)]
    ring

def gramD (f : Form D) : Matrix D D ℂ := fun i j => ip (pderiv i f) (pderiv j f)

theorem K_linear (hf : f.IsHomogeneous 1) (g : Form D) :
    K 0 f g f g = ∑ a, ∑ b, gramD f b a * gramD g a b := by
  choose z hz using fun i => constant_of (d_hom (n := 0) hf i)
  have he : f = ∑ i, C (z i) * X i := by
    simpa only [hz, Nat.cast_one, one_mul, mul_comm (X _)] using (euler_eq hf).symm
  have ha (a : D) : ip (pderiv a g) (ann f g) =
      ∑ b, star (z b) * gramD g a b := by
    rw [apply_ann,he,sum_mul,ip_sum']
    exact sum_congr rfl fun _ _ => by rw [mul_assoc,ip_scale',lower]; rfl
  rw [K_zero]
  conv_lhs => arg 2; lhs; rw [he]
  rw [sum_mul,ip_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_assoc,ip_scale,raise,ha,mul_sum]
  apply sum_congr rfl
  intro b _
  have ht : gramD f b a = star (z b) * z a := by
    rw [gramD,hz,hz]
    simpa only [mul_one] using (show ip (C (z b) * (1 : Form D)) (C (z a) * 1) =
      star (z b)*z a by rw [ip_scale',ip_scale,ip_one,mul_one])
  rw [ht]
  ring

theorem K_next (hf : f.IsHomogeneous (n+1)) (g : Form D) :
    K n f g f g = ∑ a, ∑ b, gramD f b a * gramD g a b := by
  induction n generalizing f with
  | zero => exact K_linear hf g
  | succ n ih =>
    rw [K_succ]
    simp_rw [fun i => ih (d_hom hf i)]
    rw [sum_comm, sum_div]
    apply sum_congr rfl
    intro a _
    rw [sum_comm,sum_div]
    apply sum_congr rfl
    intro b _
    have he : ∑ i, gramD (pderiv i f) b a = ((n:ℂ)+1) * gramD f b a := by
      simp only [gramD,pderiv_comm a _ f,pderiv_comm b _ f]
      rw [degree_ip (d_hom hf a),Nat.cast_succ]
    rw [← sum_mul, he, div_eq_iff (by exact_mod_cast Nat.succ_ne_zero n)]
    ring

def gamma (f : Form D) : Matrix D D ℂ := fun i j => gramD f i j / (sq f : ℂ)

theorem gamma_symm (f : Form D) (a b : D) : star (gamma f a b) = gamma f b a := by
  rw [gamma,gramD,star_div₀,flip,show star (sq f:ℂ) = sq f by simp]
  rfl

theorem gamma_trace (hf : f.IsHomogeneous n) (h : 0 < sq f) :
    ∑ i, (gamma f i i).re = n := by
  unfold gamma gramD
  simp only [Complex.div_ofReal_re, ← sum_div]
  change (∑ i, sq (pderiv i f)) / sq f = ↑n
  rw [energy_eq hf, mul_div_cancel_right₀ _ h.ne']

def cross (U V : Matrix D D ℂ) := ∑ a, ∑ b, (star (U a b) * V a b).re

def sizeSq (U : Matrix D D ℂ) := ∑ a, ∑ b, ‖U a b‖^2

theorem cross_self (U : Matrix D D ℂ) : cross U U = sizeSq U := by
  simp only [cross,sizeSq,norm_square,Complex.ofReal_re]

theorem gamma_bound (hf : f.IsHomogeneous n) (h : 0 < sq f) :
    sizeSq (gamma f) ≤ (n:ℝ)^2 := by
  rw [sizeSq,← gamma_trace hf h,pow_two,sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [gamma,gamma,gamma,gramD,gramD,gramD,norm_div,Complex.norm_real,
    Real.norm_of_nonneg h.le,div_pow,Complex.div_ofReal_re,Complex.div_ofReal_re,
    div_mul_div_comm,← pow_two]
  exact div_le_div_of_nonneg_right (cs _ _) (sq_nonneg _)

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

theorem F_pos (ha : A.PosSemidef) (hd : PositiveDiag A) (k : ℕ) : 0 < F A k :=
  P_pos (copies_psd ha k) (fun x => hd x.2)

theorem W_top (v : I → D → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x)*v j x)
    (hd : PositiveDiag A) (k : ℕ) : W A k (Fintype.card I) = 1 := by
  have ha := of_gram v hv
  have hp : 0 < P A := P_pos ha hd
  have hk := F_pos ha hd k
  rw [W,mass_eq v hv,K_top (lin_hom v),← sq_cast,← sq_cast,norm_powers v hv,
    show sq (linProd v) = P A by rw [sq,ip_gram v hv]; rfl,
    ← Complex.ofReal_mul,Complex.ofReal_re,div_self (by positivity)]

theorem W_next (v : I → D → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x)*v j x)
    (hm : Fintype.card I = n+1) (k : ℕ) :
    W A k n = cross (gamma (linProd v)) (gamma (linProd v^k)) := by
  have hf := lin_hom v
  rw [hm] at hf
  rw [W,mass_eq v hv,K_next hf]
  simp only [cross,gamma_symm]
  simp only [gamma,norm_powers v hv,
    show sq (linProd v) = P A by rw [sq,ip_gram v hv]; rfl,
    div_mul_div_comm,← Complex.ofReal_mul,Complex.div_ofReal_re,Complex.re_sum,sum_div]

end PateAllOrders.Bargmann

end
