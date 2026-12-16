module

public import PateAllOrders.Directional

@[expose] public section

noncomputable section

namespace PateAllOrders.Bargmann

open Finset MvPolynomial
open scoped Classical

variable {D : Type} [Fintype D] {m n : ℕ} {f g : Form D}

theorem re_cs (p q : Form D) : (ip p q).re ^ 2 ≤ sq p * sq q := by
  have h := cs p q
  rw [Complex.sq_norm] at h
  rw [pow_two]
  exact (Complex.re_sq_le_normSq _).trans h

theorem many_cs {I : Type} [Fintype I] (p q : I → Form D) :
    (∑ i, (ip (p i) (q i)).re)^2 ≤ (∑ i, sq (p i)) * ∑ i, sq (q i) :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => sq_nn _) (fun _ _ => sq_nn _)
    (fun _ _ => re_cs _ _)

theorem projection_zero (f g : Form D) :
    sq (f*g)^2 ≤ sq g * (K 0 f (f*g) f (f*g)).re := by
  have h := re_cs g (ann f (f*g))
  rw [apply_ann] at h
  exact h

def contracted (f g : Form D) (i : D) := ann (pderiv i f) (f*g)

theorem K_one (f p : Form D) :
    (K 1 f p f p).re = ∑ i, sq (ann (pderiv i f) p) := by
  rw [K_succ,Nat.cast_zero,zero_add,div_one,Complex.re_sum]
  rfl

theorem sum_test (hf : f.IsHomogeneous m) (g q : Form D) :
    ∑ i, (ip (X i*g) (ann (pderiv i f) q)).re = m * (ip (f*g) q).re := by
  have he : ∑ i, pderiv i f * (X i*g) = (m:Form D)*(f*g) := by
    rw [← mul_assoc, ← euler_eq hf, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  simp_rw [apply_ann,← Complex.re_sum,← ip_sum',he,ip_nat',← Complex.ofReal_natCast,
    real_mul_re]

theorem projection_one (hf : f.IsHomogeneous m) (hg : g.IsHomogeneous n) :
    ((m:ℝ)*sq (f*g))^2 ≤
      (((Fintype.card D:ℝ)+n)*sq g) * (K 1 f (f*g) f (f*g)).re := by
  have h := many_cs (fun i => X i*g) (fun i => ann (pderiv i f) (f*g))
  rw [sum_test hf, coordinate_energy hg,← K_one] at h
  exact h

theorem K_two (f p : Form D) :
    2*(K 2 f p f p).re = ∑ i, ∑ j, sq (ann (pderiv j (pderiv i f)) p) := by
  rw [K_succ,Nat.cast_one,← Complex.ofReal_one,← Complex.ofReal_add,
    Complex.div_ofReal_re,Complex.re_sum,one_add_one_eq_two,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact sum_congr rfl fun _ _ => K_one _ _

theorem projection_two (hf : f.IsHomogeneous (m+1)) (hg : g.IsHomogeneous n) :
    ((m:ℝ)*((m:ℝ)+1)*sq (f*g))^2 ≤
      (((Fintype.card D:ℝ)+n+1)*((Fintype.card D:ℝ)+n)*sq g) *
        (2*(K 2 f (f*g) f (f*g)).re) := by
  let p (x : D × D) := X x.2 * (X x.1*g)
  let q (x : D × D) := ann (pderiv x.2 (pderiv x.1 f)) (f*g)
  have hw : ∑ x, (ip (p x) (q x)).re = (m:ℝ)*((m:ℝ)+1)*sq (f*g) := by
    rw [Fintype.sum_prod_type]
    simp only [p,q,fun i => sum_test (d_hom hf i) (X i*g) (f*g),
      ← mul_sum]
    have e (i : D) : ip (pderiv i f * (X i*g)) (f*g) = ip (X i*g) (ann (pderiv i f) (f*g)) :=
      (apply_ann _ _ _).symm
    simp_rw [e,sum_test hf,Nat.cast_succ,← mul_assoc]
    rfl
  have hp : ∑ x, sq (p x) = ((Fintype.card D:ℝ)+n+1)*((Fintype.card D:ℝ)+n)*sq g := by
    rw [Fintype.sum_prod_type]
    have hu (i : D) := coordinate_energy ((isHomogeneous_X ℂ i).mul hg)
    simp only [p,hu,← mul_sum,coordinate_energy hg,Nat.cast_add,Nat.cast_one]
    ring
  rw [← hw, ← hp, K_two]
  apply (many_cs p q).trans
  rw [Fintype.sum_prod_type (fun x => sq (q x))]

def residual (f g : Form D) (r : ℝ) (j : D) :=
  contracted f g j - C (r:ℂ) * (X j*g)

theorem residual_norm (hf : f.IsHomogeneous m) (hg : g.IsHomogeneous n) (r : ℝ) :
    ∑ j, sq (residual f g r j) =
      (K 1 f (f*g) f (f*g)).re - 2*r*(m*sq (f*g)) + r^2*(((Fintype.card D:ℝ)+n)*sq g) := by
  have h (p q : Form D) : sq (p - C (r:ℂ)*q) =
      sq p - 2*r*(ip q p).re + r^2*sq q := by
    have h1 : sq (C (r : ℂ) * q) = r ^ 2 * sq q := by
      rw [sq, ip_scale', ip_scale, show star (r : ℂ) = r by simp, real_mul_re, real_mul_re,
        ← mul_assoc, ← pow_two]
      rfl
    rw [sq_sub, ip_scale, real_mul_re, ← flip q p, Complex.star_def, Complex.conj_re, h1]
    ring
  simp only [residual,contracted,h,sum_add_distrib,sum_sub_distrib,← mul_sum,coordinate_energy hg,
    sum_test hf,K_one]
  rfl

theorem power_ip (p : Form D) (t : ℕ) (i j : D) :
    (((t:ℂ)+1) * ip (X i*p^t) (contracted p (p^t) j)) =
      gramD (p*p^t) j i := by
  have h (a : D) : pderiv a (p*p^t) =
      ((t+1:ℕ) : Form D)*(pderiv a p*p^t) := by
    rw [← pow_succ',pderiv_pow,Nat.add_sub_cancel]
    ring
  rw [contracted,apply_ann,mul_left_comm,lower,gramD,h j,ip_nat',Nat.cast_succ]

variable [DecidableEq D]

theorem residual_ip (p : Form D) (t : ℕ)
    (hp : 0 < sq (p*p^t)) (hg : 0 < sq (p^t))
    {r : ℝ} (hr : ((t:ℝ)+1)*r*sq (p^t) = sq (p*p^t)) (i j : D) :
    ip (X i*p^t) (residual p (p^t) r j) =
      ((r*sq (p^t) : ℝ) : ℂ) * (gamma (p*p^t) - gamma (p^t) - 1) j i := by
  have hm : (sq (p*p^t):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hn : (sq (p^t):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  have hc : ((t:ℂ)+1) * ((r*sq (p^t):ℝ):ℂ) = sq (p*p^t) := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
      ← Complex.ofReal_mul,← mul_assoc,hr]
  have he : ((r*sq (p^t):ℝ):ℂ)*gamma (p*p^t) j i =
      ip (X i*p^t) (contracted p (p^t) j) := by
    apply mul_left_cancel₀ (show (t:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero t)
    rw [← mul_assoc,hc,power_ip,gamma,mul_div_cancel₀ _ hm]
  rw [residual,ip_sub,ip_scale,coordinate_ip,Matrix.sub_apply,Matrix.sub_apply,
    Matrix.one_apply,mul_sub,mul_sub,he,← sq_cast,Complex.ofReal_mul,gamma,
    mul_assoc (r:ℂ) (sq (p^t):ℂ),mul_div_cancel₀ _ hn]
  split <;> ring

theorem projection_error (hf : f.IsHomogeneous m) (t : ℕ)
    (hp : 0 < sq (f*f^t)) (hg : 0 < sq (f^t))
    {r : ℝ} (hr : ((t:ℝ)+1)*r*sq (f^t) = sq (f*f^t)) :
    (r * sq (f^t))^2 * sizeSq (gamma (f*f^t) - gamma (f^t) - 1) ≤
      (((m*t:ℕ):ℝ)+1)*sq (f^t)*((K 1 f (f*f^t) f (f*f^t)).re -
        2*r*(m*sq (f*f^t)) + r^2*(((Fintype.card D:ℝ)+(m*t:ℕ))*sq (f^t))) := by
  rw [← residual_norm hf (hf.pow t),sizeSq,mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  have h := coordinate_bound (hf.pow t) (residual f (f^t) r j)
  simp only [fun i => residual_ip f t hp hg hr i j, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, ← mul_sum] at h
  rw [mul_pow]
  exact h

end PateAllOrders.Bargmann

end
