module

public import PateAllOrders.MultiplierPrice

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Radial
open scoped ComplexConjugate

def rdot (x y : ℂ) := (conj x*y).re

theorem rdot_self (x : ℂ) : rdot x x = ‖x‖^2 := by
  rw [rdot,← RCLike.inner_apply']
  exact inner_self_eq_norm_sq (𝕜 := ℂ) x

theorem rdot_abs (x y : ℂ) : |rdot x y| ≤ ‖x‖*‖y‖ := by
  simpa only [rdot,norm_mul,Complex.norm_conj] using Complex.abs_re_le_norm (conj x*y)

theorem rdot_scale (t : ℝ) (x y : ℂ) : rdot (t*x) y = t * rdot x y := by
  rw [rdot,map_mul,Complex.conj_ofReal,mul_assoc,Complex.re_ofReal_mul,rdot]

theorem rdot_add (x y z : ℂ) : rdot (x+y) z = rdot x z + rdot y z := by
  simp only [rdot,map_add,add_mul,Complex.add_re]

variable {s u d : ℝ} {E : Type} [Fintype E]

def energy (x : ℂ) (v : E → ℂ) := ‖x‖^2 + ∑ k, ‖v k‖^2
def pairing (x : ℂ) (v : E → ℂ) (y : ℂ) (w : E → ℂ) :=
  rdot x y + ∑ k, rdot (v k) (w k)

theorem energy_coord (hs : 0 < s) (hu : 0 < u) (hd : 0 < d)
    {a : ℝ} {g : ℂ} (hg : ‖g‖ = Real.sqrt u*|multD d s u| * a) (x v : ℂ) :
    let q := mult d s u
    (s+q)*(1-zeta s u)*(a*‖x‖)^2 ≤
      (s+q)*(a*‖x‖)^2 + s*‖v‖^2 + rdot (q*v+g*x) v := by
  intro q
  have ht := add_pos_of_pos_of_nonneg hs (mult_bounds hs hd hu).1
  have hl := square_energy (w := a*‖x‖) (d := ‖v‖) (p := multD d s u) ht hu.le
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mult_loss hs hd hu) 1) ht.le) (sq_nonneg (a*‖x‖))
  have hc := (abs_le.mp (rdot_abs (g*x) v)).1
  rw [norm_mul,hg] at hc
  rw [rdot_add,rdot_scale,rdot_self]
  exact hb.trans (hl.trans (by unfold q; linarith))

theorem weighted_energy (hs : 0 < s) (hu : 0 < u) (hd : 0 < d)
    (x : ℂ) (v g : E → ℂ) (a : E → ℝ) (ha : ∑ k, a k ^ 2 = 1)
    (hg : ∀ k, ‖g k‖ = Real.sqrt u*|multD d s u| * a k) :
    let q := mult d s u
    (s+q)*(1-zeta s u)*‖x‖^2 ≤
      s * energy x v + pairing (q*x) (fun k => q*v k+g k*x) x v := by
  intro q
  have he := sum_le_sum (s := univ) fun k _ => energy_coord hs hu hd (hg k) x (v k)
  simp only [mul_pow,sum_add_distrib,← mul_sum,← sum_mul,ha,one_mul] at he
  unfold pairing energy q
  rw [rdot_scale,rdot_self]
  linarith

end PateAllOrders.Tilt

end
