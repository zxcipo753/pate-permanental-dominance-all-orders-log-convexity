module

public import PateAllOrders.Defect
public import PateAllOrders.LogVariance

@[expose] public section

noncomputable section

namespace PateAllOrders.Bargmann

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open MvPolynomial

variable {E I : Type} [Fintype E] [Fintype I] [DecidableEq I] {M : Matrix I I ℂ}

theorem diff_powers (v : E → ℂ) (g : Form E) (n : ℕ) :
    diff v (g^(n+1)) = (n+1:ℕ) * (g^n * diff v g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1),diff_mul,ih,pow_succ]
    push_cast
    ring

theorem diff_raised (v : E → ℂ) (g : Form E) (n : ℕ) :
    diff v (line v^(n+1)*g) =
      ((n+1 : ℕ) : Form E) * (C ((∑ i, ‖v i‖^2 : ℝ) : ℂ) * (line v^n*g)) +
      line v^(n+1) * diff v g := by
  rw [diff_mul,diff_powers,diff_line,entry_self]
  ring

def remainder (v : E → ℂ) (g : Form E) (n : ℕ) :=
  (ip (line v^(n+1)*diff v g) (line v^n*g)).re

theorem remainder_zero (v : E → ℂ) (g : Form E) : remainder v g 0 = sq (diff v g) := by
  rw [remainder,pow_zero,one_mul,pow_one,line_adj,sq]

theorem remainder_succ (v : E → ℂ) (g : Form E) (n : ℕ) :
    remainder v g (n+1) = ((n+1:ℕ):ℝ) * (∑ i, ‖v i‖^2) * remainder v g n
      + sq (line v^(n+1)*diff v g) := by
  rw [remainder,pow_succ' _ (n+1),mul_assoc,line_adj,diff_raised,ip_add,ip_nat,ip_scale,
    Complex.add_re,← Complex.ofReal_natCast,real_mul_re,real_mul_re,← mul_assoc]
  rfl

theorem multiple_norm (v : E → ℂ) (g : Form E) (n : ℕ) :
    sq (line v^(n+1)*g) = ((n+1:ℕ):ℝ) * (∑ i, ‖v i‖^2) * sq (line v^n*g)
      + remainder v g n := by
  rw [sq]
  conv_lhs => arg 1; arg 1; rw [pow_succ',mul_assoc]
  rw [line_adj,diff_raised,ip_add,ip_nat,ip_scale,Complex.add_re,← Complex.ofReal_natCast,
    real_mul_re,real_mul_re,← mul_assoc,← flip (line v^(n+1)*diff v g) (line v^n*g),
    Complex.star_def,Complex.conj_re]
  rfl

theorem remainder_sign {v : E → ℂ} (hp : 0 < ∑ i, ‖v i‖^2)
    {g : Form E} {d : ℕ} (hg : g.IsHomogeneous d) (n : ℕ) :
    0 ≤ remainder v g n ∧ (remainder v g n = 0 ↔ diff v g = 0) := by
  induction n with
  | zero =>
    rw [remainder_zero]
    exact ⟨sq_nn _,sq_faithful (diff_hom hg v),fun h => by simp [h,sq]⟩
  | succ n ih =>
    rw [remainder_succ]
    have he : 0 < ((n+1 : ℕ) : ℝ) * (∑ i, ‖v i‖^2) := by positivity
    refine ⟨add_nonneg (mul_nonneg he.le ih.1) (sq_nn _),fun h => ih.2.mp ?_,fun h => ?_⟩
    · have h0 := (add_eq_zero_iff_of_nonneg (mul_nonneg he.le ih.1)
        (sq_nn (line v^(n+1)*diff v g))).mp h
      exact (mul_eq_zero.mp h0.1).resolve_left he.ne'
    · simp [ih.2.mpr h,h,sq]

theorem rest_criterion (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (hp : PositiveDiag M) (i : I) :
    diff (v i) (linProd (rest i v)) = 0 ↔ ∀ j, i ≠ j → M i j = 0 := by
  constructor
  · intro h j hij
    let j' : Rest i := ⟨j,hij.symm⟩
    let u := rest j' (rest i v)
    have eg : linProd (rest i v) = line (v j) * linProd u := lin_remove _ j'
    have hu : linProd u ≠ 0 := by
      intro hz
      have he : 0 < sq (linProd v) := by
        rw [sq,ip_gram v hv]
        exact P_pos (of_gram v hv) hp
      rw [lin_remove v i,eg,hz,mul_zero,mul_zero,sq,ip_zero,Complex.zero_re] at he
      exact (lt_irrefl _ he)
    rw [eg,diff_mul,diff_line] at h
    have hn : entry (v j) (v i) = 0 := by
      by_contra hn
      refine factor_rigidity (lin_hom u) hu (v i) (v j) hn h ?_
      intro l
      rw [← one_add_mul]
      exact mul_ne_zero (by rw [add_comm]; exact_mod_cast Nat.succ_ne_zero l) hn
    have hji : M j i = 0 := (hv j i).trans hn
    rw [← (of_gram v hv).isHermitian.apply i j,hji,star_zero]
  · intro h
    rw [diff_prod]
    apply sum_eq_zero
    intro j _
    have hz : (∑ a, star (v i a)*rest i v j a) = 0 :=
      (hv i j.val).symm.trans (h j.val j.property.symm)
    rw [hz,star_zero,map_zero,zero_mul]

theorem polynomial_weight (p : Form E) :
    Integrable (fun z => Fock.gauss z * ‖eval z p‖^2) ∧
    (∫ z, Fock.gauss z * ‖eval z p‖^2) = sq p := by
  have hi := (Wirtinger.integrable (Wirtinger.adj (liftZ p)*liftZ p)).re
  simp only [map_mul,Wirtinger.ev_adj,lift_eval,RCLike.re_eq_complex_re,real_mul_re,norm_square,
    Complex.ofReal_re] at hi
  refine ⟨hi,?_⟩
  change _ = Wirtinger.pair (liftZ p) (liftZ p)
  simp only [Wirtinger.pair_self,lift_eval]

theorem power_criterion (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (hp : PositiveDiag M) (i : I) (n : ℕ) :
    diff (v i) ((linProd (rest i v))^(n+1)) = 0 ↔ ∀ j, i ≠ j → M i j = 0 := by
  have hg : linProd (rest i v) ≠ 0 := by
    intro hz
    have he : 0 < sq (linProd v) := by
      rw [sq,ip_gram v hv]
      exact P_pos (of_gram v hv) hp
    rw [lin_remove v i,hz,mul_zero,sq,ip_zero,Complex.zero_re] at he
    exact (lt_irrefl _ he)
  rw [diff_powers,← rest_criterion v hv hp i,mul_eq_zero,mul_eq_zero]
  have hn : (((n+1 : ℕ) : Form E)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [hn,pow_ne_zero _ hg,false_or]

open Fock

theorem weight_factor (v : I → E → ℂ) (i : I) (n : ℕ) (z : E → ℂ) :
    gauss z * ‖value v z‖^(2*((n+1:ℕ):ℝ)) =
      gauss z * ‖eval z (line (v i)^(n+1) * linProd (rest i v)^(n+1))‖^2 := by
  have he : value v z = eval z (linProd v) := by
    simp only [value,linProd,map_prod,line,map_sum,map_mul,eval_C,eval_X]
  rw [← mul_pow,← lin_remove v i,map_pow,← he,Real.rpow_mul (norm_nonneg _),Real.rpow_two,
    Real.rpow_natCast,norm_pow,← pow_mul,← pow_mul,Nat.mul_comm 2]

theorem inverse_weight (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (hp : PositiveDiag M) (i : I) (n : ℕ) :
    (fun z => gauss z * ‖value v z‖^(2*((n+1:ℕ):ℝ)) / (‖herm (v i) z‖^2 / (M i i).re)) =ᵐ[volume]
    fun z => (M i i).re * (gauss z * ‖eval z (line (v i)^n * linProd (rest i v)^(n+1))‖^2) := by
  have hi := line_ae (v i)
    (show herm (v i) (v i) ≠ 0 from fun h => nonzero_diag hp i ((hv i i).trans h))
  filter_upwards [hi] with z hz
  have he : eval z (line (v i)) = herm (v i) z := by
    simp only [line,map_sum,map_mul,eval_C,eval_X]
    rfl
  rw [weight_factor v i n z,pow_succ' (line _),mul_assoc (line _),map_mul,he,norm_mul,
    mul_pow,div_div_eq_mul_div]
  have hn := norm_ne_zero_iff.mpr hz
  field_simp

theorem deficit_integer [Nonempty E] (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (hp : PositiveDiag M) (i : I) (k : ℕ) (hk : 1 ≤ k) :
    let w (z : E → ℂ) := gauss z * ‖value v z‖^(2*(k:ℝ))
    let f (z : E → ℂ) := w z / (‖herm (v i) z‖^2 / (M i i).re)
    let D := 1-(k:ℝ)*((∫ z, f z)/(∫ z, w z))
    Integrable f ∧ 0 ≤ D ∧ (0 < D ↔ ∃ j, i ≠ j ∧ M i j ≠ 0) := by
  obtain _ | n := k
  · omega
  dsimp only
  let g := linProd (rest i v)^(n+1)
  let p := line (v i)^n*g
  let w (z : E → ℂ) := gauss z * ‖value v z‖^(2*((n+1:ℕ):ℝ))
  let Z := ∫ z, w z
  have hz : 0 < Z := by
    simpa only [mass_zero_weight,Z,w] using mass_pos v hv hp 0
      (show 0 ≤ ((n+1:ℕ):ℝ) by positivity)
  have he : (M i i).re = ∑ j, ‖v i j‖^2 := by
    rw [show M i i = entry (v i) (v i) from hv i i,entry_self,Complex.ofReal_re]
  have h := remainder_sign (he ▸ hp i : 0 < ∑ j, ‖v i j‖^2)
    ((lin_hom (rest i v)).pow (n+1)) n
  have hz' : Z = ((n+1:ℕ):ℝ) * (M i i).re * sq p + remainder (v i) g n := by
    rw [he,← multiple_norm]
    exact (integral_congr_ae (Eventually.of_forall (weight_factor v i n))).trans
      (polynomial_weight _).2
  have he' := inverse_weight v hv hp i n
  refine ⟨((polynomial_weight p).1.const_mul _).congr he'.symm,?_⟩
  rw [integral_congr_ae he',integral_const_mul,(polynomial_weight p).2]
  have hd : 1-((n+1:ℕ):ℝ)*((M i i).re * sq p/Z) = remainder (v i) g n/Z := by
    field_simp
    linarith only [hz']
  rw [hd]
  refine ⟨div_nonneg h.1 hz.le,?_⟩
  rw [lt_div_iff₀ hz,zero_mul,lt_iff_le_and_ne,and_iff_right h.1,ne_comm,ne_eq,h.2,
    power_criterion v hv hp i n]
  push Not
  rfl

end PateAllOrders.Bargmann

end
