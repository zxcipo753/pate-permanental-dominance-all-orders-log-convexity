module

public import PateAllOrders.Directional
public import PateAllOrders.InitialExchange
public import PateAllOrders.RankProjections

@[expose] public section

noncomputable section

namespace PateAllOrders.Bargmann

open Finset MvPolynomial RankCases Contractions
open scoped Classical ComplexOrder

variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

theorem along_factor (v : D → ℂ) (g : Form D) :
    sq (diff v (line v * g)) =
      (∑ i, ‖v i‖^2) * sq (line v*g) +
      ((∑ i, ‖v i‖^2) * sq (diff v g) + sq (line v * diff v g)) := by
  let s := ∑ i, ‖v i‖^2
  let d := diff v (line v*g)
  have hd : d = C (s:ℂ) * g + line v * diff v g := by
    rw [show d = _ from diff_mul v (line v) g,diff_line,entry_self]
  have e : ip d g = ip (line v*g) (line v*g) := by
    rw [← flip g d,show ip g d = _ from (line_adj g (line v*g) v).symm,flip]
  have u : ip d (line v*diff v g) =
      (s:ℂ)*ip (diff v g) (diff v g) + ip (line v*diff v g) (line v*diff v g) := by
    rw [hd,← flip,ip_add,star_add,flip,flip,ip_scale',show star (s:ℂ) = s by simp,
      ← flip (line v*diff v g) g,line_adj,flip]
  change (ip d d).re = _
  conv_lhs => arg 1; arg 2; rw [hd]
  rw [ip_add,ip_scale,e,u,Complex.add_re,real_mul_re,Complex.add_re,real_mul_re]
  rfl

theorem isotropic [DecidableEq D] (f : Form D) (hp : 0 < sq f) (he : gamma f = 1) (v : D → ℂ) :
    sq (diff v f) = (∑ i, ‖v i‖^2) * sq f := by
  have e (i j : D) : ip (pderiv i f) (pderiv j f) =
      (if i = j then (sq f : ℂ) else 0) := by
    have h := congrFun (congrFun he i) j
    rw [gamma,gramD,Matrix.one_apply,div_eq_iff (Complex.ofReal_ne_zero.mpr hp.ne')] at h
    simpa only [ite_mul,one_mul,zero_mul] using h
  rw [sq,diff,ip_sum',Complex.re_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [ip_scale',ip_sum]
  simp only [ip_scale, e, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true,
    ← mul_assoc, norm_square, real_mul_re, Complex.ofReal_re]

theorem gamma_diag [DecidableEq D] (v : I → D → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x)*v j x)
    (hd : PositiveDiag A) (he : gamma (linProd v) = 1) : Diag A := by
  have hp : 0 < sq (linProd v) := by
    rw [sq,ip_gram v hv]
    exact P_pos (of_gram v hv) hd
  intro i j hij
  let g := linProd (rest i v)
  let w := v i
  have hs : 0 < ∑ a, ‖w a‖^2 := by
    have hc : A i i = entry w w := hv i i
    rw [entry_self] at hc
    simpa only [hc,Complex.ofReal_re] using hd i
  have h0 := isotropic _ hp he w
  rw [lin_remove v i,along_factor] at h0
  have hz : sq (diff w g) = 0 := by
    apply le_antisymm _ (sq_nn _)
    apply le_of_mul_le_mul_left _ hs
    unfold w at h0
    unfold w g
    linarith [sq_nn (line (v i)*diff (v i) (linProd (rest i v)))]
  have hzero := sq_faithful (diff_hom (lin_hom (rest i v)) w) hz
  let j' : Rest i := ⟨j,hij.symm⟩
  let u := rest j' (rest i v)
  have eg : g = line (v j) * linProd u := lin_remove _ j'
  have hu : linProd u ≠ 0 := by
    intro h
    have eh : linProd v = line w * g := lin_remove _ i
    rw [eh,eg,h,mul_zero,mul_zero,sq,ip_zero,Complex.zero_re] at hp
    exact (lt_irrefl _ hp)
  have hh : diff w g = 0 := hzero
  rw [eg,diff_mul,diff_line] at hh
  have hn : entry (v j) w = 0 := by
    by_contra hn
    refine factor_rigidity (lin_hom u) hu w (v j) hn hh ?_
    intro l
    rw [← one_add_mul]
    exact mul_ne_zero (by rw [add_comm]; exact_mod_cast Nat.succ_ne_zero l) hn
  have hji : A j i = 0 := (hv j i).trans hn
  rw [← (of_gram v hv).isHermitian.apply i j,hji,star_zero]

theorem grad_eval (v : I → Fin 4 → ℂ) (a : Fin 4) (z : Fin 4 → ℂ) :
    eval z (pderiv a (linProd v)) = grad v a z := by
  rw [linProd, d_line_prod]
  simp_rw [d_line]
  simp only [map_sum, map_mul, map_prod, eval_C, grad, line, eval_X]

theorem gamma_eq (v : I → Fin 4 → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x)*v j x) :
    gamma (linProd v) = gradientGram A v := by
  apply Matrix.ext
  intro a b
  simp only [gamma,gramD,ip_integral _ (pderiv _ _), grad_eval,
    show sq (linProd v) = P A by rw [sq,ip_gram v hv]; rfl, gradientGram]

theorem defect_zero (v : I → Fin 4 → ℂ) (hv : ∀ i j, A i j = ∑ x, star (v i x)*v j x)
    (hd : PositiveDiag A) (he : defect A v = 0) : Diag A := by
  apply gamma_diag v hv hd
  rw [gamma_eq v hv]
  apply sub_eq_zero.mp
  apply Matrix.ext
  intro i j
  have h := (sum_eq_zero_iff_of_nonneg
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).mp he i (mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp h j (mem_univ _)))

end PateAllOrders.Bargmann

end
