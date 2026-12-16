module

public import PateAllOrders.Polar
public import PateAllOrders.FirstCenter

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open Bargmann MvPolynomial

variable {I E : Type} [Fintype I] [Fintype E]

theorem sphere_max [Nonempty E] (v : I → E → ℂ) :
    ∃ z, radiusSq z = 1 ∧ ‖value v z‖^2 = U v := by
  let f (x : BallSpace E) := ‖value v x.ofLp‖^2
  have h (z : E → ℂ) (hz : radiusSq z = 1) :
      eucl E z ∈ Metric.sphere (0 : BallSpace E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have he : ‖eucl E z‖^2 = 1 := (EuclideanSpace.norm_sq_eq _).trans hz
    nlinarith [norm_nonneg (eucl E z)]
  obtain ⟨_,w,hw,_⟩ := exists_unit v
  have hc : Continuous f := by unfold f value; fun_prop
  obtain ⟨x,hx,hmax⟩ := (isCompact_sphere (0 : BallSpace E) 1).exists_isMaxOn
    ⟨_,h w hw⟩ hc.continuousOn
  refine ⟨x.ofLp,unit_radius ⟨x,hx⟩,?_⟩
  have hm : IsGreatest (values v) (f x) := by
    refine ⟨⟨x.ofLp,unit_radius ⟨x,hx⟩,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hmax (h z hz)
  exact hm.csSup_eq.symm

variable [DecidableEq I] {A : Matrix I I ℂ}

theorem sphere_radius [Nonempty I] [Nonempty E] (v : I → E → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) :
    IsGreatest {r : ℝ | ∃ z, radiusSq z = Fintype.card I ∧ ‖value v z‖^2 = r} (R v) := by
  constructor
  · obtain ⟨z,hz,he⟩ := sphere_max v
    let c := Real.sqrt (Fintype.card I)
    have hc : c^2 = Fintype.card I := Real.sq_sqrt (Nat.cast_nonneg _)
    refine ⟨fun j => (c:ℂ)*z j,?_,?_⟩
    · simp only [radiusSq,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
        sq_abs,← mul_sum,hc]
      exact (congrArg ((Fintype.card I : ℝ) * ·) hz).trans (mul_one _)
    · rw [homogeneous,hc,he,R]
  · rintro _ ⟨z,hz,rfl⟩
    simpa only [hz,R] using homogeneous_bound v hv z

theorem coherent_pair (v : I → E → ℂ) (z : E → ℂ) :
    ip (linProd (fun _ : I => z)) (linProd v) =
      ((Fintype.card I).factorial : ℂ) * value v z := by
  rw [ip_prod_aux _ _ _ rfl rfl]
  change (∑ _ : Equiv.Perm I, value v z) = _
  rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]

theorem equality_polynomial (v : I → E → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) {z : E → ℂ}
    (hz : radiusSq z = 1)
    (he : ((Fintype.card I).factorial : ℝ) * ‖value v z‖^2 = P A) :
    linProd v = C (value v z) * linProd (fun _ : I => z) := by
  let p := linProd v
  let q := linProd (fun _ : I => z)
  let c := value v z
  let n := (Fintype.card I).factorial
  have hq : ip q q = (n:ℂ) := by
    have h : (∑ j, star (z j)*z j) = 1 := by
      change herm z z = 1
      rw [herm_self,hz,Complex.ofReal_one]
    unfold q
    rw [coherent_pair]
    simp only [value,h,prod_const_one,mul_one,n]
  have hp : Bargmann.sq p = P A := by
    unfold p Bargmann.sq
    rw [ip_gram v hv]
    rfl
  have hqp : ip (C c*q) p = (P A : ℂ) := by
    rw [ip_scale',show ip q p = (n:ℂ)*c from coherent_pair v z, mul_left_comm, norm_square,
      ← Complex.ofReal_natCast,← Complex.ofReal_mul,he]
  have hqq : ip (C c*q) (C c*q) = (P A : ℂ) := by
    rw [ip_scale',ip_scale,hq,← mul_assoc,norm_square,mul_comm,← Complex.ofReal_natCast,
      ← Complex.ofReal_mul,he]
  symm
  apply sub_eq_zero.mp
  apply sq_faithful (((lin_hom (fun _ : I => z)).C_mul c).sub (lin_hom v))
  change Bargmann.sq (C c*q-p) = 0
  rw [sq_sub,hqp,hp,show Bargmann.sq (C c*q) = P A from
    (congrArg Complex.re hqq).trans (Complex.ofReal_re _),Complex.ofReal_re]
  ring

theorem lower_forces_rank [Nonempty E] [Nonempty I] (v : I → E → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag A)
    (he : ((Fintype.card I).factorial : ℝ) * U v = P A) : A.rank = 1 := by
  obtain ⟨z,hz,hm⟩ := sphere_max v
  rw [← hm] at he
  have hp := P_pos (of_gram v hv) hd
  have hn : value v z ≠ 0 := by
    intro h
    rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at he
    exact hp.ne he
  have hk (i : I) (w : E → ℂ) (hw : herm (v i) w = 0) : herm z w = 0 := by
    have hvw : value v w = 0 := prod_eq_zero (mem_univ i) hw
    have ht := congrArg (eval w) (equality_polynomial v hv hz he)
    simp only [linProd,line,map_prod,map_sum,map_mul,map_pow,eval_C,eval_X,prod_const,card_univ] at ht
    change value v w = value v z * herm z w ^ Fintype.card I at ht
    rw [hvw] at ht
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ht.symm).resolve_left hn)
  let u (i : I) := herm (v i) z
  let w (j : I) := herm z (v j)
  have h (i : I) (y : E → ℂ) : herm (v i) y = u i * herm z y := by
    have hi : u i ≠ 0 := fun h => hn (prod_eq_zero (mem_univ i) h)
    let c := herm (v i) y / u i
    have hh : herm (v i) (y - c • z) = 0 := by
      rw [herm_sub_right,herm_smul_right]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hi).symm
    have hs := hk i _ hh
    rw [herm_sub_right,herm_smul_right,herm_self,hz,Complex.ofReal_one,mul_one] at hs
    rw [sub_eq_zero.mp hs,mul_div_cancel₀ _ hi]
  have hr : A = Matrix.vecMulVec u w := Matrix.ext fun i j => (hv i j).trans (h i (v j))
  exact Nat.le_antisymm (hr.symm ▸ Matrix.rank_vecMulVec_le u w)
    (rank_positive (of_gram v hv) hd)

theorem lower_equality [Nonempty E] [Nonempty I] (v : I → E → ℂ)
    (hv : ∀ i j, A i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag A) :
    ((Fintype.card I).factorial : ℝ) / (Fintype.card I : ℝ)^Fintype.card I * R v = P A ↔
      A.rank = 1 := by
  have hm : 0 < Fintype.card I := Fintype.card_pos
  have ha := of_gram v hv
  rw [R,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  refine ⟨lower_forces_rank v hv hd,fun hr => ?_⟩
  have h0 : 0 ≤ D A := prod_nonneg fun i _ => (hd i).le
  have hi := (radialFactor_root hm Nat.one_pos).mul_const (D A)
  have he : R v = (Fintype.card I : ℝ)^Fintype.card I * D A := by
    refine tendsto_nhds_unique (moment_limit v hv) (hi.congr' ?_)
    filter_upwards [eventually_ne_atTop (0:ℕ)] with k hk
    have h : Q A k = radialFactor (Fintype.card I) 1 k * D A ^ k := by
      rw [Q,rank_one_F ha hr.le,radialFactor,Nat.one_ascFactorial,div_mul_eq_mul_div]
    rw [h,Real.mul_rpow (radialFactor_pos _ Nat.one_pos _).le (pow_nonneg h0 k),
      Real.pow_rpow_inv_natCast h0 hk]
  rw [mul_left_cancel₀ (by positivity : (Fintype.card I : ℝ)^Fintype.card I ≠ 0) he,
    rank_one_P ha hr.le]

end PateAllOrders.Fock

end
