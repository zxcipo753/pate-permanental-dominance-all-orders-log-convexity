module

public import PateAllOrders.NumberOperator

@[expose] public section

noncomputable section

namespace PateAllOrders.Wirtinger

open Finset MvPolynomial Fock
open scoped Classical

variable {D : Type} [Fintype D]

def tracePair (m : ℕ) (p q : Poly D) := m * pair p q - pair p (number q)

theorem trace_symm (m : ℕ) (p q : Poly D) : tracePair m p q = tracePair m q p := by
  rw [tracePair, tracePair, pair_symm p q, number_symm]

theorem trace_sub (m : ℕ) (p q r : Poly D) (x : ℝ) :
    tracePair m p (q-C (x:ℂ)*r) = tracePair m p q - x * tracePair m p r := by
  simp only [tracePair, energy, db, map_sub, pderiv_C_mul, pair_sub, pair_const,
    sum_sub_distrib, ← mul_sum]
  ring

theorem trace_cs {m : ℕ} {p q : Poly D} (hp : anti m p) (hq : anti m q)
    (h : 0 < tracePair m q q) :
    tracePair m p q ^ 2 ≤ tracePair m p p * tracePair m q q := by
  let x := tracePair m p q / tracePair m q q
  have he : anti m (p - C (x:ℂ)*q) := by
    have e : euler Sum.inr (p-C (x:ℂ)*q) =
        euler Sum.inr p - C (x:ℂ)*euler Sum.inr q := by
      simp only [euler, map_sub, pderiv_C_mul, mul_sub, sum_sub_distrib, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [anti, Grade, e, hp, hq]
    ring
  have ht : 0 ≤ tracePair m (p-C (x:ℂ)*q) (p-C (x:ℂ)*q) :=
    sub_nonneg.mpr (energy_bound he)
  rw [trace_sub, trace_symm _ _ p, trace_symm _ (p-C (x:ℂ)*q) q, trace_sub, trace_sub,
    trace_symm _ q p, show x * tracePair m q q = tracePair m p q from div_mul_cancel₀ _ h.ne',
    sub_self, mul_zero, sub_zero, sub_nonneg] at ht
  rw [← div_le_iff₀ h, pow_two, mul_div_right_comm]
  exact ht

def radial : Poly D := ∑ i : D, Z i * B i

theorem radial_eval (z : D → ℂ) : ev z radial = (radiusSq z : ℂ) := by
  rw [radial, map_sum, radiusSq, Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul, ← norm_square, mul_comm]
  simp [ev, B, Z]

theorem anti_radial : anti 1 (radial : Poly D) := by
  refine grade_sum univ _ (fun i _ => ?_)
  have e : anti 0 (Z i) := grade_free fun _ => pderiv_X_of_ne (by simp)
  exact grade_mul e (grade_X Sum.inr_injective i)

theorem holo_radial : holo 1 (radial : Poly D) := by
  refine grade_sum univ _ (fun i _ => ?_)
  have e : holo 0 (B i) := grade_free fun _ => pderiv_X_of_ne (by simp)
  rw [mul_comm]
  exact grade_mul e (grade_X Sum.inl_injective i)

theorem radial_db (i : D) : db i radial = Z i := by
  simp [db, radial, Z, B, pderiv_X, Pi.single_apply]

theorem radial_dz (i : D) : dz i radial = B i := by
  simp [dz, radial, Z, B, pderiv_X, Pi.single_apply]

def lap (p : Poly D) := ∑ i, dz i (db i p)

theorem lap_radial (p : Poly D) :
    lap (radial*p) = (Fintype.card D : Poly D)*p + euler Sum.inl p + euler Sum.inr p +
      radial*lap p := by
  have he (i : D) : dz i (db i (radial*p)) =
      p + Z i * dz i p + B i * db i p + radial * dz i (db i p) := by
    rw [show db i (radial*p) = Z i * p + radial * db i p by
      rw [db, pderiv_mul, radial_db]]
    rw [map_add]
    have h1 : dz i (Z i*p) = p + Z i * dz i p := by
      rw [dz, pderiv_mul, Z, pderiv_X_self, one_mul]
    have h2 : dz i (radial * db i p) = B i * db i p + radial * dz i (db i p) := by
      rw [dz, pderiv_mul, radial_dz]
    rw [h1,h2]
    ring
  simp only [lap, he, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_sum]
  rfl

theorem lap_power {p : Poly D} {n : ℕ} (hp : holo n p) (hf : anti 0 p) (s : ℕ) :
    lap (radial^(s+1)*p) =
      (((s+1)*(Fintype.card D+n+s) : ℕ) : Poly D) * (radial^s*p) := by
  have h0 : lap p = 0 := by simp [lap, db, grade_zero hf]
  induction s with
  | zero =>
    rw [pow_one, lap_radial, hp, hf, h0, pow_zero]
    push_cast
    ring
  | succ s ih =>
    have hh := grade_mul (grade_pow (holo_radial (D := D)) (s+1)) hp
    have ha := grade_mul (grade_pow (anti_radial (D := D)) (s+1)) hf
    rw [pow_succ' radial (s+1), mul_assoc, lap_radial, hh, ha, ih, pow_succ' radial s]
    push_cast
    ring

theorem trace_lap {m : ℕ} (p : Poly D) {q : Poly D} (hq : anti m q) :
    tracePair m p q = pair p (lap q) := by
  have hn : number q = (m : Poly D)*q - lap q := by
    rw [number, sum_sub_distrib]
    exact congrArg (· - lap q) hq
  rw [tracePair, hn, pair_sub, pair_nat, sub_sub_cancel]

variable {I : Type} [Fintype I]

def splitForm (v : I → D → ℂ) : Poly D := ∏ i, ∑ j, C (star (v i j)) * Z j

theorem split_eval (v : I → D → ℂ) (z : D → ℂ) : ev z (splitForm v) = value v z := by
  simp only [splitForm, ev, map_prod, map_sum, map_mul, eval_C, Z, eval_X,
    Sum.elim_inl, value]

theorem split_holo (v : I → D → ℂ) : holo (Fintype.card I) (splitForm v) := by
  rw [← show (univ : Finset I).card = Fintype.card I from card_univ]
  apply grade_prod
  intro i _
  apply grade_sum
  intro j _
  have hc : holo 0 (C (star (v i j)) : Poly D) := grade_free (fun _ => pderiv_C)
  exact grade_mul hc (grade_X Sum.inl_injective j)

theorem split_anti (v : I → D → ℂ) : anti 0 (splitForm v) := by
  have h (s : Finset I) : anti 0 (∏ i ∈ s, ∑ j, C (star (v i j)) * Z j) := by
    induction s using Finset.induction_on with
    | empty => rw [prod_empty]; exact grade_one _
    | @insert i s hi ih =>
      rw [prod_insert hi]
      have he : anti 0 (∑ j, C (star (v i j)) * Z j) := by
        apply grade_free
        intro l
        simp [Z, pderiv_X]
      exact grade_mul he ih
  exact h _

end PateAllOrders.Wirtinger

end
