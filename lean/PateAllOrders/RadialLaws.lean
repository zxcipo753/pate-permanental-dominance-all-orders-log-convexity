module

public import PateAllOrders.RadialCoefficients
public import PateAllOrders.RadialTransfer

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) (i : I)
variable [Nonempty I] [Nonempty E]
open WeakRadial

theorem radial_law_first :
    Law P.μ (P.u i) (P.coeff₁ i (P.p i)) (fun z => (P.u i z)⁻¹) := by
  intro f d C hf hd hder hb hc
  have hsm := fun x (hx : 0 < x) => Radial.smooth_one hder (fun y hy =>
    hd.continuousAt.div continuousAt_id hy.ne') hx
  have hm := (hf.measurable.comp (P.u_meas i)).aestronglyMeasurable (μ := P.μ)
  have hdm := (hd.measurable.comp (P.u_meas i)).aestronglyMeasurable (μ := P.μ)
  have hF := P.ae.mono fun _ hz => hb _ (P.u_pos hz i)
  have hD := P.ae.mono fun _ hz => hc _ (P.u_pos hz i)
  let g (x : ℝ) := (1 - P.p i / x)*f x - d x / x
  have hg : Integrable (fun z => g (P.u i z)) P.μ := by
    simp only [g,div_eq_mul_inv,mul_comm (d _)]
    exact (((integrable_const _).sub ((P.int_u_inv i).const_mul _)).mul_bdd hm hF).sub
      ((P.int_u_inv i).mul_bdd hdm hD)
  have ht := P.test_L2 i hf.measurable hb
  have he := P.radial_first i hsm ht hg (fun x hx => by
    simpa only [g,sub_sub_cancel] using hder x hx)
  refine (rearrange (P.test_cross_int i ht) hg
    ((P.coeff_first_int i (P.p i)).mul_bdd hm hF) he ?_).2
  filter_upwards with z
  simp only [coeff₁,Function.comp_apply,g,div_eq_mul_inv]
  ring

theorem radial_law_second :
    Law P.μ (P.u i) (P.coeff₂ i (P.p i)) (P.cross i) := by
  intro f d C hf hd hder hb hc
  have hsm := fun x (hx : 0 < x) => Radial.smooth_one hder (fun y hy =>
    hd.continuousAt.div continuousAt_id hy.ne') hx
  have hm := (hf.measurable.comp (P.u_meas i)).aestronglyMeasurable (μ := P.μ)
  have hF := P.ae.mono fun _ hz => hb _ (P.u_pos hz i)
  let g (x : ℝ) := (x - P.p i)*f x - d x
  have hlin (x : ℝ) (hx : 0 < x) : ‖g x‖ ≤ C*x+(P.p i*C+C) := by
    unfold g
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add (mul_le_mul (norm_sub_le x (P.p i)) (hb _ hx)
      (norm_nonneg _) (by positivity)) (hc x hx)).trans_eq ?_
    rw [Real.norm_of_nonneg hx.le,Real.norm_of_nonneg (P.pos i).le]
    ring
  have ht := P.test_linear i (g := g) (by unfold g; fun_prop) hlin
  have he := P.radial_second i hsm hf.measurable hb ht (fun x hx => by
    simpa only [g,sub_sub_cancel] using hder x hx)
  refine (rearrange ((P.energy_int i).mul_bdd hm hF) (P.test_cross_int i ht)
    ((P.coeff_second_int i (P.p i)).mul_bdd hm hF) he ?_).2
  filter_upwards with z
  simp only [coeff₂,Function.comp_apply,g]
  ring

end PateAllOrders.Tilt.Model

end
