module

public import PateAllOrders.BetaFlux
public import PateAllOrders.ShapeDerivative

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set Real
variable {s u v y : ℝ}

theorem beta_deriv (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (beta s) (-ell s u/u) u := (powBound hs).derivK hu

theorem shape_deriv (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (shape s) (-shapeH s u/u) u := (logBound hs).derivK hu

theorem ell_ode (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (ell s) ((1-u*beta s u+(u-s-1)*ell s u)/u) u := by
  convert ell_deriv hs hu using 1
  have h := flux_mass hs hu
  rw [div_mul_eq_div_div,neg_div]
  congr 1
  linarith

theorem ell_smooth (hs : 0 < s) (hu : 0 < u) : ContDiffAt ℝ 1 (ell s) u :=
  smooth_one (g := fun x => (1-x*beta s x+(x-s-1)*ell s x)/x)
    (fun _ hx => ell_ode hs hx) (fun x hx => by
      have hb := (beta_deriv hs hx).continuousAt
      have he := (ell_deriv hs hx).continuousAt
      have hn := hx.ne'
      fun_prop) hu

theorem beta_smooth (hs : 0 < s) (hu : 0 < u) : ContDiffAt ℝ 2 (beta s) u :=
  smooth_of_deriv (k := 1) (g := fun x => -ell s x/x) (fun _ hx => beta_deriv hs hx)
    (fun _ hx => (ell_smooth hs hx).neg.div contDiffAt_id hx.ne') hu

theorem ell_smooth_two (hs : 0 < s) (hu : 0 < u) : ContDiffAt ℝ 2 (ell s) u :=
  smooth_of_deriv (k := 1) (g := fun x => (1-x*beta s x+(x-s-1)*ell s x)/x)
    (fun _ hx => ell_ode hs hx) (fun x hx => by
      have hb : ContDiffAt ℝ 1 (beta s) x := (powBound hs).smoothK hx
      have he := ell_smooth hs hx
      have hn := hx.ne'
      fun_prop) hu

theorem beta_const (hs : 0 < s) :
    ∃ c, ∀ x, 0 < x → (x-s-1)*beta s x + ell s x = log x - c := by
  let f (x : ℝ) := log x - ((x-s-1)*beta s x + ell s x)
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f 0 x := by
    convert (hasDerivAt_log hx.ne').sub (((((hasDerivAt_id' x).sub_const s).sub_const 1).mul
      (beta_deriv hs hx)).add (ell_ode hs hx)) using 1
    field_simp
    ring
  obtain ⟨c,hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (f := f) isPreconnected_Ioi (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv)
  exact ⟨c,fun x hx => by have := hc x hx; unfold f at this; linarith⟩

end PateAllOrders.Radial

end
