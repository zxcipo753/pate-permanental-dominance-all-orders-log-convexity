module

public import PateAllOrders.IsolatedFactor
public import PateAllOrders.Curvature
public import PateAllOrders.Consequences

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open Finset MeasureTheory Filter
open scoped Classical ComplexOrder Kronecker Topology Real

open Real

theorem affine_positive {f : ℝ → ℝ} {c : ℝ} (he : ∀ x, 0 ≤ x → f x = x*c) :
    ConvexOn ℝ (Set.Ici 0) f ∧ ∀ x : ℝ, 0 < x →
      deriv f x = c ∧ iteratedDeriv 2 f x = 0 := by
  have h (x : ℝ) (hx : 0 < x) : deriv f x = c := by
    have hg : f =ᶠ[𝓝 x] (fun y => y*c) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      exact he y (le_of_lt hy)
    rw [hg.deriv_eq]
    simpa only [one_mul] using! ((hasDerivAt_id' x).mul_const c).deriv
  refine ⟨⟨convex_Ici _,?_⟩,fun x hx => ⟨h x hx,?_⟩⟩
  · intro x hx y hy a b ha hb _
    simp only [smul_eq_mul]
    rw [he x hx,he y hy,he _ (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))]
    exact le_of_eq (by ring)
  · have hg : deriv f =ᶠ[𝓝 x] (fun _ => c) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      exact h y hy
    rw [iteratedDeriv_eq_iterate,Function.iterate_succ_apply,Function.iterate_one,hg.deriv_eq]
    exact deriv_const _ _

variable {I E : Type} [Fintype I] [Fintype E] [Nonempty I] [DecidableEq I]
    {M : Matrix I I ℂ} (v : I → E → ℂ) (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x)
    (hp : PositiveDiag M) (he : Diag M)

include hv hp he

theorem diagonal_resolvent {s : ℝ} (hs : 0 < s) (b : ℝ) :
    Fintype.card I * ((∫ t in Set.Ioi (0:ℝ), t^s * exp (-t) / (t+b)^2)/Gamma (1+s)) -
      ∑ i, (∫ z, gauss z * ‖value v z‖^(2*s) / (‖herm (v i) z‖^2/(M i i).re+b)^2) /
        (∫ z, gauss z * ‖value v z‖^(2*s)) = 0 := by
  have h (i : I) := isolated_resolvent v hv hp (fun _ => s) (he i) (fun _ => hs) b
  simp only [mixedMass,mixed_const] at h
  simp_rw [h,sum_const,card_univ,nsmul_eq_mul,sub_self]

theorem diagonal_slope [Nonempty E] :
    ConvexOn ℝ (Set.Ici 0) (logMoment v) ∧
    (∀ s : ℝ, 0 < s → deriv (logMoment v) s = log (R v) ∧
      iteratedDeriv 2 (logMoment v) s = 0) ∧
    (∀ x y : ℝ, 0 ≤ x → x ≤ y → normalized v y = R v^(y-x)*normalized v x) := by
  have hh : R v = P M := sphere_of_eq_powers v hv
    (fun k _ => diagonal_copies (of_gram v hv) he k)
  have ha := affine_positive (fun _ hx => log_affine v hv hp he hx)
  rw [hh]
  refine ⟨ha.1,ha.2,fun x y hx hy => ?_⟩
  rw [orthogonal_moment v hv he (hx.trans hy),orthogonal_moment v hv he hx,
    ← rpow_add (P_pos (of_gram v hv) hp),sub_add_cancel]

omit [Nonempty I] in
theorem diagonal_ray (α : I → ℝ) (hα : ∀ i, 0 < α i) :
    ConvexOn ℝ (Set.Ici 0) (rayLog v α) ∧
    ∀ t : ℝ, 0 < t → iteratedDeriv 2 (rayLog v α) t = 0 := by
  have h := affine_positive (fun _ ht => ray_diagonal v hv hp α he hα ht)
  exact ⟨h.1,fun t ht => (h.2 t ht).2⟩

end PateAllOrders.Fock

end
