module

public import PateAllOrders.RadialLaws
public import PateAllOrders.CircularSign
public import PateAllOrders.RadialGrowth

@[expose] public section

noncomputable section

namespace PateAllOrders.Tilt.Model

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Fock
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] (P : Model I E) (i : I)
open Asymptotics WeakRadial

def transport (s : ℝ) (φ : ℝ → ℝ) (x : ℝ) :=
  (x-s-1)*φ x - x * deriv φ x

variable [Nonempty I] [Nonempty E] {φ : ℝ → ℝ} {C : ℝ} {k : ℕ}

theorem radial_ibp_first (ht : Profile (scaled φ) (slope φ) C k) :
    (∫ z, (P.r i z).re * φ (P.u i z) ∂P.ν) =
      ∫ z, transport (P.p i) φ (P.u i z) ∂P.ν := by
  have hp := P.ae.mono fun _ hz => P.u_pos hz i
  have hj := P.cross_int i
  have hj' := (P.bump i k).cross_int i
  rw [P.bump_cross] at hj'
  have hi := profile_int (P.u_meas i) hp hj (P.poly_majorant i k C hj hj') ht.nonneg
    (ht.cont.measurable_piecewise continuousOn_const measurableSet_Ioi) ht.value
  have hu : Integrable (fun z => (P.r i z).re * φ (P.u i z)) P.μ := by
    refine hi.congr ?_
    filter_upwards [P.ae] with z hz
    rw [P.r_real i hz,mul_assoc]
    rfl
  have ha := P.coeff_first_int i (P.p i)
  have hb := P.int_u_inv i
  rw [P.integralν,P.integralν]
  congr 1
  refine (P.radial_law_first i |>.apply_profile (P.u_meas i) hp ha hb ht
    (P.poly_majorant i k C ha (P.coeff_first_shift i k _))
    (P.poly_majorant i k C hb ((P.bump i k).int_u_inv i)) hu ?_).2
  filter_upwards [P.ae] with z hz
  rw [P.r_real i hz,coeff₁,WeakRadial.scaled,WeakRadial.slope,transport]
  have := P.u_pos hz i
  field_simp
  ring

theorem radial_ibp_second (ht : Profile (scaled φ) (slope φ) C k) :
    (∫ z, ‖P.r i z‖^2 * φ (P.u i z) ∂P.ν) =
      ∫ z, (P.r i z).re * transport (P.p i) φ (P.u i z) ∂P.ν := by
  have hp := P.ae.mono fun _ hz => P.u_pos hz i
  have hj := P.energy_int i
  have hj' := (P.bump i k).energy_int i
  rw [P.bump_score] at hj'
  have hi := profile_int (P.u_meas i) hp hj (P.poly_majorant i k C hj hj') ht.nonneg
    (ht.cont.measurable_piecewise continuousOn_const measurableSet_Ioi) ht.value
  have hu : Integrable (fun z => ‖P.r i z‖^2 * φ (P.u i z)) P.μ := by
    refine hi.congr ?_
    filter_upwards with z
    rw [P.r_sq,mul_assoc]
    rfl
  have ha := P.coeff_second_int i (P.p i)
  have hb := P.cross_int i
  have hb' := (P.bump i k).cross_int i
  rw [P.bump_cross] at hb'
  rw [P.integralν,P.integralν]
  congr 1
  refine (P.radial_law_second i |>.apply_profile (P.u_meas i) hp ha hb ht
    (P.poly_majorant i k C ha (P.coeff_second_shift i k _))
    (P.poly_majorant i k C hb hb') hu ?_).2
  filter_upwards [P.ae] with z hz
  rw [P.r_real i hz,P.r_sq,coeff₂,WeakRadial.scaled,WeakRadial.slope,transport]
  ring

-- The two identities hold for locally Lipschitz tests. Corners need
-- no separate boundary term. The exponents may vary between factors.
theorem radial_ibp (h : LocallyLipschitzOn (Set.Ioi 0) φ)
    (h₀ : size φ =O[𝓝[>] 0] (fun x => 1/x))
    (htop : size φ =O[atTop] (fun x => x^k)) :
    ((∫ z, (P.r i z).re * φ (P.u i z) ∂P.ν) =
      ∫ z, transport (P.p i) φ (P.u i z) ∂P.ν) ∧
    ((∫ z, ‖P.r i z‖^2 * φ (P.u i z) ∂P.ν) =
      ∫ z, (P.r i z).re * transport (P.p i) φ (P.u i z) ∂P.ν) := by
  obtain ⟨_,ht⟩ := growth_profile h h₀ htop
  exact ⟨P.radial_ibp_first i ht,P.radial_ibp_second i ht⟩

end PateAllOrders.Tilt.Model

end
