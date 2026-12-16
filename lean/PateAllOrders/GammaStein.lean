module

public import PateAllOrders.IsolatedFactor
public import PateAllOrders.BetaCalculus

@[expose] public section

noncomputable section

namespace PateAllOrders.Stoch

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set Real
variable {s b x u : ℝ}

def w (s x : ℝ) := x^s * exp (-x)
def test (b x : ℝ) := 1/(x+b)^2
def mean (s b : ℝ) := (∫ x in Ioi (0:ℝ), w s x/(x+b)^2) / Gamma (1+s)
def average (s : ℝ) (f : ℝ → ℝ) := (∫ x in Ioi (0:ℝ), w s x * f x) / Gamma (1+s)
def centered (s : ℝ) (f : ℝ → ℝ) (x : ℝ) := average s f - f x
def source (s : ℝ) (f : ℝ → ℝ) (x : ℝ) := w s x * centered s f x
def flux (s : ℝ) (f : ℝ → ℝ) (u : ℝ) := -(∫ x in (0:ℝ)..u, source s f x)
def sol (s : ℝ) (f : ℝ → ℝ) := (Ioi (0:ℝ)).indicator (fun x => flux s f x / w s x)

theorem average_test (s b : ℝ) : average s (test b) = mean s b := by
  simp only [average,mean,test,mul_one_div]

theorem mass (hs : 0 < s) : (∫ x in Ioi (0:ℝ), w s x) = Gamma (1+s) := by
  simp only [w,mul_comm (_ ^ s)]
  rw [← Fock.radial_law (fun x => x^s),Fock.shifted_gamma (by linarith : -1 < s)]

theorem w_pos (hu : 0 < u) (s : ℝ) : 0 < w s u := by unfold w; positivity

theorem w_int (hs : 0 < s) : IntegrableOn (w s) (Ioi (0:ℝ)) :=
  Integrable.of_integral_ne_zero ((mass hs).trans_ne (Gamma_pos_of_pos (by positivity)).ne')

theorem test_bound (hb : 0 < b) (hx : 0 < x) : ‖test b x‖ ≤ 1/b^2 := by
  rw [test,norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hb.le
    (le_add_of_nonneg_left hx.le) _)

theorem test_strict (hb : 0 < b) (hu : 0 < u) (h : u < x) : test b x < test b u := by
  apply one_div_lt_one_div_of_lt (by positivity : 0 < (u+b)^2)
  nlinarith

structure BoundedTest (f : ℝ → ℝ) (C : ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, 0 < x → ‖f x‖ ≤ C

variable {f : ℝ → ℝ} {C : ℝ}

theorem BoundedTest.nonneg (hf : BoundedTest f C) : 0 ≤ C :=
  (norm_nonneg _).trans (hf.bound 1 zero_lt_one)

theorem source_meas (s : ℝ) (hf : BoundedTest f C) : Measurable (source s f) := by
  unfold source w centered
  have := hf.meas
  fun_prop

theorem test_int (hs : 0 < s) (hf : BoundedTest f C) :
    IntegrableOn (fun x => w s x * f x) (Ioi (0:ℝ)) :=
  (w_int hs).mul_bdd hf.meas.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => hf.bound _ hx)

theorem average_bound (hs : 0 < s) (hf : BoundedTest f C) : ‖average s f‖ ≤ C := by
  have hp := Gamma_pos_of_pos (show 0 < 1+s by positivity)
  rw [average,norm_div,Real.norm_of_nonneg hp.le,div_le_iff₀ hp]
  refine (norm_integral_le_of_norm_le ((w_int hs).const_mul C) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul,Real.norm_of_nonneg (w_pos hx s).le,mul_comm]
    exact mul_le_mul_of_nonneg_right (hf.bound x hx) (w_pos hx s).le
  rw [integral_const_mul,mass hs]

theorem source_int (hs : 0 < s) (hf : BoundedTest f C) :
    IntegrableOn (source s f) (Ioi (0:ℝ)) := by
  unfold source centered
  simp only [mul_sub]
  exact ((w_int hs).mul_const _).sub (test_int hs hf)

theorem source_zero (hs : 0 < s) (hf : BoundedTest f C) :
    (∫ x in Ioi (0:ℝ), source s f x) = 0 := by
  simp only [source,centered,mul_sub]
  rw [integral_sub ((w_int hs).mul_const _) (test_int hs hf),integral_mul_const,
    mass hs,average,mul_div_cancel₀ _ (Gamma_pos_of_pos (by positivity : 0 < 1+s)).ne']
  exact sub_self _

theorem upper_flux (hs : 0 < s) (hf : BoundedTest f C) (hu : 0 < u) :
    flux s f u = ∫ x in Ioi u, source s f x := by
  rw [flux,← intervalIntegral.integral_Ioi_sub_Ioi (source_int hs hf) hu.le,
    source_zero hs hf,zero_sub,neg_neg]

theorem source_bound (hs : 0 < s) (hf : BoundedTest f C) (hu : 0 < u) :
    ‖source s f u‖ ≤ (C+C)*w s u := by
  rw [source,norm_mul,norm_of_nonneg (w_pos hu _).le,mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((norm_sub_le _ _).trans (add_le_add (average_bound hs hf) (hf.bound u hu))) (w_pos hu _).le

end PateAllOrders.Stoch

end
