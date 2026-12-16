module

public import PateAllOrders.WeakPrimitive

@[expose] public section

noncomputable section

namespace PateAllOrders.WeakRadial

open MeasureTheory Filter
open scoped Classical Topology Real

open Set

variable {D : Type} [MeasurableSpace D] {μ : Measure D} {u A B : D → ℝ}

-- A profile is the product u φ(u). Its value and scaled derivative
-- remain bounded at zero, including for the inverse test.
structure Profile (f d : ℝ → ℝ) (C : ℝ) (k : ℕ) : Prop where
  nonneg : 0 ≤ C
  cont : ContinuousOn f (Ioi 0)
  meas : Measurable ((Ioi (0:ℝ)).indicator d)
  ftc : ∀ a b, 0 < a → a ≤ b → (∫ x in a..b, d x) = f b - f a
  value : ∀ x, 0 < x → ‖f x‖ ≤ C*(1+x^k)
  slope : ∀ x, 0 < x → ‖x*d x‖ ≤ C*(1+x^k)

variable {f d : ℝ → ℝ} {C a b : ℝ} {k : ℕ}

def stop (a b x : ℝ) := max a (min x b)
def trim (a b : ℝ) (d : ℝ → ℝ) := (Ioc a b).indicator d

theorem Profile.meas_trim (h : Profile f d C k) (ha : 0 < a) (b : ℝ) :
    Measurable (trim a b d) := by
  have he : trim a b d = (Ioc a b).indicator ((Ioi 0).indicator d) := by
    funext x
    by_cases hx : x ∈ Ioc a b
    · simp only [trim,indicator_of_mem hx,indicator_of_mem
        (show x ∈ Ioi 0 from ha.trans hx.1)]
    simp only [trim,indicator_of_notMem hx]
  rw [he]
  exact h.meas.indicator measurableSet_Ioc

theorem Profile.trim_bound (h : Profile f d C k) (ha : 0 < a) (hb : a ≤ b)
    (x : ℝ) : ‖trim a b d x‖ ≤ C*(1+b^k)/a := by
  have hc := h.nonneg
  have hb' := ha.trans_le hb
  by_cases hx : x ∈ Ioc a b
  · have hx' := ha.trans hx.1
    rw [trim,indicator_of_mem hx,le_div_iff₀ ha,mul_comm]
    have ht := h.slope x hx'
    rw [norm_mul,Real.norm_of_nonneg hx'.le] at ht
    exact (mul_le_mul_of_nonneg_right hx.1.le (norm_nonneg _)).trans
      (ht.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (pow_le_pow_left₀ hx'.le hx.2 k)) hc))
  rw [trim,indicator_of_notMem hx,norm_zero]
  positivity

theorem Profile.stop_eq (h : Profile f d C k) (ha : 0 < a)
    {x : ℝ} (hx : 0 < x) :
    f (stop a b x) = f a + ∫ t in (0:ℝ)..x, trim a b d t := by
  rw [stop,trim,intervalIntegral.integral_of_le hx.le,setIntegral_indicator measurableSet_Ioc,
    Ioc_inter_Ioc,max_eq_right ha.le]
  rcases le_total a (min x b) with h'|h'
  · rw [max_eq_right h',← intervalIntegral.integral_of_le h',h.ftc _ _ ha h']
    ring
  rw [max_eq_left h',Ioc_eq_empty (not_lt.mpr h'),setIntegral_empty,add_zero]

theorem Law.truncated [IsFiniteMeasure μ] (h : Law μ u A B)
    (hu : Measurable u) (hp : ∀ᵐ z ∂μ, 0 < u z)
    (hA : Integrable A μ) (hB : Integrable B μ)
    (ht : Profile f d C k) (ha : 0 < a) (hb : a ≤ b) :
    Pair μ u A B (fun x => f (stop a b x)) (fun x => x * trim a b d x) := by
  have he := h.primitive hu hp hA hB (f a) (ha.trans_le hb)
    (ht.meas_trim ha b) (ht.trim_bound ha hb) (fun x hx =>
      indicator_of_notMem (show x ∉ Ioc a b from fun h' => hx.not_ge h'.2) d)
  exact (integral_congr_ae (hp.mono fun z hz =>
    congrArg (A z * ·) (ht.stop_eq ha hz))).trans he

end PateAllOrders.WeakRadial

end
