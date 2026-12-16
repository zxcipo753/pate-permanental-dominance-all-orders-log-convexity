module

public import PateAllOrders.RadialTruncation

@[expose] public section

noncomputable section

namespace PateAllOrders.WeakRadial

open MeasureTheory Filter
open scoped Classical Topology Real

open Set

variable {D : Type} [MeasurableSpace D] {μ : Measure D} {u A B : D → ℝ}
variable {f d : ℝ → ℝ} {C : ℝ} {k : ℕ}

def lo (n : ℕ) : ℝ := 1/((n:ℝ)+1)
def hi (n : ℕ) : ℝ := (n:ℝ)+1

theorem lo_pos (n : ℕ) : 0 < lo n := by unfold lo; positivity
theorem lo_one (n : ℕ) : lo n ≤ 1 := by
  rw [lo,div_le_iff₀ (by positivity)]
  simp
theorem lo_hi (n : ℕ) : lo n ≤ hi n := (lo_one n).trans (by simp [hi])

theorem inside {x : ℝ} (hx : 0 < x) : ∀ᶠ n : ℕ in atTop, x ∈ Ioc (lo n) (hi n) := by
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hx),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop x)] with n h hn
  exact ⟨h,hn.trans (le_add_of_nonneg_right zero_le_one)⟩

theorem Profile.stopped_bound (h : Profile f d C k) (n : ℕ) (x : ℝ) (hx : 0 < x) :
    ‖f (stop (lo n) (hi n) x)‖ ≤ C*(2+x^k) := by
  have ht := (lo_pos n).trans_le (le_max_left (lo n) (min x (hi n)))
  refine (h.value _ ht).trans (mul_le_mul_of_nonneg_left ?_ h.nonneg)
  rcases le_total (lo n) (min x (hi n)) with h'|h'
  · rw [max_eq_right h']
    exact add_le_add (by norm_num) (pow_le_pow_left₀ (ht.le.trans_eq
      (max_eq_right h')) (min_le_left _ _) _)
  rw [max_eq_left h']
  linarith [pow_le_one₀ (lo_pos n).le (lo_one n) (n := k),pow_nonneg hx.le k]

theorem Law.extend [IsFiniteMeasure μ] (h : Law μ u A B)
    (hu : Measurable u) (hp : ∀ᵐ z ∂μ, 0 < u z)
    (hA : Integrable A μ) (hB : Integrable B μ)
    (ht : Profile f d C k)
    (hM : Integrable (fun z => ‖A z‖ * (C*(2+u z^k))) μ)
    (hN : Integrable (fun z => ‖B z‖ * (C*(2+u z^k))) μ) :
    Pair μ u A B f (fun x => x * d x) := by
  refine pass_pair hu hp (F := fun n x => f (stop (lo n) (hi n) x))
    (G := fun n x => x * trim (lo n) (hi n) d x) (M := fun x => C*(2+x^k))
    hA hB hM hN ?_ (fun n => measurable_id.mul (ht.meas_trim (lo_pos n) _))
    ht.stopped_bound ?_ ?_ ?_
    (fun n => h.truncated hu hp hA hB ht (lo_pos n) (lo_hi n))
  · intro n
    exact (ht.cont.comp_continuous (show Continuous (stop (lo n) (hi n)) by unfold stop; fun_prop)
      (fun _ => (lo_pos n).trans_le (le_max_left _ _))).measurable
  · intro n x hx
    have hc := ht.nonneg
    by_cases he : x ∈ Ioc (lo n) (hi n)
    · rw [trim,indicator_of_mem he]
      exact (ht.slope x hx).trans (mul_le_mul_of_nonneg_left (by linarith) hc)
    rw [trim,indicator_of_notMem he,mul_zero,norm_zero]
    positivity
  · filter_upwards [hp] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [inside hz] with n hn
    simp only [stop,min_eq_left hn.2,max_eq_right hn.1.le]
  filter_upwards [hp] with z hz
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [inside hz] with n hn
  rw [trim,indicator_of_mem hn]

end PateAllOrders.WeakRadial

end
