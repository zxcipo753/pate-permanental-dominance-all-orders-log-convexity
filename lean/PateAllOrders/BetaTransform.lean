module

public import PateAllOrders.BetaMajorant

@[expose] public section

noncomputable section

namespace PateAllOrders.Radial

open Finset MeasureTheory Filter
open scoped Classical Topology Real

open Set Real
variable {s u v y : ℝ}

def transK (w : ℝ → ℝ) (x : ℝ) := ∫ t, w t * kernel (x*t) ∂unitMeasure
def transH (w : ℝ → ℝ) (x : ℝ) := ∫ t, w t * H (x*t) ∂unitMeasure

def powWeight (s t : ℝ) := (1-t)^s
def logWeight (s t : ℝ) := -((1-t)^s * log (1-t))

def beta (s : ℝ) := transK (powWeight s)
def ell (s : ℝ) := transH (powWeight s)
def shape (s : ℝ) := transK (logWeight s)
def shapeH (s : ℝ) := transH (logWeight s)

structure UnitBound (w : ℝ → ℝ) (C : ℝ) : Prop where
  pos : 0 ≤ C
  cont : ContinuousOn w (Ioo (0:ℝ) 1)
  le : ∀ t ∈ Ioo (0:ℝ) 1, ‖w t‖ ≤ C

theorem powBound (hs : 0 < s) : UnitBound (powWeight s) 1 := by
  refine ⟨zero_le_one,(continuous_const.sub continuous_id').rpow_const
    (fun _ => Or.inr hs.le) |>.continuousOn,fun t ht => ?_⟩
  have hx := sub_pos.mpr ht.2
  rw [powWeight,Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_one hx.le (sub_le_self _ ht.1.le) hs.le

theorem logBound (hs : 0 < s) : UnitBound (logWeight s) (1/s) := by
  refine ⟨by positivity,?_,fun t ht => ?_⟩
  · exact ((powBound hs).cont.mul ((continuous_const.sub continuous_id').continuousOn.log
      (fun _ ht => (sub_pos.mpr ht.2).ne'))).neg
  rw [logWeight,norm_neg]
  exact log_weight_norm hs ht

theorem H_unit (hu : 0 < u) : Integrable (fun y => H (u*y)) unitMeasure := by
  apply (integrable_const (1:ℝ)).mono' ((H_cont hu).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [unit_ae] with y hy
  obtain ⟨hl,hr⟩ := H_bounds (mul_pos hu hy.1)
  rwa [Real.norm_of_nonneg hl]

namespace UnitBound

variable {C : ℝ} {w : ℝ → ℝ} (hw : UnitBound w C)
include hw

theorem meas : AEStronglyMeasurable w unitMeasure :=
  hw.cont.aestronglyMeasurable measurableSet_Ioo

theorem int_mul {f : ℝ → ℝ} (hf : Integrable f unitMeasure) :
    Integrable (fun y => w y * f y) unitMeasure :=
  hf.bdd_mul hw.meas (unit_ae.mono hw.le)

theorem intK (hu : 0 < u) : Integrable (fun y => w y * kernel (u*y)) unitMeasure :=
  hw.int_mul (kernel_unit hu).1

theorem intH (hu : 0 < u) : Integrable (fun y => w y * H (u*y)) unitMeasure :=
  hw.int_mul (H_unit hu)

theorem boundK (hu : 0 < u) : ‖transK w u‖ ≤ C * (2 / √u) := by
  have hc := hw.pos
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hw.intK hu).norm ((kernel_unit hu).1.const_mul C) ?_).trans ?_)
  · filter_upwards [unit_ae] with y hy
    rw [norm_mul,Real.norm_of_nonneg (kernel_pos (mul_pos hu hy.1)).le]
    exact mul_le_mul_of_nonneg_right (hw.le _ hy) (kernel_pos (mul_pos hu hy.1)).le
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (kernel_unit hu).2 hc

theorem boundH (hu : 0 < u) : ‖transH w u‖ ≤ C := by
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hw.intH hu).norm (integrable_const C) ?_).trans ?_)
  · filter_upwards [unit_ae] with y hy
    obtain ⟨hl,hr⟩ := H_bounds (mul_pos hu hy.1)
    rw [norm_mul,Real.norm_of_nonneg hl]
    exact (mul_le_of_le_one_right (norm_nonneg _) hr).trans (hw.le _ hy)
  simp [unitMeasure,Measure.real,Real.volume_Ioo]

end UnitBound

end PateAllOrders.Radial

end
