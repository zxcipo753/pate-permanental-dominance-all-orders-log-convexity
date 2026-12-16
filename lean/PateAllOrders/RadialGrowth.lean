module

public import PateAllOrders.LipschitzProfile

@[expose] public section

noncomputable section

namespace PateAllOrders.WeakRadial

open MeasureTheory Filter
open scoped Classical Topology Real

open Set Asymptotics

variable {φ : ℝ → ℝ} {a b : ℝ} {k : ℕ}

theorem compact_size (h : LocallyLipschitzOn (Ioi 0) φ) (ha : 0 < a) (hb : a ≤ b) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ Icc a b, x * size φ x ≤ C := by
  have h' := h.mono (show Icc (a/2) (b+1) ⊆ Ioi 0 from fun _ hx =>
    (half_pos ha).trans_le hx.1)
  obtain ⟨K,hK⟩ := h'.exists_lipschitzOnWith_of_compact isCompact_Icc
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn h'.continuousOn
  have hb' := ha.trans_le hb
  refine ⟨b*(|D|+b*K),by positivity,?_⟩
  intro x hx
  have hx' := ha.trans_le hx.1
  have hm : Icc (a/2) (b+1) ∈ 𝓝 x :=
    Icc_mem_nhds ((half_lt_self ha).trans_le hx.1) (hx.2.trans_lt (by linarith))
  have hd := norm_deriv_le_of_lipschitzOn hm hK
  refine mul_le_mul hx.2 ?_ (by unfold size; positivity) hb'.le
  rw [size,norm_mul,Real.norm_of_nonneg hx'.le]
  exact add_le_add ((hD _ (mem_of_mem_nhds hm)).trans (le_abs_self _))
    (mul_le_mul hx.2 hd (norm_nonneg _) hb'.le)

theorem growth_profile (h : LocallyLipschitzOn (Ioi 0) φ)
    (h₀ : size φ =O[𝓝[>] 0] (fun x => 1/x))
    (htop : size φ =O[atTop] (fun x => x^k)) :
    ∃ C, Profile (scaled φ) (slope φ) C (k+1) := by
  obtain ⟨D,hD,hd⟩ := h₀.exists_pos
  obtain ⟨E,hE,he⟩ := htop.exists_pos
  obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hd.bound
  obtain ⟨b,hb⟩ := eventually_atTop.mp he.bound
  obtain ⟨F,hF,hf⟩ := compact_size h ha (le_max_left a b)
  let C := max D (max E F)
  have hDC : D ≤ C := le_max_left _ _
  have hEC : E ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hFC : F ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hc := hD.le.trans hDC
  refine ⟨C,scaled_profile h hc ?_⟩
  intro x hx
  have hn : 0 ≤ size φ x := by unfold size; positivity
  have ht : C ≤ C*(1+x^(k+1)) :=
    le_mul_of_one_le_right hc (le_add_of_nonneg_right (by positivity))
  rcases lt_or_ge x a with h'|h'
  · have hl : ‖size φ x‖ ≤ D * ‖1/x‖ := ha' ⟨hx,h'⟩
    rw [Real.norm_of_nonneg hn,Real.norm_of_nonneg (by positivity : 0 ≤ 1/x),
      ← mul_div_assoc,mul_one,le_div_iff₀ hx,mul_comm] at hl
    exact hl.trans (hDC.trans ht)
  rcases le_or_gt x (max a b) with h''|h''
  · exact (hf x ⟨h',h''⟩).trans (hFC.trans ht)
  have hl := hb x ((le_max_right _ _).trans h''.le)
  rw [Real.norm_of_nonneg hn,Real.norm_of_nonneg (pow_nonneg hx.le k)] at hl
  refine (mul_le_mul_of_nonneg_left hl hx.le).trans ?_
  rw [mul_left_comm,← pow_succ']
  exact mul_le_mul hEC (le_add_of_nonneg_left zero_le_one) (by positivity) hc

end PateAllOrders.WeakRadial

end
