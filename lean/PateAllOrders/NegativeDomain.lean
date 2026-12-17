module

public import PateAllOrders.PosDefDet
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section

namespace PateAllOrders.Fock

open MeasureTheory Complex Real Finset Matrix
open scoped ComplexOrder Classical

section RankDomain

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]

/-- Dimension of the span of the vectors indexed by `S`. -/
def spanRank (v : I → E → ℂ) (S : Finset I) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ (v '' (S : Set I)))

/-- Open rank-domain condition (8.2) for negative exponent parameters `p`. -/
def rankDomain (v : I → E → ℂ) (p : I → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ ∀ S : Finset I, S.Nonempty → ∑ i ∈ S, p i < (spanRank v S : ℝ)

omit [DecidableEq I] in
lemma nonempty_powerset_nonempty [Nonempty I] :
    (Finset.univ.powerset.filter (Finset.Nonempty (α := I))).Nonempty :=
  ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Subset.refl _), Finset.univ_nonempty⟩⟩

/-- Exact critical threshold `t_*` for a positive weight vector `α`. -/
def tStar [Nonempty I] (v : I → E → ℂ) (α : I → ℝ) : ℝ :=
  (Finset.univ.powerset.filter Finset.Nonempty).inf' nonempty_powerset_nonempty
    (fun S => (spanRank v S : ℝ) / ∑ i ∈ S, α i)

/-- The determinant integral `Z(p) = ∫ exp(p · y) / H(y) dy`. -/
def detZ (v : I → E → ℂ) (p : I → ℝ) : ℝ :=
  ∫ y : I → ℝ, Real.exp (∑ i, p i * y i) / Hdet v y

omit [DecidableEq E] in
theorem spanRank_eq_submatrix_rank {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (S : Finset I) :
    spanRank v S = (M.submatrix (Subtype.val : {i : I // i ∈ S} → I) (Subtype.val : {i : I // i ∈ S} → I)).rank := by
  let V : Matrix E {i : I // i ∈ S} ℂ := fun x i => v i.1 x
  let MS : Matrix {i : I // i ∈ S} {i : I // i ∈ S} ℂ := M.submatrix Subtype.val Subtype.val
  have hMS : MS = Vᴴ * V := by
    ext i j
    rw [Matrix.mul_apply]; simp only [MS, Matrix.submatrix_apply, V]
    exact hv i.1 j.1
  have hker : LinearMap.ker MS.mulVecLin = LinearMap.ker V.mulVecLin := by
    ext c
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hc
      have hquad : dotProduct (star (V *ᵥ c)) (V *ᵥ c) = 0 := by
        have h1 : dotProduct (star c) (MS *ᵥ c) = 0 := by rw [hc, dotProduct_zero]
        have hdirect : dotProduct (star c) ((Vᴴ * V) *ᵥ c) = dotProduct (star (V *ᵥ c)) (V *ᵥ c) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Pi.star_apply, star_sum, star_mul']
          calc ∑ i : ↥S, star (c i) * ∑ j : ↥S, (∑ x : E, star (V x i) * V x j) * c j
              = ∑ i : ↥S, ∑ j : ↥S, ∑ x : E, star (c i) * (star (V x i) * V x j * c j) := by
                  refine sum_congr rfl fun i _ => ?_
                  simp_rw [Finset.sum_mul, Finset.mul_sum]
            _ = ∑ i : ↥S, ∑ x : E, ∑ j : ↥S, star (c i) * (star (V x i) * V x j * c j) :=
                  sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ x : E, ∑ i : ↥S, ∑ j : ↥S, star (c i) * (star (V x i) * V x j * c j) :=
                  Finset.sum_comm
            _ = ∑ x : E, (∑ i : ↥S, star (V x i) * star (c i)) * ∑ j : ↥S, V x j * c j := by
                  refine sum_congr rfl fun x _ => ?_
                  simp_rw [Finset.sum_mul, Finset.mul_sum]
                  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
        rw [← hMS] at hdirect
        rw [← hdirect, h1]
      have hre := congrArg Complex.re hquad
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
      have hterm : ∀ x : E, (star ((V *ᵥ c) x) * (V *ᵥ c) x).re = ‖(V *ᵥ c) x‖ ^ 2 := by
        intro x
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      simp_rw [hterm] at hre
      have hall : ∀ x ∈ (univ : Finset E), ‖(V *ᵥ c) x‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)).mp hre
      ext x
      have hx := hall x (mem_univ x)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    · intro hc
      rw [hMS, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_zero]
  have hrange : LinearMap.range V.mulVecLin = Submodule.span ℂ (v '' (S : Set I)) := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      have hsum : V *ᵥ c = ∑ i : S, c i • v i.1 := by
        ext x
        simp only [Matrix.mulVec, dotProduct, V, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine sum_congr rfl fun i _ => mul_comm _ _
      rw [Matrix.mulVecLin_apply, hsum]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, i.2, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨Pi.single ⟨i, hi⟩ (1 : ℂ), ?_⟩
      ext x
      rw [Matrix.mulVecLin_apply]
      simp only [Matrix.mulVec, dotProduct, V]
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact absurd (mem_univ _) h
  have h1 := LinearMap.finrank_range_add_finrank_ker MS.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker V.mulVecLin
  rw [hker] at h1
  have hreq : Module.finrank ℂ (LinearMap.range MS.mulVecLin) =
      Module.finrank ℂ (LinearMap.range V.mulVecLin) := by omega
  unfold spanRank Matrix.rank
  rw [← hrange, ← hreq]

omit [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] in
theorem spanRank_singleton_of_ne_zero (v : I → E → ℂ) {i : I} (hvi : v i ≠ 0) :
    spanRank v {i} = 1 := by
  unfold spanRank
  rw [Finset.coe_singleton, Set.image_singleton]
  exact finrank_span_singleton hvi

omit [Fintype I] [DecidableEq I] [DecidableEq E] in
theorem spanRank_pos_of_nonempty {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {S : Finset I} (hS : S.Nonempty) : 0 < spanRank v S := by
  obtain ⟨i, hi⟩ := hS
  have hvi : v i ≠ 0 := by
    intro h0
    have hM := hv i i
    simp [h0] at hM
    exact (hd i).ne' (by simp [hM])
  have hsub : Submodule.span ℂ ({v i} : Set (E → ℂ)) ≤ Submodule.span ℂ (v '' (S : Set I)) :=
    Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨i, hi, rfl⟩)
  have h1 : 1 ≤ spanRank v S := by
    rw [← finrank_span_singleton (K := ℂ) hvi]
    exact Submodule.finrank_mono hsub
  omega

omit [Fintype I] [DecidableEq I] [DecidableEq E] in
theorem rankDomain_lt_one {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {p : I → ℝ} (hp : rankDomain v p) (i : I) : p i < 1 := by
  have hvi : v i ≠ 0 := by
    intro h0
    have hM := hv i i
    simp [h0] at hM
    exact (hd i).ne' (by simp [hM])
  have h := hp.2 {i} (singleton_nonempty i)
  rw [sum_singleton, spanRank_singleton_of_ne_zero v hvi, Nat.cast_one] at h
  exact h

omit [DecidableEq I] [DecidableEq E] in
theorem spanRank_eq_card_of_posDef {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hM : M.PosDef) (S : Finset I) :
    spanRank v S = S.card := by
  have hli : LinearIndependent ℂ (fun i : S => v i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let u : I → ℂ := fun i => if h : i ∈ S then c ⟨i, h⟩ else 0
    have hsum_zero : ∀ x : E, (∑ i : I, u i * v i x) = 0 := by
      intro x
      have hx := congrFun hc x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
      rw [← hx]
      calc ∑ i : I, u i * v i x
          = ∑ i ∈ S, u i * v i x := by
              symm; refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [u, hi]
        _ = ∑ i : ↥S, u i.1 * v i.1 x := (Finset.sum_coe_sort S (fun i => u i * v i x)).symm
        _ = ∑ i : ↥S, c i * v i.1 x := sum_congr rfl fun i _ => by simp [u, i.2]
    have hquad : dotProduct (star u) (M *ᵥ u) = 0 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      calc ∑ i : I, ∑ j : I, star (u i) * (M i j * u j)
          = ∑ i : I, ∑ j : I, ∑ x : E, star (u i) * (star (v i x) * v j x) * u j := by
              refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
              rw [hv i j, Finset.sum_mul, Finset.mul_sum]
              refine sum_congr rfl fun x _ => by ring
        _ = ∑ x : E, star (∑ i : I, u i * v i x) * (∑ j : I, u j * v j x) := by
              simp_rw [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
              calc ∑ i : I, ∑ j : I, ∑ x : E, star (u i) * (star (v i x) * v j x) * u j
                  = ∑ i : I, ∑ x : E, ∑ j : I, star (u i) * (star (v i x) * v j x) * u j :=
                      sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ x : E, ∑ i : I, ∑ j : I, star (u i) * (star (v i x) * v j x) * u j :=
                      Finset.sum_comm
                _ = ∑ x : E, ∑ i : I, ∑ j : I, star (u i) * star (v i x) * (u j * v j x) :=
                      sum_congr rfl fun x _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
        _ = 0 := by simp [hsum_zero]
    have hu0 : u = 0 := by
      by_contra hne
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hne
      rw [hquad] at hpos
      exact lt_irrefl 0 hpos
    intro i
    have hi := congrFun hu0 i.1
    simp [u, i.2] at hi
    exact hi
  have hrange : Set.range (fun i : S => v i.1) = v '' (S : Set I) := by
    ext x; simp
  unfold spanRank
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]

omit [DecidableEq I] [DecidableEq E] in
theorem tStar_pos [Nonempty I] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {α : I → ℝ} (hα : ∀ i, 0 < α i) : 0 < tStar v α := by
  unfold tStar
  rw [Finset.lt_inf'_iff]
  intro S hS
  have hSne := (Finset.mem_filter.mp hS).2
  exact div_pos (Nat.cast_pos.mpr (spanRank_pos_of_nonempty v hv hd hSne))
    (Finset.sum_pos (fun i _ => hα i) hSne)

omit [DecidableEq I] [DecidableEq E] in
theorem tStar_eq_one_of_posDef [Nonempty I] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hM : M.PosDef) :
    tStar v (fun _ => (1 : ℝ)) = 1 := by
  unfold tStar
  apply le_antisymm
  · have hmem : Finset.univ ∈ Finset.univ.powerset.filter (Finset.Nonempty (α := I)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Subset.refl _), Finset.univ_nonempty⟩
    refine (Finset.inf'_le (f := fun S => (spanRank v S : ℝ) / ∑ _i ∈ S, (1 : ℝ)) hmem).trans_eq ?_
    rw [spanRank_eq_card_of_posDef v hv hM univ, Finset.sum_const, nsmul_eq_mul, mul_one,
      div_self (Nat.cast_ne_zero.mpr Finset.univ_nonempty.card_pos.ne')]
  · rw [Finset.le_inf'_iff]
    intro S hS
    have hSne := (Finset.mem_filter.mp hS).2
    rw [spanRank_eq_card_of_posDef v hv hM S, Finset.sum_const, nsmul_eq_mul, mul_one,
      div_self (Nat.cast_ne_zero.mpr hSne.card_pos.ne')]

omit [Fintype E] [DecidableEq I] [DecidableEq E] in
theorem rankDomain_ray_iff [Nonempty I] (v : I → E → ℂ) {α : I → ℝ} (hα : ∀ i, 0 < α i)
    {t : ℝ} (ht : t < 0) :
    rankDomain v (fun i => (-t) * α i) ↔ -tStar v α < t := by
  have hneg : 0 < -t := neg_pos.mpr ht
  constructor
  · intro hdom
    have hlt : -t < tStar v α := by
      unfold tStar
      rw [Finset.lt_inf'_iff]
      intro S hS
      have hSne := (Finset.mem_filter.mp hS).2
      have hαS : 0 < ∑ i ∈ S, α i := Finset.sum_pos (fun i _ => hα i) hSne
      rw [lt_div_iff₀ hαS]
      have h := hdom.2 S hSne
      rw [← Finset.mul_sum] at h
      exact h
    linarith
  · intro hgt
    refine ⟨fun i => mul_pos hneg (hα i), fun S hSne => ?_⟩
    have hαS : 0 < ∑ i ∈ S, α i := Finset.sum_pos (fun i _ => hα i) hSne
    have hmem : S ∈ Finset.univ.powerset.filter (Finset.Nonempty (α := I)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hSne⟩
    have hle : tStar v α ≤ (spanRank v S : ℝ) / ∑ i ∈ S, α i :=
      Finset.inf'_le (f := fun S => (spanRank v S : ℝ) / ∑ i ∈ S, α i) hmem
    have hlt : -t < (spanRank v S : ℝ) / ∑ i ∈ S, α i := lt_of_lt_of_le (by linarith) hle
    rw [← Finset.mul_sum]
    exact (lt_div_iff₀ hαS).mp hlt

end RankDomain

section GreedyDecay

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]

/-- Greedy independent subset selected along a sequence `seq : ℕ → I`. -/
def greedyPrefix (v : I → E → ℂ) (seq : ℕ → I) : ℕ → Finset I
  | 0 => ∅
  | j + 1 =>
      let B := greedyPrefix v seq j
      if v (seq j) ∈ Submodule.span ℂ (v '' (B : Set I)) then B else insert (seq j) B

omit [Fintype I] [Fintype E] [DecidableEq E] in
lemma greedyPrefix_subset (v : I → E → ℂ) (seq : ℕ → I) (j : ℕ) :
    greedyPrefix v seq j ⊆ (Finset.range j).image seq := by
  induction j with
  | zero => simp [greedyPrefix]
  | succ j ih =>
      simp only [greedyPrefix, Finset.range_add_one, Finset.image_insert]
      split_ifs
      · exact ih.trans (Finset.subset_insert _ _)
      · exact Finset.insert_subset_insert _ ih

omit [Fintype I] [Fintype E] [DecidableEq E] in
lemma greedyPrefix_span (v : I → E → ℂ) (seq : ℕ → I) (j : ℕ) :
    Submodule.span ℂ (v '' ((greedyPrefix v seq j : Finset I) : Set I)) =
      Submodule.span ℂ (v '' (((Finset.range j).image seq : Finset I) : Set I)) := by
  induction j with
  | zero => simp [greedyPrefix]
  | succ j ih =>
      simp only [greedyPrefix, Finset.range_add_one, Finset.image_insert]
      split_ifs with hmem
      · rw [ih, Finset.coe_insert, Set.image_insert_eq]
        apply le_antisymm
        · exact Submodule.span_mono (Set.subset_insert _ _)
        · rw [Submodule.span_le, Set.insert_subset_iff]
          exact ⟨ih ▸ hmem, Submodule.subset_span⟩
      · rw [Finset.coe_insert, Set.image_insert_eq, Finset.coe_insert, Set.image_insert_eq,
          Submodule.span_insert, Submodule.span_insert, ih]

omit [Fintype I] [Fintype E] [DecidableEq E] in
lemma greedyPrefix_linIndep (v : I → E → ℂ) (seq : ℕ → I) (j : ℕ) :
    LinearIndependent ℂ (fun x : greedyPrefix v seq j => v x.1) := by
  induction j with
  | zero =>
      rw [Fintype.linearIndependent_iff]
      intro c _ x
      exact absurd x.2 (by simp [greedyPrefix])
  | succ j ih =>
      by_cases hmem : v (seq j) ∈ Submodule.span ℂ (v '' ((greedyPrefix v seq j : Finset I) : Set I))
      · have heq : greedyPrefix v seq (j + 1) = greedyPrefix v seq j := by
          simp only [greedyPrefix, hmem, ite_true]
        rw [heq]
        exact ih
      · have heq : greedyPrefix v seq (j + 1) = insert (seq j) (greedyPrefix v seq j) := by
          simp only [greedyPrefix, hmem, ite_false]
        rw [heq]
        have hnot : seq j ∉ greedyPrefix v seq j := by
          intro h
          exact hmem (Submodule.subset_span ⟨seq j, h, rfl⟩)
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsplit : ∑ x : ↥(insert (seq j) (greedyPrefix v seq j)), c x • v x.1 =
            c ⟨seq j, mem_insert_self _ _⟩ • v (seq j) +
              ∑ x : ↥(greedyPrefix v seq j), c ⟨x.1, mem_insert_of_mem x.2⟩ • v x.1 := by
          let f : I → E → ℂ := fun i =>
            if h : i ∈ insert (seq j) (greedyPrefix v seq j) then c ⟨i, h⟩ • v i else 0
          have hL : (∑ x : ↥(insert (seq j) (greedyPrefix v seq j)), c x • v x.1) =
              ∑ i ∈ insert (seq j) (greedyPrefix v seq j), f i := by
            rw [← Finset.sum_coe_sort (insert (seq j) (greedyPrefix v seq j)) f]
            refine sum_congr rfl fun x _ => by simp only [f, x.2, dite_true]
          have hR : (∑ x : ↥(greedyPrefix v seq j), c ⟨x.1, mem_insert_of_mem x.2⟩ • v x.1) =
              ∑ i ∈ greedyPrefix v seq j, f i := by
            rw [← Finset.sum_coe_sort (greedyPrefix v seq j) f]
            refine sum_congr rfl fun x _ => by simp only [f, mem_insert_of_mem x.2, dite_true]
          rw [hL, hR, Finset.sum_insert hnot]
          simp [f]
        rw [hsplit] at hc
        have hc0 : c ⟨seq j, mem_insert_self _ _⟩ = 0 := by
          by_contra hne
          have hrel : v (seq j) =
              -(c ⟨seq j, mem_insert_self _ _⟩)⁻¹ •
                ∑ x : greedyPrefix v seq j, c ⟨x.1, mem_insert_of_mem x.2⟩ • v x.1 := by
            have h1 : c ⟨seq j, mem_insert_self _ _⟩ • v (seq j) =
                -(∑ x : greedyPrefix v seq j, c ⟨x.1, mem_insert_of_mem x.2⟩ • v x.1) :=
              eq_neg_of_add_eq_zero_left hc
            calc v (seq j) = (c ⟨seq j, mem_insert_self _ _⟩)⁻¹ •
                    (c ⟨seq j, mem_insert_self _ _⟩ • v (seq j)) := by
                      rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
              _ = _ := by rw [h1, smul_neg, neg_smul]
          apply hmem
          rw [hrel]
          exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, x.2, rfl⟩))
        rw [hc0, zero_smul, zero_add] at hc
        have hrest := Fintype.linearIndependent_iff.mp ih
          (fun x => c ⟨x.1, mem_insert_of_mem x.2⟩) hc
        intro x
        rcases Finset.mem_insert.mp x.2 with hx | hx
        · exact (show x = ⟨seq j, mem_insert_self _ _⟩ from Subtype.ext hx) ▸ hc0
        · exact hrest ⟨x.1, hx⟩

omit [Fintype I] [Fintype E] [DecidableEq E] in
lemma greedyPrefix_card (v : I → E → ℂ) (seq : ℕ → I) (j : ℕ) :
    (greedyPrefix v seq j).card = spanRank v ((Finset.range j).image seq) := by
  have hli := greedyPrefix_linIndep v seq j
  have hrange : Set.range (fun x : greedyPrefix v seq j => v x.1) =
      v '' ((greedyPrefix v seq j : Finset I) : Set I) := by
    ext x; simp
  unfold spanRank
  rw [← greedyPrefix_span v seq j, ← hrange, finrank_span_eq_card hli, Fintype.card_coe]

omit [Fintype I] [Fintype E] [DecidableEq E] in
lemma greedyPrefix_sum_eq (v : I → E → ℂ) (seq : ℕ → I) (k : ℕ)
    (hinj : ∀ a < k, ∀ b < k, seq a = seq b → a = b) (f : I → ℝ) :
    ∑ i ∈ greedyPrefix v seq k, f i =
      ∑ j ∈ Finset.range k,
        (((greedyPrefix v seq (j + 1)).card : ℝ) - ((greedyPrefix v seq j).card : ℝ)) *
          f (seq j) := by
  induction k with
  | zero => simp [greedyPrefix]
  | succ k ih =>
      have hinj' : ∀ a < k, ∀ b < k, seq a = seq b → a = b :=
        fun a ha b hb => hinj a (Nat.lt_succ_of_lt ha) b (Nat.lt_succ_of_lt hb)
      rw [Finset.sum_range_succ, ← ih hinj']
      have hnot : seq k ∉ greedyPrefix v seq k := by
        intro hmem
        have himg := greedyPrefix_subset v seq k hmem
        obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp himg
        have hjlt : j < k := Finset.mem_range.mp hj
        have heq := hinj j (Nat.lt_succ_of_lt hjlt) k (Nat.lt_succ_self k) hj_eq
        omega
      simp only [greedyPrefix]
      split_ifs
      · simp
      · rw [Finset.sum_insert hnot, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
        ring

lemma abel_sum_diff (k : ℕ) (a z : ℕ → ℝ) :
    ∑ j ∈ Finset.range k, (a (j + 1) - a j) * z j =
      a k * z k - a 0 * z 0 + ∑ j ∈ Finset.range k, a (j + 1) * (z j - z (j + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring

omit [Fintype I] in
lemma exists_sorted_list (y : I → ℝ) (P : Finset I) :
    ∃ L : List I, L.Nodup ∧ L.toFinset = P ∧ L.Pairwise (fun a b => y b ≤ y a) := by
  induction hn : P.card generalizing P with
  | zero =>
      rw [Finset.card_eq_zero.mp hn]
      exact ⟨[], List.nodup_nil, rfl, List.Pairwise.nil⟩
  | succ n ih =>
      have hne : P.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, haP, hamax⟩ := Finset.exists_max_image P y hne
      have hcard : (P.erase a).card = n := by
        rw [Finset.card_erase_of_mem haP, hn, Nat.add_sub_cancel]
      obtain ⟨L', hnd', hset', hp'⟩ := ih (P.erase a) hcard
      have hanot : a ∉ L' := by
        intro h
        have : a ∈ L'.toFinset := List.mem_toFinset.mpr h
        rw [hset'] at this
        exact (Finset.notMem_erase a P) this
      refine ⟨a :: L', List.nodup_cons.mpr ⟨hanot, hnd'⟩, ?_, ?_⟩
      · rw [List.toFinset_cons, hset', Finset.insert_erase haP]
      · refine List.pairwise_cons.mpr ⟨fun b hb => ?_, hp'⟩
        have hbP : b ∈ P := Finset.mem_of_mem_erase (hset' ▸ List.mem_toFinset.mpr hb)
        exact hamax b hbP

omit [Fintype I] [DecidableEq I] [DecidableEq E] in
theorem posDef_gram_of_linIndep (v : I → E → ℂ) (B : Finset I)
    (hli : LinearIndependent ℂ (fun x : B => v x.1)) :
    (Matrix.of (fun (i j : B) => ∑ x : E, star (v i.1 x) * v j.1 x)).PosDef := by
  let G : Matrix B B ℂ := Matrix.of (fun (i j : B) => ∑ x : E, star (v i.1 x) * v j.1 x)
  have hH : G.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, G, Matrix.of_apply, star_sum, star_mul', star_star]
    refine sum_congr rfl fun x _ => mul_comm _ _
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun c hc => ?_⟩
  have hcomb : (∑ i : B, c i • v i.1) ≠ 0 := by
    intro h0
    have hall := Fintype.linearIndependent_iff.mp hli c h0
    exact hc (funext hall)
  have hne : ∃ x : E, (∑ i : B, c i * v i.1 x) ≠ 0 := by
    by_contra h
    push Not at h
    apply hcomb
    ext x
    simpa [Finset.sum_apply] using h x
  have hquad : dotProduct (star c) (G *ᵥ c) =
      ∑ x : E, ((‖∑ i : B, c i * v i.1 x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, G, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
    calc ∑ i : B, ∑ j : B, star (c i) * ((∑ x : E, star (v i.1 x) * v j.1 x) * c j)
        = ∑ x : E, star (∑ i : B, c i * v i.1 x) * (∑ j : B, c j * v j.1 x) := by
            simp_rw [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
            calc ∑ i : B, ∑ j : B, ∑ x : E, star (c i) * (star (v i.1 x) * v j.1 x * c j)
                = ∑ i : B, ∑ x : E, ∑ j : B, star (c i) * (star (v i.1 x) * v j.1 x * c j) :=
                    sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ x : E, ∑ i : B, ∑ j : B, star (c i) * (star (v i.1 x) * v j.1 x * c j) :=
                    Finset.sum_comm
              _ = ∑ x : E, ∑ i : B, ∑ j : B, star (c i) * star (v i.1 x) * (c j * v j.1 x) :=
                    sum_congr rfl fun x _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ = ∑ x : E, ((‖∑ i : B, c i * v i.1 x‖ ^ 2 : ℝ) : ℂ) := by
            refine sum_congr rfl fun x _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hquad, ← Complex.ofReal_sum]
  rw [Complex.zero_lt_real]
  obtain ⟨x0, hx0⟩ := hne
  exact Finset.sum_pos' (fun x _ => sq_nonneg _) ⟨x0, mem_univ x0, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx0)⟩

theorem Hdet_lower_of_indep (v : I → E → ℂ) (B : Finset I)
    (hli : LinearIndependent ℂ (fun x : B => v x.1)) (y : I → ℝ) :
    ((Matrix.of (fun (i j : B) => ∑ x : E, star (v i.1 x) * v j.1 x)).det).re *
      Real.exp (∑ i ∈ B, y i) ≤ Hdet v y := by
  let G : Matrix B B ℂ := Matrix.of (fun (i j : B) => ∑ x : E, star (v i.1 x) * v j.1 x)
  have hG_pd : G.PosDef := posDef_gram_of_linIndep v B hli
  let HB : Matrix E E ℂ := Hmat (fun i : B => v i.1) (fun i : B => y i.1)
  have hHB_pd : HB.PosDef := Hmat_posDef _ _
  have hdiff_psd : (Hmat v y - HB).PosSemidef := by
    have hsplit : Hmat v y - HB =
        ∑ i ∈ Finset.univ \ B, (Real.exp (y i) : ℂ) • Matrix.vecMulVec (v i) (star (v i)) := by
      unfold HB Hmat
      rw [add_sub_add_left_eq_sub, sub_eq_iff_eq_add]
      have hBsum : (∑ i : B, (Real.exp (y i.1) : ℂ) • Matrix.vecMulVec (v i.1) (star (v i.1))) =
          ∑ i ∈ B, (Real.exp (y i) : ℂ) • Matrix.vecMulVec (v i) (star (v i)) :=
        Finset.sum_coe_sort B (fun i => (Real.exp (y i) : ℂ) • Matrix.vecMulVec (v i) (star (v i)))
      rw [hBsum, Finset.sum_sdiff (Finset.subset_univ B)]
    rw [hsplit]
    exact psd_sum _ fun i _ =>
      (posDef_vecMulVec_psd (v i)).smul (Complex.zero_le_real.mpr (Real.exp_pos _).le)
  have hmono1 : Hdet (fun i : B => v i.1) (fun i : B => y i.1) ≤ Hdet v y :=
    posDef_det_mono hHB_pd hdiff_psd
  have hgram : Hdet (fun i : B => v i.1) (fun i : B => y i.1) =
      ((1 + G * diagonal (fun i : B => (Real.exp (y i.1) : ℂ))).det).re :=
    Hdet_eq_gram (M := G) (fun i : B => v i.1) (fun _ _ => rfl) (fun i : B => y i.1)
  let D : Matrix B B ℂ := diagonal (fun i : B => (Real.exp (y i.1 / 2) : ℂ))
  have hD_sq : D * D = diagonal (fun i : B => (Real.exp (y i.1) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    ring_nf
  have hD_herm : Dᴴ = D := by
    ext i j
    by_cases h : i = j
    · subst h; simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, Complex.star_def, Complex.conj_ofReal]
    · simp [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]
  have hDGD_pd : (D * G * D).PosDef := by
    have hH : (D * G * D).IsHermitian := by
      show (D * G * D)ᴴ = D * G * D
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD_herm, hG_pd.isHermitian.eq,
        Matrix.mul_assoc]
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hH, fun c hc => ?_⟩
    have hDc : D *ᵥ c ≠ 0 := by
      intro h0
      apply hc
      ext i
      have hi := congrFun h0 i
      simp only [D, Matrix.mulVec_diagonal, Pi.zero_apply] at hi
      have hexp : (Real.exp (y i.1 / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      exact (mul_eq_zero.mp hi).resolve_left hexp
    have hquad : dotProduct (star c) ((D * G * D) *ᵥ c) = dotProduct (star (D *ᵥ c)) (G *ᵥ (D *ᵥ c)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec]
      congr 1
      ext i
      simp only [Matrix.vecMul, dotProduct, Matrix.mulVec_diagonal, D, Pi.star_apply,
        star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hji; simp [Matrix.diagonal_apply_ne _ hji]
      · intro h; exact absurd (mem_univ i) h
    rw [hquad]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hG_pd).2 hDc
  have hdet_comm : (1 + G * diagonal (fun i : B => (Real.exp (y i.1) : ℂ))).det =
      (1 + D * G * D).det := by
    rw [← hD_sq, ← Matrix.mul_assoc, Matrix.det_one_add_mul_comm, Matrix.mul_assoc]
  have hmono2 : ((D * G * D).det).re ≤ ((1 + D * G * D).det).re := by
    refine posDef_det_mono hDGD_pd ?_
    have hsub : (1 + D * G * D) - (D * G * D) = (1 : Matrix B B ℂ) := by abel
    rw [hsub]
    exact Matrix.PosSemidef.one
  have hdet_DGD : ((D * G * D).det).re = (G.det).re * Real.exp (∑ i ∈ B, y i) := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, posDef_det_eq_ofReal hG_pd]
    rw [← Complex.ofReal_prod, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hprod : (∏ i : B, Real.exp (y i.1 / 2)) * (∏ i : B, Real.exp (y i.1 / 2)) =
        Real.exp (∑ i ∈ B, y i) := by
      rw [← Finset.prod_mul_distrib]
      have h1 : ∀ i : B, Real.exp (y i.1 / 2) * Real.exp (y i.1 / 2) = Real.exp (y i.1) := by
        intro i; rw [← Real.exp_add]; ring_nf
      simp_rw [h1]
      rw [← Real.exp_sum, Finset.sum_coe_sort B y]
    calc (∏ i : B, Real.exp (y i.1 / 2)) * (G.det).re * (∏ i : B, Real.exp (y i.1 / 2))
        = (G.det).re * ((∏ i : B, Real.exp (y i.1 / 2)) * (∏ i : B, Real.exp (y i.1 / 2))) := by ring
      _ = (G.det).re * Real.exp (∑ i ∈ B, y i) := by rw [hprod]
  calc (G.det).re * Real.exp (∑ i ∈ B, y i)
      = ((D * G * D).det).re := hdet_DGD.symm
    _ ≤ ((1 + D * G * D).det).re := hmono2
    _ = ((1 + G * diagonal (fun i : B => (Real.exp (y i.1) : ℂ))).det).re := by rw [hdet_comm]
    _ = Hdet (fun i : B => v i.1) (fun i : B => y i.1) := hgram.symm
    _ ≤ Hdet v y := hmono1

/-- Global factorized exponential decay bound, uniform over any compact margin `δ > 0`. -/
theorem Hdet_exponential_decay [Nonempty I] (v : I → E → ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : I → ℝ) (δ : ℝ), 0 < δ →
      (∀ i, δ ≤ p i) →
      (∀ S : Finset I, S.Nonempty → ∑ i ∈ S, p i + δ ≤ (spanRank v S : ℝ)) →
      ∀ y : I → ℝ,
        Real.exp (∑ i, p i * y i) / Hdet v y ≤
          C * ∏ i : I, Real.exp (-(δ / (Fintype.card I : ℝ)) * |y i|) := by
  let indepSet : Finset (Finset I) :=
    Finset.univ.powerset.filter (fun B => LinearIndependent ℂ (fun x : B => v x.1))
  have hempty_mem : (∅ : Finset I) ∈ indepSet := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro _ _ x
    exact absurd x.2 (Finset.notMem_empty _)
  let gramDet : Finset I → ℝ := fun B =>
    ((Matrix.of (fun (i j : B) => ∑ x : E, star (v i.1 x) * v j.1 x)).det).re
  have hindep_ne : indepSet.Nonempty := ⟨∅, hempty_mem⟩
  let cmin : ℝ := indepSet.inf' hindep_ne gramDet
  have hcmin_pos : 0 < cmin := by
    unfold cmin
    rw [Finset.lt_inf'_iff]
    intro B hB
    exact (posDef_det_real_pos (posDef_gram_of_linIndep v B (Finset.mem_filter.mp hB).2)).1
  refine ⟨cmin⁻¹, inv_pos.mpr hcmin_pos, ?_⟩
  intro p δ hδ hp_lo hp_hi y
  let m : ℝ := (Fintype.card I : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hm_ge1 : (1 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast (Fintype.card_pos : 1 ≤ Fintype.card I)
  let P : Finset I := Finset.univ.filter (fun i => 0 < y i)
  let N : Finset I := Finset.univ.filter (fun i => ¬ (0 < y i))
  have hPN : ∑ i : I, p i * y i = (∑ i ∈ P, p i * y i) + (∑ i ∈ N, p i * y i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < y i)]
  have hPN_abs : ∑ i : I, |y i| = (∑ i ∈ P, y i) + (∑ i ∈ N, (-y i)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < y i)]
    congr 1
    · refine sum_congr rfl fun i hi => abs_of_pos (Finset.mem_filter.mp hi).2
    · refine sum_congr rfl fun i hi => abs_of_nonpos (not_lt.mp (Finset.mem_filter.mp hi).2)
  have hN_bound : ∑ i ∈ N, p i * y i ≤ -(δ / m) * ∑ i ∈ N, (-y i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hyi : y i ≤ 0 := not_lt.mp (Finset.mem_filter.mp hi).2
    have hdm : δ / m ≤ p i := (div_le_self hδ.le hm_ge1).trans (hp_lo i)
    nlinarith
  -- Construct an independent subset B ⊆ P capturing the positive coordinates
  have hP_exists : ∃ B : Finset I, LinearIndependent ℂ (fun x : B => v x.1) ∧
      (∑ i ∈ P, p i * y i) - (∑ i ∈ B, y i) ≤ -(δ / m) * ∑ i ∈ P, y i := by
    by_cases hPne : P.Nonempty
    · obtain ⟨L, hnd, hset, hsort⟩ := exists_sorted_list y P
      have hlen_pos : 0 < L.length := by
        by_contra h0
        have hnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos h0)
        rw [hnil, List.toFinset_nil] at hset
        exact hPne.ne_empty hset.symm
      let seq : ℕ → I := fun j => if hj : j < L.length then L[j] else L[0]
      have hinj : ∀ a < L.length, ∀ b < L.length, seq a = seq b → a = b := by
        intro a ha b hb heq
        simp only [seq, ha, hb, dite_true] at heq
        have hinj_get := List.nodup_iff_injective_getElem.mp hnd
        exact Fin.mk.inj (@hinj_get ⟨a, ha⟩ ⟨b, hb⟩ heq)
      let B : Finset I := greedyPrefix v seq L.length
      refine ⟨B, greedyPrefix_linIndep v seq L.length, ?_⟩
      let z : ℕ → ℝ := fun j => if hj : j < L.length then y L[j] else 0
      let aR : ℕ → ℝ := fun j => ((greedyPrefix v seq j).card : ℝ)
      let aP : ℕ → ℝ := fun j => ∑ t ∈ Finset.range j, p (seq t)
      have hB_sum : ∑ i ∈ B, y i = ∑ j ∈ Finset.range L.length, (aR (j + 1) - aR j) * z j := by
        rw [greedyPrefix_sum_eq v seq L.length hinj y]
        refine sum_congr rfl fun j hj => ?_
        have hjlt := Finset.mem_range.mp hj
        simp [aR, z, seq, hjlt]
      have hP_img : (Finset.range L.length).image seq = P := by
        rw [← hset]
        ext i
        simp only [Finset.mem_image, Finset.mem_range, List.mem_toFinset, List.mem_iff_getElem]
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j, hj, by simp [seq, hj]⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j, hj, by simp [seq, hj]⟩
      have hP_sum : ∑ i ∈ P, p i * y i =
          ∑ j ∈ Finset.range L.length, (aP (j + 1) - aP j) * z j := by
        rw [← hP_img, Finset.sum_image (fun a ha b hb h =>
          hinj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) h)]
        refine sum_congr rfl fun j hj => ?_
        have hjlt := Finset.mem_range.mp hj
        simp only [aP, Finset.sum_range_succ, add_sub_cancel_left, z, seq, hjlt, dite_true]
      have hB_abel := abel_sum_diff L.length aR z
      have hP_abel := abel_sum_diff L.length aP z
      have hzk : z L.length = 0 := by simp [z]
      have haR0 : aR 0 = 0 := by simp [aR, greedyPrefix]
      have haP0 : aP 0 = 0 := by simp [aP]
      rw [hzk, haR0, mul_zero, zero_mul, sub_zero, zero_add] at hB_abel
      rw [hzk, haP0, mul_zero, zero_mul, sub_zero, zero_add] at hP_abel
      have hdiff : (∑ i ∈ B, y i) - (∑ i ∈ P, p i * y i) =
          ∑ j ∈ Finset.range L.length, (aR (j + 1) - aP (j + 1)) * (z j - z (j + 1)) := by
        rw [hB_sum, hP_sum, hB_abel, hP_abel, ← Finset.sum_sub_distrib]
        refine sum_congr rfl fun j _ => by ring
      have hstep : ∀ j ∈ Finset.range L.length,
          δ * (z j - z (j + 1)) ≤ (aR (j + 1) - aP (j + 1)) * (z j - z (j + 1)) := by
        intro j hj
        have hjlt := Finset.mem_range.mp hj
        have hzd : 0 ≤ z j - z (j + 1) := by
          by_cases hj1 : j + 1 < L.length
          · simp only [z, hjlt, hj1, dite_true]
            have hle := List.pairwise_iff_getElem.mp hsort j (j + 1) hjlt hj1 (Nat.lt_succ_self j)
            linarith
          · simp only [z, hjlt, hj1, dite_true, dite_false, sub_zero]
            have hmem : L[j] ∈ P := hset ▸ List.mem_toFinset.mpr (List.getElem_mem hjlt)
            exact (Finset.mem_filter.mp hmem).2.le
        have hgap : δ ≤ aR (j + 1) - aP (j + 1) := by
          let Sj : Finset I := (Finset.range (j + 1)).image seq
          have hSj_ne : Sj.Nonempty := ⟨seq 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩⟩
          have haR_eq : aR (j + 1) = (spanRank v Sj : ℝ) := by
            simp only [aR, greedyPrefix_card]; rfl
          have haP_eq : aP (j + 1) = ∑ i ∈ Sj, p i := by
            rw [Finset.sum_image (fun a ha b hb h =>
              hinj a (lt_of_lt_of_le (Finset.mem_range.mp ha) hjlt)
                   b (lt_of_lt_of_le (Finset.mem_range.mp hb) hjlt) h)]
          rw [haR_eq, haP_eq]
          linarith [hp_hi Sj hSj_ne]
        exact mul_le_mul_of_nonneg_right hgap hzd
      have htele : ∑ j ∈ Finset.range L.length, (z j - z (j + 1)) = z 0 := by
        have h := Finset.sum_range_sub' z L.length
        rw [hzk, sub_zero] at h
        exact h
      have hsum_ge : δ * z 0 ≤ (∑ i ∈ B, y i) - (∑ i ∈ P, p i * y i) := by
        rw [hdiff, ← htele, Finset.mul_sum]
        exact Finset.sum_le_sum hstep
      have hz0_ge : (∑ i ∈ P, y i) ≤ m * z 0 := by
        have hmax : ∀ i ∈ P, y i ≤ z 0 := by
          intro i hi
          rw [← hset, List.mem_toFinset, List.mem_iff_getElem] at hi
          obtain ⟨j, hj, rfl⟩ := hi
          simp only [z, hlen_pos, dite_true]
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · exact le_rfl
          · exact List.pairwise_iff_getElem.mp hsort 0 j hlen_pos hj hjpos
        calc ∑ i ∈ P, y i ≤ ∑ _i ∈ P, z 0 := Finset.sum_le_sum hmax
          _ = (P.card : ℝ) * z 0 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ m * z 0 := by
              have hz0_nonneg : 0 ≤ z 0 := by
                simp only [z, hlen_pos, dite_true]
                have hmem : L[0] ∈ P := hset ▸ List.mem_toFinset.mpr (List.getElem_mem hlen_pos)
                exact (Finset.mem_filter.mp hmem).2.le
              have hcard_le : (P.card : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast Finset.card_le_univ P
              exact mul_le_mul_of_nonneg_right hcard_le hz0_nonneg
      have hdiv : (δ / m) * (∑ i ∈ P, y i) ≤ δ * z 0 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]
        nlinarith
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hPne]
      refine ⟨∅, (Finset.mem_filter.mp hempty_mem).2, by simp⟩
  obtain ⟨B, hBli, hBbound⟩ := hP_exists
  have hBmem : B ∈ indepSet :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ B), hBli⟩
  have hcmin_le : cmin ≤ gramDet B := Finset.inf'_le gramDet hBmem
  have hH_lb : cmin * Real.exp (∑ i ∈ B, y i) ≤ Hdet v y :=
    (mul_le_mul_of_nonneg_right hcmin_le (Real.exp_pos _).le).trans (Hdet_lower_of_indep v B hBli y)
  have hexp_bound : (∑ i : I, p i * y i) - (∑ i ∈ B, y i) ≤ -(δ / m) * ∑ i : I, |y i| := by
    rw [hPN, hPN_abs]
    linarith
  have hprod_eq : ∏ i : I, Real.exp (-(δ / m) * |y i|) = Real.exp (-(δ / m) * ∑ i : I, |y i|) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
  rw [hprod_eq, div_le_iff₀ (Hdet_pos v y)]
  calc Real.exp (∑ i, p i * y i)
      = Real.exp ((∑ i, p i * y i) - (∑ i ∈ B, y i)) * Real.exp (∑ i ∈ B, y i) := by
          rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(δ / m) * ∑ i, |y i|) * Real.exp (∑ i ∈ B, y i) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_bound) (Real.exp_pos _).le
    _ = cmin⁻¹ * Real.exp (-(δ / m) * ∑ i, |y i|) * (cmin * Real.exp (∑ i ∈ B, y i)) := by
          field_simp [hcmin_pos.ne']
    _ ≤ cmin⁻¹ * Real.exp (-(δ / m) * ∑ i, |y i|) * Hdet v y :=
          mul_le_mul_of_nonneg_left hH_lb (mul_nonneg (inv_nonneg.mpr hcmin_pos.le) (Real.exp_pos _).le)

end GreedyDecay

section IntegrabilityAndNecessity

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]

theorem integrable_exp_neg_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => Real.exp (-c * |x|)) := by
  have hpos : IntegrableOn (fun x : ℝ => Real.exp (-c * |x|)) (Set.Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp [abs_of_pos (Set.mem_Ioi.mp hx)]
  have hneg : IntegrableOn (fun x : ℝ => Real.exp (-c * |x|)) (Set.Iic 0) volume := by
    refine (integrableOn_exp_mul_Iic hc 0).congr_fun ?_ measurableSet_Iic
    intro x hx
    simp [abs_of_nonpos (Set.mem_Iic.mp hx)]
  have hunion : (Set.Iic (0 : ℝ)) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
  rw [← integrableOn_univ, ← hunion]
  exact hneg.union hpos

omit [DecidableEq I] in
theorem integrable_prod_exp_neg_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : I → ℝ => ∏ i : I, Real.exp (-c * |y i|)) := by
  have h1 := integrable_exp_neg_abs hc
  have hint_pos : 0 < ∫ x : ℝ, Real.exp (-c * |x|) :=
    integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℝ)) (by fun_prop) h1
      (fun x => (Real.exp_pos _).le) (by simp)
  have hval : (∫ y : I → ℝ, ∏ i : I, Real.exp (-c * |y i|)) =
      ∏ _i : I, ∫ x : ℝ, Real.exp (-c * |x|) :=
    integral_fintype_prod_volume_eq_prod (fun _ => fun x : ℝ => Real.exp (-c * |x|))
  have hprod_pos : 0 < ∏ _i : I, ∫ x : ℝ, Real.exp (-c * |x|) :=
    Finset.prod_pos fun _ _ => hint_pos
  exact Integrable.of_integral_ne_zero (hval.symm ▸ hprod_pos.ne')

omit [DecidableEq I] in
theorem pow_sum_abs_mul_exp_bound {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ y : I → ℝ,
      (∑ i : I, |y i|) ^ k * (∏ i : I, Real.exp (-c * |y i|)) ≤
        K * (∏ i : I, Real.exp (-(c / 2) * |y i|)) := by
  have hc2 : 0 < c / 2 := half_pos hc
  refine ⟨(k.factorial : ℝ) / (c / 2) ^ k, div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (pow_pos hc2 k), ?_⟩
  intro y
  let t : ℝ := ∑ i : I, |y i|
  have ht : 0 ≤ t := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ((c / 2) * t) ^ k / (k.factorial : ℝ) ≤ Real.exp ((c / 2) * t) :=
    Real.pow_div_factorial_le_exp ((c / 2) * t) (mul_nonneg hc2.le ht) k
  have h2 : t ^ k ≤ ((k.factorial : ℝ) / (c / 2) ^ k) * Real.exp ((c / 2) * t) := by
    rw [mul_pow] at h1
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hpow : (0 : ℝ) < (c / 2) ^ k := pow_pos hc2 k
    rw [div_le_iff₀ hfac] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hpow]
    linarith
  have hprod1 : (∏ i : I, Real.exp (-c * |y i|)) = Real.exp (-c * t) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
  have hprod2 : (∏ i : I, Real.exp (-(c / 2) * |y i|)) = Real.exp (-(c / 2) * t) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
  rw [hprod1, hprod2]
  calc t ^ k * Real.exp (-c * t)
      ≤ (((k.factorial : ℝ) / (c / 2) ^ k) * Real.exp ((c / 2) * t)) * Real.exp (-c * t) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = ((k.factorial : ℝ) / (c / 2) ^ k) * Real.exp (-(c / 2) * t) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

omit [Fintype E] [DecidableEq I] [DecidableEq E] in
theorem rankDomain_exists_margin [Nonempty I] {v : I → E → ℂ} {p : I → ℝ}
    (hp : rankDomain v p) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ i, δ ≤ p i) ∧
      (∀ S : Finset I, S.Nonempty → ∑ i ∈ S, p i + δ ≤ (spanRank v S : ℝ)) := by
  let d1 : ℝ := Finset.univ.inf' Finset.univ_nonempty p
  have hd1 : 0 < d1 := (Finset.lt_inf'_iff _).mpr fun i _ => hp.1 i
  let nonEmptySubs : Finset (Finset I) := Finset.univ.powerset.filter Finset.Nonempty
  have hne : nonEmptySubs.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Subset.refl _), Finset.univ_nonempty⟩⟩
  let d2 : ℝ := nonEmptySubs.inf' hne (fun S => (spanRank v S : ℝ) - ∑ i ∈ S, p i)
  have hd2 : 0 < d2 := by
    rw [Finset.lt_inf'_iff]
    intro S hS
    exact sub_pos.mpr (hp.2 S (Finset.mem_filter.mp hS).2)
  refine ⟨min d1 d2, lt_min hd1 hd2, ?_, ?_⟩
  · intro i
    exact (min_le_left _ _).trans (Finset.inf'_le p (mem_univ i))
  · intro S hS
    have hmem : S ∈ nonEmptySubs :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS⟩
    have hle : min d1 d2 ≤ (spanRank v S : ℝ) - ∑ i ∈ S, p i :=
      (min_le_right _ _).trans (Finset.inf'_le (fun S => (spanRank v S : ℝ) - ∑ i ∈ S, p i) hmem)
    linarith

theorem detZ_integrable_of_rankDomain [Nonempty I] (v : I → E → ℂ) {p : I → ℝ}
    (hp : rankDomain v p) :
    Integrable (fun y : I → ℝ => Real.exp (∑ i, p i * y i) / Hdet v y) := by
  obtain ⟨C, _, hC⟩ := Hdet_exponential_decay v
  obtain ⟨δ, hδ, hlo, hhi⟩ := rankDomain_exists_margin hp
  have hc : 0 < δ / (Fintype.card I : ℝ) := div_pos hδ (Nat.cast_pos.mpr Fintype.card_pos)
  refine ((integrable_prod_exp_neg_abs hc).const_mul C).mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact (Continuous.div (by fun_prop) (Hdet_continuous v) fun y => (Hdet_pos v y).ne').aestronglyMeasurable
  · rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (Hdet_pos v y).le)]
    exact hC p δ hδ hlo hhi y

theorem detZ_poly_integrable_of_rankDomain [Nonempty I] (v : I → E → ℂ) {p : I → ℝ}
    (hp : rankDomain v p) (k : ℕ) :
    Integrable (fun y : I → ℝ => (∑ i, |y i|) ^ k * (Real.exp (∑ i, p i * y i) / Hdet v y)) := by
  obtain ⟨C, hCpos, hC⟩ := Hdet_exponential_decay v
  obtain ⟨δ, hδ, hlo, hhi⟩ := rankDomain_exists_margin hp
  have hc : 0 < δ / (Fintype.card I : ℝ) := div_pos hδ (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨K, _, hK⟩ := pow_sum_abs_mul_exp_bound (I := I) hc k
  refine ((integrable_prod_exp_neg_abs (half_pos hc)).const_mul (C * K)).mono' ?_
    (Filter.Eventually.of_forall fun y => ?_)
  · exact (Continuous.mul (by fun_prop)
      (Continuous.div (by fun_prop) (Hdet_continuous v) fun y => (Hdet_pos v y).ne')).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) _)
      (div_nonneg (Real.exp_pos _).le (Hdet_pos v y).le))]
    calc (∑ i, |y i|) ^ k * (Real.exp (∑ i, p i * y i) / Hdet v y)
        ≤ (∑ i, |y i|) ^ k * (C * ∏ i, Real.exp (-(δ / (Fintype.card I : ℝ)) * |y i|)) :=
          mul_le_mul_of_nonneg_left (hC p δ hδ hlo hhi y)
            (pow_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) _)
      _ = C * ((∑ i, |y i|) ^ k * ∏ i, Real.exp (-(δ / (Fintype.card I : ℝ)) * |y i|)) := by ring
      _ ≤ C * (K * ∏ i, Real.exp (-((δ / (Fintype.card I : ℝ)) / 2) * |y i|)) :=
          mul_le_mul_of_nonneg_left (hK y) hCpos.le
      _ = (C * K) * ∏ i, Real.exp (-((δ / (Fintype.card I : ℝ)) / 2) * |y i|) := by ring

theorem detZ_pos_of_rankDomain [Nonempty I] (v : I → E → ℂ) {p : I → ℝ}
    (hp : rankDomain v p) : 0 < detZ v p := by
  unfold detZ
  exact integral_pos_of_integrable_nonneg_nonzero
    (Continuous.div (by fun_prop) (Hdet_continuous v) fun y => (Hdet_pos v y).ne')
    (detZ_integrable_of_rankDomain v hp)
    (fun y => div_nonneg (Real.exp_pos _).le (Hdet_pos v y).le)
    (x := 0) (div_pos (Real.exp_pos _) (Hdet_pos v 0)).ne'

theorem mellin_determinant_eq [Nonempty I] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {p : I → ℝ} (hp : rankDomain v p) :
    Integrable (productWeight v (fun i => -p i)) ∧
      (∏ i, Real.Gamma (p i)) * mixedMass v (fun i => -p i) = detZ v p := by
  have hlin := mellin_determinant_ennreal v hv hd p hp.1
  have hZ_int := detZ_integrable_of_rankDomain v hp
  have hZ_fin : (∫⁻ y : I → ℝ, ENNReal.ofReal (Real.exp (∑ i, p i * y i) / Hdet v y)) =
      ENNReal.ofReal (detZ v p) :=
    (ofReal_integral_eq_lintegral_ofReal hZ_int
      (Filter.Eventually.of_forall fun y => div_nonneg (Real.exp_pos _).le (Hdet_pos v y).le)).symm
  have hG_pos : 0 < ∏ i : I, Real.Gamma (p i) :=
    Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (hp.1 i)
  have hG_eq : (∏ i : I, ENNReal.ofReal (Real.Gamma (p i))) =
      ENNReal.ofReal (∏ i : I, Real.Gamma (p i)) :=
    (ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.Gamma_pos_of_pos (hp.1 i)).le).symm
  rw [hZ_fin, hG_eq] at hlin
  have hlt_top : (∫⁻ z : E → ℂ, ENNReal.ofReal (productWeight v (fun i => -p i) z)) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hG_pos).ne'] at hlin
    exact ENNReal.top_ne_ofReal hlin
  have hprod_int : Integrable (productWeight v (fun i => -p i)) := by
    refine ⟨(mixed_measurable v (fun i => -p i)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have heq : (∫⁻ z : E → ℂ, ‖productWeight v (fun i => -p i) z‖ₑ) =
        ∫⁻ z : E → ℂ, ENNReal.ofReal (productWeight v (fun i => -p i) z) := by
      refine lintegral_congr fun z => ?_
      rw [Real.enorm_eq_ofReal (mixed_nonneg v _ z)]
    rw [heq]
    exact hlt_top
  refine ⟨hprod_int, ?_⟩
  have hm_eq : (∫⁻ z : E → ℂ, ENNReal.ofReal (productWeight v (fun i => -p i) z)) =
      ENNReal.ofReal (mixedMass v (fun i => -p i)) :=
    (ofReal_integral_eq_lintegral_ofReal hprod_int
      (Filter.Eventually.of_forall fun z => mixed_nonneg v _ z)).symm
  rw [hm_eq, ← ENNReal.ofReal_mul hG_pos.le] at hlin
  exact (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg hG_pos.le (integral_nonneg fun z => mixed_nonneg v _ z))
    (detZ_pos_of_rankDomain v hp).le).mp hlin

omit [DecidableEq I] in
/-- Upper bound on `Hdet v y` on the shifted unit box `y_i ∈ [n, n+1]` (`i ∈ S`), `[-1, 0]` (`i ∉ S`). -/
theorem Hdet_upper_on_box (v : I → E → ℂ) (S : Finset I) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (y : I → ℝ),
      (∀ i ∈ S, (n : ℝ) ≤ y i ∧ y i ≤ (n : ℝ) + 1) →
      (∀ i ∉ S, -1 ≤ y i ∧ y i ≤ 0) →
      Hdet v y ≤ C * Real.exp ((n : ℝ) * (spanRank v S : ℝ)) := by
  let AS : Matrix E E ℂ := ∑ i ∈ S, Matrix.vecMulVec (v i) (star (v i))
  have hAS_psd : AS.PosSemidef := psd_sum S fun i _ => posDef_vecMulVec_psd (v i)
  have hAS_H : AS.IsHermitian := hAS_psd.isHermitian
  let U : Matrix E E ℂ := hAS_H.eigenvectorUnitary.val
  let L : E → ℝ := hAS_H.eigenvalues
  have hL_nonneg : ∀ k : E, 0 ≤ L k := hAS_psd.eigenvalues_nonneg
  have hU_left : Uᴴ * U = 1 := hAS_H.eigenvectorUnitary.property.1
  have hU_right : U * Uᴴ = 1 := hAS_H.eigenvectorUnitary.property.2
  -- Bound the number of nonzero eigenvalues of AS by `spanRank v S`
  let nzE : Finset E := Finset.univ.filter (fun k => L k ≠ 0)
  have hnz_card : nzE.card ≤ spanRank v S := by
    let ev : nzE → (E → ℂ) := fun k x => U x k.1
    have hev_eq : ∀ k : nzE, AS *ᵥ ev k = (L k.1 : ℂ) • ev k := by
      intro k
      have hspec := hAS_H.spectral_theorem
      have hcol : AS *ᵥ (fun x => U x k.1) = (L k.1 : ℂ) • (fun x => U x k.1) := by
        have hmul : AS * U = U * diagonal (fun j => (L j : ℂ)) := by
          have h1 : AS = U * diagonal (fun j => (L j : ℂ)) * Uᴴ := by
            simpa [U, L, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hspec
          rw [h1, Matrix.mul_assoc, Matrix.mul_assoc, hU_left, Matrix.mul_one]
        ext x
        have hx := congrFun (congrFun hmul x) k.1
        rw [Matrix.mul_diagonal] at hx
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hx ⊢
        rw [hx, mul_comm]
      exact hcol
    have hev_mem : ∀ k : nzE, ev k ∈ Submodule.span ℂ (v '' (S : Set I)) := by
      intro k
      have hLk : (L k.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp k.2).2
      have h1 : ev k = (L k.1 : ℂ)⁻¹ • (AS *ᵥ ev k) := by
        rw [hev_eq k, smul_smul, inv_mul_cancel₀ hLk, one_smul]
      rw [h1]
      refine Submodule.smul_mem _ _ ?_
      have hAS_mul : AS *ᵥ ev k = ∑ i ∈ S, (dotProduct (star (v i)) (ev k)) • v i := by
        ext x
        simp only [AS, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.vecMulVec_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => by ring
      rw [hAS_mul]
      exact Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    have hev_li : LinearIndependent ℂ ev := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have h0 : (Uᴴ *ᵥ (∑ j : nzE, c j • ev j)) k.1 = 0 := by rw [hc, Matrix.mulVec_zero]; rfl
      have hcomp : (Uᴴ *ᵥ (∑ j : nzE, c j • ev j)) k.1 = c k := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single k]
        · have hdiag : ∑ x : E, Uᴴ k.1 x * U x k.1 = (Uᴴ * U) k.1 k.1 := rfl
          rw [show (∑ x : E, Uᴴ k.1 x * (c k * U x k.1)) =
            c k * (∑ x : E, Uᴴ k.1 x * U x k.1) by rw [Finset.mul_sum]; refine sum_congr rfl fun _ _ => by ring]
          rw [hdiag, hU_left, Matrix.one_apply_eq, mul_one]
        · intro j _ hjk
          have hoff : ∑ x : E, Uᴴ k.1 x * U x j.1 = (Uᴴ * U) k.1 j.1 := rfl
          rw [show (∑ x : E, Uᴴ k.1 x * (c j * U x j.1)) =
            c j * (∑ x : E, Uᴴ k.1 x * U x j.1) by rw [Finset.mul_sum]; refine sum_congr rfl fun _ _ => by ring]
          rw [hoff, hU_left, Matrix.one_apply_ne (fun h => hjk (Subtype.ext h.symm)), mul_zero]
        · intro h; exact absurd (mem_univ k) h
      rw [hcomp] at h0
      exact h0
    have hsub : Submodule.span ℂ (Set.range ev) ≤ Submodule.span ℂ (v '' (S : Set I)) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hev_mem k
    calc nzE.card = Fintype.card nzE := (Fintype.card_coe nzE).symm
      _ = Module.finrank ℂ (Submodule.span ℂ (Set.range ev)) := (finrank_span_eq_card hev_li).symm
      _ ≤ spanRank v S := Submodule.finrank_mono hsub
  -- Choose C0 ≥ 1 dominating `1 + ∑_{i ∉ S} v_i v_i^*`
  let C0 : ℝ := 1 + ∑ i : I, ∑ x : E, ‖v i x‖ ^ 2
  have hC0_ge1 : 1 ≤ C0 := by
    have : 0 ≤ ∑ i : I, ∑ x : E, ‖v i x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hC0_pos : 0 < C0 := by linarith
  let C : ℝ := ∏ k : E, (C0 + Real.exp 1 * L k)
  have hC_pos : 0 < C :=
    Finset.prod_pos fun k _ => by linarith [mul_nonneg (Real.exp_pos 1).le (hL_nonneg k)]
  refine ⟨C, hC_pos, fun n y hyS hyN => ?_⟩
  let B : Matrix E E ℂ := (C0 : ℂ) • (1 : Matrix E E ℂ) + (Real.exp ((n : ℝ) + 1) : ℂ) • AS
  have hBH : (B - Hmat v y).PosSemidef := by
    have hHerm : (B - Hmat v y).IsHermitian := by
      have h1 : ((C0 : ℂ) • (1 : Matrix E E ℂ)).IsHermitian := by
        show ((C0 : ℂ) • (1 : Matrix E E ℂ))ᴴ = _
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
      have h2 : ((Real.exp ((n : ℝ) + 1) : ℂ) • AS).IsHermitian := by
        show ((Real.exp ((n : ℝ) + 1) : ℂ) • AS)ᴴ = _
        rw [Matrix.conjTranspose_smul, hAS_H.eq, Complex.star_def, Complex.conj_ofReal]
      exact (h1.add h2).sub (Hmat_posDef v y).isHermitian
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun z => ?_⟩
    -- Express the quadratic form as a real number and prove nonnegativity
    have hquad_H := Hmat_quad v y z
    have hquad_1 : dotProduct (star z) (((C0 : ℂ) • (1 : Matrix E E ℂ)) *ᵥ z) =
        ((C0 * ∑ x : E, ‖z x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        Pi.star_apply]
      rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [Complex.star_def, ← mul_assoc, mul_comm (starRingEnd ℂ (z x)) (C0 : ℂ), mul_assoc,
        mul_comm (starRingEnd ℂ (z x)) (z x), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hquad_AS : dotProduct (star z) (AS *ᵥ z) =
        ((∑ i ∈ S, ‖herm (v i) z‖ ^ 2 : ℝ) : ℂ) := by
      simp only [AS, Matrix.sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
      refine sum_congr rfl fun i _ => ?_
      have h1 : dotProduct (star z) ((Matrix.vecMulVec (v i) (star (v i))) *ᵥ z) =
          star (herm (v i) z) * herm (v i) z := by
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, herm,
          Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun x _ => sum_congr rfl fun w _ => by ring
      rw [h1, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hquad_B : dotProduct (star z) (B *ᵥ z) =
        ((C0 * (∑ x : E, ‖z x‖ ^ 2) + Real.exp ((n : ℝ) + 1) * ∑ i ∈ S, ‖herm (v i) z‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : dotProduct (star z) (B *ᵥ z) =
          dotProduct (star z) (((C0 : ℂ) • (1 : Matrix E E ℂ)) *ᵥ z) +
            (Real.exp ((n : ℝ) + 1) : ℂ) * dotProduct (star z) (AS *ᵥ z) := by
        simp only [B, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
      rw [h1, hquad_1, hquad_AS, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have hquad_H_eq : dotProduct (star z) (Hmat v y *ᵥ z) =
        ((radiusSq z + ∑ i, Real.exp (y i) * ‖herm (v i) z‖ ^ 2 : ℝ) : ℂ) := by
      have hH_im : (dotProduct (star z) (Hmat v y *ᵥ z)).im = 0 := by
        have hconj : starRingEnd ℂ (dotProduct (star z) (Hmat v y *ᵥ z)) =
            dotProduct (star z) (Hmat v y *ᵥ z) := by
          have hH := (Hmat_posDef v y).isHermitian
          calc starRingEnd ℂ (dotProduct (star z) (Hmat v y *ᵥ z))
              = star (dotProduct (star z) (Hmat v y *ᵥ z)) := rfl
            _ = ∑ x : E, ∑ w : E, star (Hmat v y x w) * star (z w) * z x := by
                  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
                    star_sum, star_mul', star_star]
                  refine sum_congr rfl fun x _ => sum_congr rfl fun w _ => by ring
            _ = ∑ w : E, ∑ x : E, star (z w) * (Hmat v y w x * z x) := by
                  rw [Finset.sum_comm]
                  refine sum_congr rfl fun w _ => sum_congr rfl fun x _ => ?_
                  have he : star (Hmat v y x w) = Hmat v y w x := by
                    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq w) x
                  rw [he]; ring
            _ = dotProduct (star z) (Hmat v y *ᵥ z) := by
                  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        exact Complex.conj_eq_iff_im.mp hconj
      refine Complex.ext ?_ ?_
      · rw [Complex.ofReal_re]; exact hquad_H
      · rw [Complex.ofReal_im]; exact hH_im
    rw [Matrix.sub_mulVec, dotProduct_sub, hquad_B, hquad_H_eq, ← Complex.ofReal_sub,
      Complex.zero_le_real]
    have hCS : ∀ i : I, ‖herm (v i) z‖ ^ 2 ≤ (∑ x : E, ‖v i x‖ ^ 2) * (∑ x : E, ‖z x‖ ^ 2) := by
      intro i
      have h1 : ‖herm (v i) z‖ ≤ ∑ x : E, ‖v i x‖ * ‖z x‖ := by
        unfold herm dotProduct
        calc ‖∑ x : E, star (v i x) * z x‖
            ≤ ∑ x : E, ‖star (v i x) * z x‖ := norm_sum_le _ _
          _ = ∑ x : E, ‖v i x‖ * ‖z x‖ := by simp
      have h2 : ‖herm (v i) z‖ ^ 2 ≤ (∑ x : E, ‖v i x‖ * ‖z x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact h2.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖v i x‖) (fun x => ‖z x‖))
    have hsum_split : (∑ i : I, Real.exp (y i) * ‖herm (v i) z‖ ^ 2) =
        (∑ i ∈ S, Real.exp (y i) * ‖herm (v i) z‖ ^ 2) +
          (∑ i ∈ Finset.univ \ S, Real.exp (y i) * ‖herm (v i) z‖ ^ 2) := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
    have hS_le : ∑ i ∈ S, Real.exp (y i) * ‖herm (v i) z‖ ^ 2 ≤
        Real.exp ((n : ℝ) + 1) * ∑ i ∈ S, ‖herm (v i) z‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hyS i hi).2) (sq_nonneg _)
    have hN_le : ∑ i ∈ Finset.univ \ S, Real.exp (y i) * ‖herm (v i) z‖ ^ 2 ≤
        (∑ i : I, ∑ x : E, ‖v i x‖ ^ 2) * (∑ x : E, ‖z x‖ ^ 2) := by
      calc ∑ i ∈ Finset.univ \ S, Real.exp (y i) * ‖herm (v i) z‖ ^ 2
          ≤ ∑ i ∈ Finset.univ \ S, 1 * ((∑ x : E, ‖v i x‖ ^ 2) * (∑ x : E, ‖z x‖ ^ 2)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
              have he1 : Real.exp (y i) ≤ 1 := Real.exp_le_one_iff.mpr (hyN i hni).2
              exact mul_le_mul he1 (hCS i) (sq_nonneg _) zero_le_one
        _ ≤ ∑ i : I, (∑ x : E, ‖v i x‖ ^ 2) * (∑ x : E, ‖z x‖ ^ 2) := by
              simp only [one_mul]
              exact Finset.sum_le_univ_sum_of_nonneg fun i =>
                mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                  (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = (∑ i : I, ∑ x : E, ‖v i x‖ ^ 2) * (∑ x : E, ‖z x‖ ^ 2) := by rw [Finset.sum_mul]
    rw [hsum_split]
    dsimp only [C0, radiusSq]
    nlinarith
  have hdet_le : Hdet v y ≤ (B.det).re := posDef_det_mono (Hmat_posDef v y) hBH
  -- Compute `(B.det).re` via eigenbasis of `AS`
  have hB_diag : B = U * diagonal (fun k : E => ((C0 + Real.exp ((n : ℝ) + 1) * L k : ℝ) : ℂ)) * Uᴴ := by
    have hAS_spec : AS = U * diagonal (fun k : E => (L k : ℂ)) * Uᴴ := by
      simpa [U, L, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hAS_H.spectral_theorem
    have h1_diag : (C0 : ℂ) • (1 : Matrix E E ℂ) = U * diagonal (fun _ : E => (C0 : ℂ)) * Uᴴ := by
      have hdiag1 : diagonal (fun _ : E => (C0 : ℂ)) = (C0 : ℂ) • (1 : Matrix E E ℂ) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [hdiag1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_right]
    dsimp only [B]
    rw [h1_diag, hAS_spec]
    have hsm : (Real.exp ((n : ℝ) + 1) : ℂ) • (U * diagonal (fun k : E => (L k : ℂ)) * Uᴴ) =
        U * ((Real.exp ((n : ℝ) + 1) : ℂ) • diagonal (fun k : E => (L k : ℂ))) * Uᴴ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    rw [hsm, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h]
  have hB_det : (B.det).re = ∏ k : E, (C0 + Real.exp ((n : ℝ) + 1) * L k) := by
    have hdet : B.det = (diagonal (fun k : E => ((C0 + Real.exp ((n : ℝ) + 1) * L k : ℝ) : ℂ))).det := by
      rw [hB_diag, Matrix.det_mul, Matrix.det_mul]
      calc U.det * (diagonal (fun k : E => ((C0 + Real.exp ((n : ℝ) + 1) * L k : ℝ) : ℂ))).det * Uᴴ.det
          = (Uᴴ.det * U.det) * (diagonal (fun k : E => ((C0 + Real.exp ((n : ℝ) + 1) * L k : ℝ) : ℂ))).det := by ring
        _ = (Uᴴ * U).det * (diagonal (fun k : E => ((C0 + Real.exp ((n : ℝ) + 1) * L k : ℝ) : ℂ))).det := by
              rw [Matrix.det_mul]
        _ = (diagonal (fun k : E => ((C0 + Real.exp ((n : ℝ) + 1) * L k : ℝ) : ℂ))).det := by
              rw [hU_left, Matrix.det_one, one_mul]
    rw [hdet, Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hprod_le : (∏ k : E, (C0 + Real.exp ((n : ℝ) + 1) * L k)) ≤
      C * Real.exp ((n : ℝ) * (spanRank v S : ℝ)) := by
    have h1 : ∀ k : E, C0 + Real.exp ((n : ℝ) + 1) * L k ≤
        (C0 + Real.exp 1 * L k) * (if k ∈ nzE then Real.exp (n : ℝ) else 1) := by
      intro k
      by_cases hk : k ∈ nzE
      · simp only [hk, ite_true]
        have he1 : (1 : ℝ) ≤ Real.exp (n : ℝ) := Real.one_le_exp (Nat.cast_nonneg n)
        have hadd : Real.exp ((n : ℝ) + 1) = Real.exp 1 * Real.exp (n : ℝ) := by
          rw [Real.exp_add, mul_comm]
        rw [hadd]
        nlinarith [mul_nonneg (Real.exp_pos 1).le (hL_nonneg k)]
      · have hLk0 : L k = 0 := by
          by_contra hne
          exact hk (Finset.mem_filter.mpr ⟨mem_univ k, hne⟩)
        simp [hk, hLk0]
    calc ∏ k : E, (C0 + Real.exp ((n : ℝ) + 1) * L k)
        ≤ ∏ k : E, ((C0 + Real.exp 1 * L k) * (if k ∈ nzE then Real.exp (n : ℝ) else 1)) :=
          Finset.prod_le_prod₀
            (fun k _ => by linarith [hC0_pos, mul_nonneg (Real.exp_pos ((n : ℝ) + 1)).le (hL_nonneg k)])
            (fun k _ => h1 k)
      _ = C * ∏ k : E, (if k ∈ nzE then Real.exp (n : ℝ) else 1) := Finset.prod_mul_distrib
      _ = C * Real.exp (n : ℝ) ^ nzE.card := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = C * Real.exp ((n : ℝ) * (nzE.card : ℝ)) := by
          rw [← Real.exp_nat_mul, mul_comm (nzE.card : ℝ) (n : ℝ)]
      _ ≤ C * Real.exp ((n : ℝ) * (spanRank v S : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_pos.le
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hnz_card) (Nat.cast_nonneg n)
  exact hdet_le.trans (hB_det ▸ hprod_le)

theorem not_integrable_of_not_rankDomain {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {p : I → ℝ} (hp_pos : ∀ i, 0 < p i) (hnot : ¬ rankDomain v p) :
    ¬ Integrable (productWeight v (fun i => -p i)) := by
  have hex : ∃ S : Finset I, S.Nonempty ∧ (spanRank v S : ℝ) ≤ ∑ i ∈ S, p i := by
    by_contra h
    push Not at h
    exact hnot ⟨hp_pos, h⟩
  obtain ⟨S, hSne, hS_ge⟩ := hex
  obtain ⟨C, hCpos, hC⟩ := Hdet_upper_on_box v S
  let box : ℕ → Set (I → ℝ) := fun n =>
    Set.univ.pi fun i => if i ∈ S then Set.Ico (n : ℝ) ((n : ℝ) + 1) else Set.Ico (-1 : ℝ) 0
  have hbox_meas : ∀ n : ℕ, MeasurableSet (box n) := fun n =>
    MeasurableSet.univ_pi fun i => by split_ifs <;> exact measurableSet_Ico
  have hbox_vol : ∀ n : ℕ, volume (box n) = 1 := by
    intro n
    change Measure.pi (fun _ : I => (volume : Measure ℝ)) (box n) = 1
    rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun i _ => ?_
    split_ifs
    · rw [Real.volume_Ico]; norm_num
    · rw [Real.volume_Ico]; norm_num
  have hbox_disj : Pairwise (Function.onFun Disjoint box) := by
    intro m n hmn
    change Disjoint (box m) (box n)
    rw [Set.disjoint_left]
    intro y hm hn
    obtain ⟨i, hiS⟩ := hSne
    have h1 := hm i (Set.mem_univ i)
    have h2 := hn i (Set.mem_univ i)
    simp only [hiS, ite_true, Set.mem_Ico] at h1 h2
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
      linarith
  let c0 : ℝ := Real.exp (-(∑ i ∈ Finset.univ \ S, p i)) / C
  have hc0_pos : 0 < c0 := div_pos (Real.exp_pos _) hCpos
  have hbox_lb : ∀ n : ℕ, ENNReal.ofReal c0 ≤
      ∫⁻ y in box n, ENNReal.ofReal (Real.exp (∑ i, p i * y i) / Hdet v y) := by
    intro n
    have hpt : ∀ y ∈ box n,
        ENNReal.ofReal c0 ≤ ENNReal.ofReal (Real.exp (∑ i, p i * y i) / Hdet v y) := by
      intro y hy
      apply ENNReal.ofReal_le_ofReal
      have hyS : ∀ i ∈ S, (n : ℝ) ≤ y i ∧ y i ≤ (n : ℝ) + 1 := fun i hi => by
        have h := hy i (Set.mem_univ i); simp only [hi, ite_true, Set.mem_Ico] at h
        exact ⟨h.1, h.2.le⟩
      have hyN : ∀ i ∉ S, -1 ≤ y i ∧ y i ≤ 0 := fun i hi => by
        have h := hy i (Set.mem_univ i); simp only [hi, ite_false, Set.mem_Ico] at h
        exact ⟨h.1, h.2.le⟩
      have hH := hC n y hyS hyN
      have hsum_lb : (n : ℝ) * (spanRank v S : ℝ) - ∑ i ∈ Finset.univ \ S, p i ≤ ∑ i, p i * y i := by
        have hsplit : ∑ i : I, p i * y i =
            (∑ i ∈ S, p i * y i) + (∑ i ∈ Finset.univ \ S, p i * y i) := by
          rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
        have h1 : (n : ℝ) * ∑ i ∈ S, p i ≤ ∑ i ∈ S, p i * y i := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i hi => by nlinarith [hp_pos i, (hyS i hi).1]
        have h2 : -(∑ i ∈ Finset.univ \ S, p i) ≤ ∑ i ∈ Finset.univ \ S, p i * y i := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_le_sum fun i hi => by
            nlinarith [hp_pos i, (hyN i (Finset.mem_sdiff.mp hi).2).1]
        have h3 : (n : ℝ) * (spanRank v S : ℝ) ≤ (n : ℝ) * ∑ i ∈ S, p i :=
          mul_le_mul_of_nonneg_left hS_ge (Nat.cast_nonneg n)
        linarith
      rw [le_div_iff₀ (Hdet_pos v y)]
      calc c0 * Hdet v y
          ≤ c0 * (C * Real.exp ((n : ℝ) * (spanRank v S : ℝ))) :=
            mul_le_mul_of_nonneg_left hH hc0_pos.le
        _ = Real.exp ((n : ℝ) * (spanRank v S : ℝ) - ∑ i ∈ Finset.univ \ S, p i) := by
            dsimp only [c0]
            rw [Real.exp_sub, Real.exp_neg]
            field_simp [hCpos.ne']
        _ ≤ Real.exp (∑ i, p i * y i) := Real.exp_le_exp.mpr hsum_lb
    calc ENNReal.ofReal c0
        = ∫⁻ _y in box n, ENNReal.ofReal c0 := by rw [setLIntegral_const, hbox_vol n, mul_one]
      _ ≤ ∫⁻ y in box n, ENNReal.ofReal (Real.exp (∑ i, p i * y i) / Hdet v y) :=
          setLIntegral_mono' (hbox_meas n) hpt
  have htop_rhs : (∫⁻ y : I → ℝ, ENNReal.ofReal (Real.exp (∑ i, p i * y i) / Hdet v y)) = ⊤ := by
    rw [eq_top_iff]
    calc ⊤ = ∑' _n : ℕ, ENNReal.ofReal c0 :=
            (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr hc0_pos).ne').symm
      _ ≤ ∑' n : ℕ, ∫⁻ y in box n, ENNReal.ofReal (Real.exp (∑ i, p i * y i) / Hdet v y) :=
            ENNReal.tsum_le_tsum hbox_lb
      _ = ∫⁻ y in ⋃ n : ℕ, box n, ENNReal.ofReal (Real.exp (∑ i, p i * y i) / Hdet v y) :=
            (lintegral_iUnion hbox_meas hbox_disj _).symm
      _ ≤ ∫⁻ y : I → ℝ, ENNReal.ofReal (Real.exp (∑ i, p i * y i) / Hdet v y) :=
            setLIntegral_le_lintegral _ _
  have hlin := mellin_determinant_ennreal v hv hd p hp_pos
  rw [htop_rhs] at hlin
  intro hint
  have hfin : (∫⁻ z : E → ℂ, ENNReal.ofReal (productWeight v (fun i => -p i) z)) < ⊤ := by
    have heq : (∫⁻ z : E → ℂ, ENNReal.ofReal (productWeight v (fun i => -p i) z)) =
        ∫⁻ z : E → ℂ, ‖productWeight v (fun i => -p i) z‖ₑ :=
      lintegral_congr fun z => (Real.enorm_eq_ofReal (mixed_nonneg v _ z)).symm
    rw [heq]
    exact hint.2
  have hG_ne_top : (∏ i : I, ENNReal.ofReal (Real.Gamma (p i))) ≠ ⊤ :=
    ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
  have hmul_ne_top : (∏ i : I, ENNReal.ofReal (Real.Gamma (p i))) *
      (∫⁻ z : E → ℂ, ENNReal.ofReal (productWeight v (fun i => -p i) z)) ≠ ⊤ :=
    ENNReal.mul_ne_top hG_ne_top hfin.ne
  exact hmul_ne_top hlin

/-- Exact open integrability interval on a fixed positive ray: `t > -tStar v α`. -/
theorem ray_integrable_iff [Nonempty I] {M : Matrix I I ℂ} (v : I → E → ℂ)
    (hv : ∀ i j, M i j = ∑ x, star (v i x) * v j x) (hd : PositiveDiag M)
    {α : I → ℝ} (hα : ∀ i, 0 < α i) (t : ℝ) :
    Integrable (productWeight v (fun i => t * α i)) ↔ -tStar v α < t := by
  by_cases ht : 0 ≤ t
  · constructor
    · intro _
      linarith [tStar_pos v hv hd hα]
    · intro _
      exact product_integrable v hv hd (fun i => t * α i) (fun i => mul_nonneg ht (hα i).le)
  · have htneg : t < 0 := not_le.mp ht
    let p : I → ℝ := fun i => (-t) * α i
    have hpeq : (fun i => t * α i) = (fun i => -p i) := by
      ext i; simp [p]
    rw [hpeq, ← rankDomain_ray_iff v hα htneg]
    constructor
    · intro hint
      by_contra hnot
      exact not_integrable_of_not_rankDomain v hv hd (fun i => mul_pos (neg_pos.mpr htneg) (hα i)) hnot hint
    · intro hdom
      exact (mellin_determinant_eq v hv hd hdom).1

end IntegrabilityAndNecessity

end PateAllOrders.Fock

end
