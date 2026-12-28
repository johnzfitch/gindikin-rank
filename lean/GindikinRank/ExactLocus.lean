/-
"The Barnes--Gindikin Symbol at Fractional Rank", Theorem 10.12, first part: the exact all-degree
locus `W_∞(r, d) = R₋ ∪ [e₋, e₊] ∪ R₊`.

For `s > rD` the criterion of Theorem 10.11 becomes a comparison of rows: a cell with root in
`(rD, s)` lies below and to the right of a cell with root `s` as soon as it is weakly below it,
and of a cell with root `rD` as soon as it is weakly to its right. The case `s < rD` is obtained
from the case `s > rD` by conjugation (Theorem 11.1).
-/
import GindikinRank.Rectangles
import GindikinRank.Duality
import GindikinRank.Content
import Mathlib.Data.EReal.Basic

namespace GindikinRank

open Finset

variable {r D s : ℝ} {N : ℕ} {c c' c₀ c₁ : ℕ × ℕ}

/-! ### The sets `A`, `B`, `R₊`, `R₋` and the numbers `e₊`, `e₋` -/

/-- The set `A`: the cells with root above `x = rD`. If `x` is itself a root, only those in a
column before every cell with root `x` are kept; these are the cells with `j < j₀` for the least
cell `(i₀, j₀)` with root `x` (`mem_cellsA_iff_of_isLeast`). -/
def cellsA (r D : ℝ) : Set (ℕ × ℕ) := {c | r * D < root D c ∧ ∀ c₀, root D c₀ = r * D → c.2 < c₀.2}

/-- The set `B`: the cells with root below `x = rD`. If `x` is itself a root, only those in a row
before every cell with root `x` are kept (`mem_cellsB_iff_of_isLeast`). -/
def cellsB (r D : ℝ) : Set (ℕ × ℕ) := {c | root D c < r * D ∧ ∀ c₀, root D c₀ = r * D → c.1 < c₀.1}

/-- `e₊`, the infimum of the roots of `A`, equal to `∞` if `A` is empty. -/
noncomputable def ePlus (r D : ℝ) : EReal := ⨅ c ∈ cellsA r D, (root D c : EReal)

/-- `e₋`, the supremum of the roots of `B`, equal to `-∞` if `B` is empty. -/
noncomputable def eMinus (r D : ℝ) : EReal := ⨆ c ∈ cellsB r D, (root D c : EReal)

/-- `R₊`: the roots of those cells of `A` for which no cell of `A` in an earlier row has a smaller
root. -/
def recPlus (r D : ℝ) : Set ℝ :=
  {s | ∃ c ∈ cellsA r D, root D c = s ∧ ∀ c' ∈ cellsA r D, c'.1 < c.1 → ¬ root D c' < root D c}

/-- `R₋`: the roots of those cells of `B` for which no cell of `B` in an earlier column has a
larger root. -/
def recMinus (r D : ℝ) : Set ℝ :=
  {s | ∃ c ∈ cellsB r D, root D c = s ∧ ∀ c' ∈ cellsB r D, c'.2 < c.2 → ¬ root D c < root D c'}

/-- The paper's definition of `A` through the least cell `c₀` with root `rD`. -/
lemma mem_cellsA_iff_of_isLeast (h : IsLeast {c | root D c = r * D} c₀) :
    c ∈ cellsA r D ↔ r * D < root D c ∧ c.2 < c₀.2 :=
  and_congr_right fun _ => ⟨fun h1 => h1 c₀ h.1, fun h1 _ h2 => h1.trans_le (h.2 h2).2⟩

/-- The paper's definition of `B` through the least cell `c₀` with root `rD`. -/
lemma mem_cellsB_iff_of_isLeast (h : IsLeast {c | root D c = r * D} c₀) :
    c ∈ cellsB r D ↔ root D c < r * D ∧ c.1 < c₀.1 :=
  and_congr_right fun _ => ⟨fun h1 => h1 c₀ h.1, fun h1 _ h2 => h1.trans_le (h.2 h2).1⟩

/-- If `rD` is not a root, `A` is the set of all cells with root above `rD`. -/
lemma mem_cellsA_iff_of_notMem (h : r * D ∉ contentSet D) : c ∈ cellsA r D ↔ r * D < root D c :=
  and_iff_left fun c₀ h0 => (h ⟨c₀, h0⟩).elim

/-- If `rD` is not a root, `B` is the set of all cells with root below `rD`. -/
lemma mem_cellsB_iff_of_notMem (h : r * D ∉ contentSet D) : c ∈ cellsB r D ↔ root D c < r * D :=
  and_iff_left fun c₀ h0 => (h ⟨c₀, h0⟩).elim

/-- `A` consists of the cells with root above `rD` that dominate no cell with root `rD`. -/
lemma mem_cellsA_iff (hD : 0 < D) :
    c ∈ cellsA r D ↔ r * D < root D c ∧ ∀ c₀ ≤ c, root D c₀ ≠ r * D := by
  refine and_congr_right fun h => ⟨fun h1 c₀ h2 h3 => ?_, fun h1 c₀ h3 => ?_⟩
  · exact (h1 c₀ h3).not_ge h2.2
  · exact not_le.1 fun h4 => h1 c₀ ((le_iff_snd hD (h3.trans_le h.le)).2 h4) h3

lemma cellsA_of_le (hD : 0 < D) (hc : c ∈ cellsA r D) (h : c' ≤ c) (h1 : r * D < root D c') :
    c' ∈ cellsA r D :=
  (mem_cellsA_iff hD).2 ⟨h1, fun c₀ h2 => ((mem_cellsA_iff hD).1 hc).2 c₀ (h2.trans h)⟩

lemma le_ePlus_iff : (s : EReal) ≤ ePlus r D ↔ ∀ c ∈ cellsA r D, s ≤ root D c := by
  simp only [ePlus, le_iInf_iff, EReal.coe_le_coe_iff]

lemma eMinus_le_iff : eMinus r D ≤ (s : EReal) ↔ ∀ c ∈ cellsB r D, root D c ≤ s := by
  simp only [eMinus, iSup_le_iff, EReal.coe_le_coe_iff]

/-- `x ≤ e₊`. -/
lemma le_ePlus (r D : ℝ) : ((r * D : ℝ) : EReal) ≤ ePlus r D := le_ePlus_iff.2 fun _ hc => hc.1.le

/-- `e₋ ≤ x`. -/
lemma eMinus_le (r D : ℝ) : eMinus r D ≤ ((r * D : ℝ) : EReal) :=
  eMinus_le_iff.2 fun _ hc => hc.1.le

lemma lt_of_mem_recPlus (h : s ∈ recPlus r D) : r * D < s := by
  obtain ⟨c, hc, rfl, -⟩ := h; exact hc.1

lemma lt_of_mem_recMinus (h : s ∈ recMinus r D) : s < r * D := by
  obtain ⟨c, hc, rfl, -⟩ := h; exact hc.1

/-! ### The locus above `rD` -/

/-- The criterion of Theorem 10.11 above `rD`, for the cells satisfying `P`. -/
lemma criterion_gt (hD : 0 < D) (hs : r * D < s) (P : ℕ × ℕ → Prop) :
    (∀ c, P c → root D c ∈ Set.uIoo (r * D) s → ∃ c₀ ≤ c, root D c₀ = r * D ∨ root D c₀ = s) ↔
      ∀ c ∈ cellsA r D, P c → root D c < s → ∃ c₁, root D c₁ = s ∧ c₁.1 ≤ c.1 := by
  rw [Set.uIoo_of_lt hs]
  refine ⟨fun h c hc hP hcs => ?_, fun h c hP hc => ?_⟩
  · obtain ⟨c₀, h1, h2⟩ := h c hP ⟨hc.1, hcs⟩
    exact ⟨c₀, h2.resolve_left (((mem_cellsA_iff hD).1 hc).2 c₀ h1), h1.1⟩
  · by_cases hA : c ∈ cellsA r D
    · obtain ⟨c₁, h1, h2⟩ := h c hA hP hc.2
      exact ⟨c₁, (le_iff_fst hD (hc.2.le.trans h1.ge)).2 h2, .inr h1⟩
    · rw [mem_cellsA_iff hD, not_and] at hA
      have := hA hc.1
      push Not at this
      obtain ⟨c₀, h1, h2⟩ := this
      exact ⟨c₀, h1, .inl h2⟩

lemma mem_locus_gt (hD : 0 < D) (hs : r * D < s) : s ∈ locus r D N ↔
    ∀ c ∈ cellsA r D, area c ≤ N → root D c < s → ∃ c₁, root D c₁ = s ∧ c₁.1 ≤ c.1 :=
  (mem_locus_iff hD).trans (criterion_gt hD hs _)

lemma mem_locusInf_gt (hD : 0 < D) (hs : r * D < s) : s ∈ locusInf r D ↔
    ∀ c ∈ cellsA r D, root D c < s → ∃ c₁, root D c₁ = s ∧ c₁.1 ≤ c.1 := by
  have h := criterion_gt hD hs fun _ => True
  simp only [true_imp_iff] at h
  exact (mem_locusInf_iff hD).trans h

/-- The locus above `rD`: `s ≤ e₊` or `s ∈ R₊`. -/
lemma mem_locusInf_iff_of_gt (hD : 0 < D) (hs : r * D < s) :
    s ∈ locusInf r D ↔ (∀ c ∈ cellsA r D, s ≤ root D c) ∨ s ∈ recPlus r D := by
  rw [mem_locusInf_gt hD hs]
  refine ⟨fun h => or_iff_not_imp_left.2 fun hn => ?_, ?_⟩
  · push Not at hn
    obtain ⟨c, hc, hcs⟩ := hn
    obtain ⟨c₂, h2, h3⟩ := h c hc hcs
    obtain ⟨c₁, h4, h5⟩ := exists_min_fst ⟨c₂, h2⟩
    have hA : c₁ ∈ cellsA r D := cellsA_of_le hD hc
      ((le_iff_fst hD (hcs.le.trans h4.ge)).2 ((h5 c₂ h2).trans h3)) (h4 ▸ hs)
    refine ⟨c₁, hA, h4, fun c' hc' hlt hr => ?_⟩
    obtain ⟨c₃, h6, h7⟩ := h c' hc' (h4 ▸ hr)
    exact ((h5 c₃ h6).trans h7).not_gt hlt
  · rintro (h | ⟨c₁, -, h1, h2⟩) c hc hcs
    · exact absurd hcs (h c hc).not_gt
    · exact ⟨c₁, h1, not_lt.1 fun h3 => h2 c hc h3 (h1.symm ▸ hcs)⟩

/-! ### Conjugation exchanges `A` and `B` -/

lemma root_swap_lt (hD : 0 < D) : root (1 / D) c'.swap < root (1 / D) c.swap ↔
    root D c < root D c' := by
  rw [root_swap hD, root_swap hD, div_lt_div_iff_of_pos_right hD, neg_lt_neg_iff]

lemma root_swap_eq (hD : 0 < D) {y : ℝ} : root (1 / D) c.swap = -y / D ↔ root D c = y := by
  rw [root_swap hD, div_left_inj' hD.ne', neg_inj]

lemma swap_mem_cellsA (hD : 0 < D) :
    c.swap ∈ cellsA (-(r * D)) (1 / D) ↔ c ∈ cellsB r D := by
  simp only [cellsA, cellsB, Set.mem_ofPred_eq, dual_point, Prod.snd_swap]
  rw [root_swap hD, div_lt_div_iff_of_pos_right hD, neg_lt_neg_iff]
  refine and_congr_right fun _ => ⟨fun h c₀ h0 => ?_, fun h c₀ h0 => ?_⟩
  · exact h c₀.swap ((root_swap_eq hD).2 h0)
  · rw [← Prod.swap_swap c₀, root_swap_eq hD] at h0
    exact h _ h0

lemma mem_recMinus_iff (hD : 0 < D) :
    s ∈ recMinus r D ↔ -s / D ∈ recPlus (-(r * D)) (1 / D) := by
  constructor
  · rintro ⟨c, hc, rfl, h⟩
    refine ⟨c.swap, (swap_mem_cellsA hD).2 hc, root_swap hD c, fun c' hc' h1 h2 => ?_⟩
    rw [← Prod.swap_swap c'] at hc' h2
    exact h c'.swap ((swap_mem_cellsA hD).1 hc') h1 ((root_swap_lt hD).1 h2)
  · rintro ⟨c, hc, h0, h⟩
    rw [← Prod.swap_swap c] at hc h0 h
    refine ⟨c.swap, (swap_mem_cellsA hD).1 hc, (root_swap_eq hD).1 h0, fun c' hc' h1 h2 => ?_⟩
    exact h c'.swap ((swap_mem_cellsA hD).2 hc') h1 ((root_swap_lt hD).2 h2)

lemma forall_cellsA_dual (hD : 0 < D) :
    (∀ c ∈ cellsA (-(r * D)) (1 / D), -s / D ≤ root (1 / D) c) ↔
      ∀ c ∈ cellsB r D, root D c ≤ s := by
  constructor
  · intro h c hc
    have := h c.swap ((swap_mem_cellsA hD).2 hc)
    rwa [root_swap hD, div_le_div_iff_of_pos_right hD, neg_le_neg_iff] at this
  · intro h c hc
    rw [← Prod.swap_swap c] at hc ⊢
    rw [root_swap hD, div_le_div_iff_of_pos_right hD, neg_le_neg_iff]
    exact h _ ((swap_mem_cellsA hD).1 hc)

lemma dual_lt (hD : 0 < D) : -(r * D) * (1 / D) < -s / D ↔ s < r * D := by
  rw [dual_point, div_lt_div_iff_of_pos_right hD, neg_lt_neg_iff]

/-- The locus below `rD`: `e₋ ≤ s` or `s ∈ R₋`. -/
lemma mem_locusInf_iff_of_lt (hD : 0 < D) (hs : s < r * D) :
    s ∈ locusInf r D ↔ (∀ c ∈ cellsB r D, root D c ≤ s) ∨ s ∈ recMinus r D := by
  rw [← mem_locusInf_transpose hD, mem_locusInf_iff_of_gt (one_div_pos.2 hD) ((dual_lt hD).2 hs),
    forall_cellsA_dual hD, mem_recMinus_iff hD]

/-- The balanced point `s = rD` lies in every locus, eq. (72). -/
theorem balanced_mem (hD : 0 < D) (r : ℝ) : r * D ∈ locusInf r D := fun μ => by
  rw [pivot]
  exact div_nonneg (mul_self_nonneg _) (pivot_den_pos hD μ).le

/-- Theorem 10.12, the exact all-degree locus: `W_∞(r, d) = R₋ ∪ {s : e₋ ≤ s ≤ e₊} ∪ R₊`. The
paper assumes `r ≠ 0`; the formula also holds at `r = 0`, where `A` and `B` are empty. -/
theorem locusInf_eq (hD : 0 < D) (r : ℝ) : locusInf r D =
    recMinus r D ∪ {s : ℝ | eMinus r D ≤ s ∧ (s : EReal) ≤ ePlus r D} ∪ recPlus r D := by
  ext s
  simp only [Set.mem_union, Set.mem_ofPred_eq, le_ePlus_iff, eMinus_le_iff]
  rcases lt_trichotomy s (r * D) with h | rfl | h
  · have h1 : ∀ c ∈ cellsA r D, s ≤ root D c := fun c hc => (h.trans hc.1).le
    have h2 : s ∉ recPlus r D := fun h2 => (lt_of_mem_recPlus h2).not_gt h
    rw [mem_locusInf_iff_of_lt hD h]; tauto
  · have h1 : ∀ c ∈ cellsA r D, r * D ≤ root D c := fun c hc => hc.1.le
    have h2 : ∀ c ∈ cellsB r D, root D c ≤ r * D := fun c hc => hc.1.le
    exact iff_of_true (balanced_mem hD r) (.inl (.inr ⟨h2, h1⟩))
  · have h1 : ∀ c ∈ cellsB r D, root D c ≤ s := fun c hc => (hc.1.trans h).le
    have h2 : s ∉ recMinus r D := fun h2 => (lt_of_mem_recMinus h2).not_gt h
    rw [mem_locusInf_iff_of_gt hD h]; tauto

end GindikinRank
