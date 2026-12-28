/-
"The Barnes--Gindikin Symbol at Fractional Rank", Theorem 10.11: the sign conditions of the
rectangles decide every locus.

A cell contributes a negative factor to a pivot exactly when its root lies strictly between `rD`
and `s`. A cell with such a root is harmless if and only if some cell weakly above and to its
left has root `rD` or `s`, since then every diagram containing it has pivot zero.
-/
import GindikinRank.Cells
import Mathlib.Data.Finset.Lattice.Fold

namespace GindikinRank

open Finset

variable {r D s : ℝ} {N : ℕ} {μ : YoungDiagram} {c c' c₀ c₁ : ℕ × ℕ}

/-- If the corner of a rectangle contributes a negative factor and every other cell a positive one,
the pivot of the rectangle is negative. -/
lemma pivot_rect_neg (hD : 0 < D) (hc : root D c ∈ Set.uIoo (r * D) s)
    (h : ∀ x ≤ c, x ≠ c → 0 < (r * D - root D x) * (s - root D x)) :
    pivot r D (rect c) s < 0 := by
  rw [pivot_neg_iff hD, ← mul_prod_erase _ _ (YoungDiagram.mem_cells _ |>.2 (mem_rect.2 le_rfl))]
  refine mul_neg_of_neg_of_pos (mul_neg_iff_mem_uIoo.2 hc) (prod_pos fun x hx => ?_)
  rw [mem_erase, YoungDiagram.mem_cells, mem_rect] at hx
  exact h x hx.2 hx.1

/-- If no cell weakly above and to the left of `c` has root `rD` or `s`, and the root of `c` lies
strictly between them, then some rectangle inside that of `c` has a negative pivot. -/
lemma exists_rect_neg (hD : 0 < D) (hc : root D c ∈ Set.uIoo (r * D) s)
    (h : ∀ c₀ ≤ c, ¬ (root D c₀ = r * D ∨ root D c₀ = s)) :
    ∃ c₁ ≤ c, pivot r D (rect c₁) s < 0 := by
  classical
  obtain ⟨c₁, h1, h2⟩ := ((Finset.Iic c).filter
    fun x => root D x ∈ Set.uIoo (r * D) s).exists_minimal ⟨c, by simpa using hc⟩
  rw [mem_filter, mem_Iic] at h1
  refine ⟨c₁, h1.1, pivot_rect_neg hD h1.2 fun x hx hne => ?_⟩
  have hxc := hx.trans h1.1
  have h3 := h x hxc
  rw [not_or] at h3
  refine lt_of_le_of_ne (not_lt.1 fun hn => ?_) (Ne.symm ?_)
  · have h4 : x ∈ (Finset.Iic c).filter fun x => root D x ∈ Set.uIoo (r * D) s :=
      mem_filter.2 ⟨mem_Iic.2 hxc, mul_neg_iff_mem_uIoo.1 hn⟩
    exact hne (le_antisymm hx (h2 h4 hx))
  · exact mul_ne_zero (sub_ne_zero.2 (Ne.symm h3.1)) (sub_ne_zero.2 (Ne.symm h3.2))

/-- A diagram has a nonnegative pivot if each of its cells with root strictly between `rD` and `s`
lies weakly below and to the right of a cell with root `rD` or `s`. -/
lemma pivot_nonneg_of (hD : 0 < D) (h : ∀ c ∈ μ, root D c ∈ Set.uIoo (r * D) s →
    ∃ c₀ ≤ c, root D c₀ = r * D ∨ root D c₀ = s) : 0 ≤ pivot r D μ s := by
  by_contra hn
  have h0 : pivot r D μ s ≠ 0 := fun h0 => hn h0.ge
  rw [ne_eq, pivot_eq_zero_iff hD] at h0
  rw [pivot_nonneg_iff hD] at hn
  refine hn (prod_nonneg fun c hc => not_lt.1 fun hlt => h0 ?_)
  obtain ⟨c₀, h1, h2⟩ := h c hc (mul_neg_iff_mem_uIoo.1 hlt)
  exact ⟨c₀, mem_of_le hc h1, h2⟩

/-- Theorem 10.11, first statement: `s` lies in `W_N(r, d)` if and only if every cell `(i, j)`
with `ij ≤ N`, whose root lies strictly between `rD` and `s`, satisfies `(i, j) ≥ c₀` for some
cell `c₀` with root `rD` or `s`. -/
theorem mem_locus_iff (hD : 0 < D) :
    s ∈ locus r D N ↔ ∀ c, area c ≤ N → root D c ∈ Set.uIoo (r * D) s →
      ∃ c₀ ≤ c, root D c₀ = r * D ∨ root D c₀ = s := by
  refine ⟨fun hs c hN hc => ?_, fun h μ hμ => ?_⟩
  · by_contra! hn
    obtain ⟨c₁, h1, h2⟩ := exists_rect_neg hD hc fun c₀ h0 => not_or.2 (hn c₀ h0)
    exact h2.not_ge (hs _ (by rw [card_rect]; exact (area_mono h1).trans hN))
  · exact pivot_nonneg_of hD fun c hc => h c ((area_le_card hc).trans hμ)

/-- Theorem 10.11, second statement: `W_N(r, d)` is cut out by the rectangles `(j^i)` with
`ij ≤ N`. -/
theorem locus_eq_iInter_rect (hD : 0 < D) :
    locus r D N = ⋂ c : {c : ℕ × ℕ // area c ≤ N}, {s | 0 ≤ pivot r D (rect c.1) s} := by
  ext s
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
  refine ⟨fun hs c hc => hs _ (by rwa [card_rect]), fun h => (mem_locus_iff hD).2 fun c hN hc => ?_⟩
  by_contra! hn
  obtain ⟨c₁, h1, h2⟩ := exists_rect_neg hD hc fun c₀ h0 => not_or.2 (hn c₀ h0)
  exact h2.not_ge (h c₁ ((area_mono h1).trans hN))

/-- Theorem 10.11 for `W_∞(r, d)`, first statement. -/
theorem mem_locusInf_iff (hD : 0 < D) :
    s ∈ locusInf r D ↔ ∀ c, root D c ∈ Set.uIoo (r * D) s →
      ∃ c₀ ≤ c, root D c₀ = r * D ∨ root D c₀ = s := by
  refine ⟨fun hs c hc => ?_, fun h μ => pivot_nonneg_of hD fun c _ => h c⟩
  exact (mem_locus_iff hD).1 (locusInf_subset r D (area c) hs) c le_rfl hc

/-- Theorem 10.11 for `W_∞(r, d)`, second statement. -/
theorem locusInf_eq_iInter_rect (hD : 0 < D) :
    locusInf r D = ⋂ c : ℕ × ℕ, {s | 0 ≤ pivot r D (rect c) s} := by
  ext s
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  refine ⟨fun hs c => hs _, fun h => (mem_locusInf_iff hD).2 fun c hc => ?_⟩
  by_contra! hn
  obtain ⟨c₁, -, h2⟩ := exists_rect_neg hD hc fun c₀ h0 => not_or.2 (hn c₀ h0)
  exact h2.not_ge (h c₁)

/-- A cell `c` with `c ≥ c₀` for no `c₀` of root `rD` or `s` excludes `s`. -/
lemma notMem_locus (hD : 0 < D) (hN : area c ≤ N) (hc : root D c ∈ Set.uIoo (r * D) s)
    (h : ∀ c₀ ≤ c, root D c₀ ≠ r * D ∧ root D c₀ ≠ s) : s ∉ locus r D N := by
  intro hs
  obtain ⟨c₀, h1, h2⟩ := (mem_locus_iff hD).1 hs c hN hc
  exact h2.elim (h c₀ h1).1 (h c₀ h1).2

end GindikinRank
