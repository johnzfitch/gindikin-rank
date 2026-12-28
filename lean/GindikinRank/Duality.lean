/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 11: conjugation of partitions carries
the loci at `(r, d)` to the loci at `(-rD, 4/d)`, with `s ↦ -s/D` (Theorem 11.1), and the case of
rank zero (Proposition 11.2). In terms of the step `D = d/2`, the dual step is `1/D`.
-/
import GindikinRank.Cells

namespace GindikinRank

open Finset

variable {r D s : ℝ} {N : ℕ} {μ : YoungDiagram} {c c' : ℕ × ℕ}

/-! ### Conjugation (Theorem 11.1) -/

lemma root_swap (hD : 0 < D) (c : ℕ × ℕ) : root (1 / D) c.swap = -(root D c) / D := by
  simp only [root, Prod.fst_swap, Prod.snd_swap]
  field_simp
  ring

/-- Theorem 11.1, eq. (112): `F_{λ',1/D}(-y/D) = (-1/D)^{|λ|} F_{λ,D}(y)`. -/
theorem cellPoly_transpose (hD : 0 < D) (μ : YoungDiagram) (y : ℝ) :
    cellPoly (1 / D) μ.transpose (-y / D) = (-1 / D) ^ μ.card * cellPoly D μ y := by
  rw [cellPoly, cellPoly, YoungDiagram.card, ← prod_const, ← prod_mul_distrib]
  refine prod_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
  · intro c hc; simpa using hc
  · intro c hc; simpa using hc
  · intro c _; simp
  · intro c _; simp
  · intro c _
    conv_lhs => rw [← Prod.swap_swap c, root_swap hD]
    field_simp
    ring

/-- The parameters `(r, D) ↦ (-rD, 1/D)`: the point `rD` goes to `-(rD)/D`. -/
lemma dual_point (r D : ℝ) : -(r * D) * (1 / D) = -(r * D) / D := by ring

/-- Theorem 11.1, eq. (114): the dual pivot is a positive multiple of the pivot. -/
theorem pivot_transpose (hD : 0 < D) (r : ℝ) (μ : YoungDiagram) (s : ℝ) :
    pivot (-(r * D)) (1 / D) μ.transpose (-s / D) =
      hook D μ / hook (1 / D) μ.transpose * pivot r D μ s := by
  have h1 := (hook_pos hD μ).ne'
  have h2 := (hook_pos (one_div_pos.2 hD) μ.transpose).ne'
  rw [pivot, pivot, dual_point r D, cellPoly_transpose hD, cellPoly_transpose hD,
    YoungDiagram.card_transpose, one_div_pow, neg_div, neg_pow, one_div_pow]
  have h3 : ((-1 : ℝ) ^ μ.card) * (-1) ^ μ.card = 1 := by rw [← mul_pow]; simp
  field_simp
  rw [sq, h3, one_mul]

/-- The two pivots have equal signs: nonnegativity. -/
lemma pivot_transpose_nonneg_iff (hD : 0 < D) :
    0 ≤ pivot (-(r * D)) (1 / D) μ.transpose (-s / D) ↔ 0 ≤ pivot r D μ s := by
  rw [pivot_transpose hD, mul_nonneg_iff_of_pos_left
    (div_pos (hook_pos hD μ) (hook_pos (one_div_pos.2 hD) _))]

lemma mem_locus_transpose (hD : 0 < D) :
    -s / D ∈ locus (-(r * D)) (1 / D) N ↔ s ∈ locus r D N := by
  refine ⟨fun h μ hμ => ?_, fun h μ hμ => ?_⟩
  · exact (pivot_transpose_nonneg_iff hD).1 (h μ.transpose (by rwa [YoungDiagram.card_transpose]))
  · have := h μ.transpose (by rwa [YoungDiagram.card_transpose])
    rwa [← pivot_transpose_nonneg_iff hD, YoungDiagram.transpose_transpose] at this

lemma mem_locusInf_transpose (hD : 0 < D) :
    -s / D ∈ locusInf (-(r * D)) (1 / D) ↔ s ∈ locusInf r D := by
  simp only [locusInf_eq_iInter, Set.mem_iInter, mem_locus_transpose hD]

lemma image_neg_div (hD : 0 < D) {S T : Set ℝ} (h : ∀ s, -s / D ∈ S ↔ s ∈ T) :
    S = (fun s => -s / D) '' T := by
  ext y
  refine ⟨fun hy => ⟨-(y * D), (h _).1 ?_, ?_⟩, ?_⟩
  · rwa [neg_neg, mul_div_cancel_right₀ _ hD.ne']
  · simp only [neg_neg, mul_div_cancel_right₀ _ hD.ne']
  · rintro ⟨s, hs, rfl⟩; exact (h s).2 hs

/-- Theorem 11.1, eq. (113): `W_N(-rD, 4/d) = -(1/D) W_N(r, d)`. -/
theorem locus_transpose (hD : 0 < D) (r : ℝ) (N : ℕ) :
    locus (-(r * D)) (1 / D) N = (fun s => -s / D) '' locus r D N :=
  image_neg_div hD fun _ => mem_locus_transpose hD

/-- Theorem 11.1 for the all-degree locus. -/
theorem locusInf_transpose (hD : 0 < D) (r : ℝ) :
    locusInf (-(r * D)) (1 / D) = (fun s => -s / D) '' locusInf r D :=
  image_neg_div hD fun _ => mem_locusInf_transpose hD

/-- Theorem 11.1: `(r, D) ↦ (-rD, 1/D)` is an involution. -/
theorem transpose_involution (hD : 0 < D) (r : ℝ) :
    -(-(r * D) * (1 / D)) = r ∧ 1 / (1 / D) = D := by
  constructor <;> field_simp

/-! ### Rank zero (Proposition 11.2) -/

lemma zero_mem_of_ne_bot (h : μ ≠ ⊥) : ((0, 0) : ℕ × ℕ) ∈ μ := by
  by_contra h0
  refine h (YoungDiagram.ext ?_)
  rw [YoungDiagram.cells_bot, eq_empty_iff_forall_notMem]
  exact fun c hc => h0 (mem_of_le hc ⟨zero_le, zero_le⟩)

/-- Proposition 11.2: a nonempty partition contains the cell `(1, 1)`, so `F_{λ,D}(0) = 0`. -/
theorem cellPoly_zero (h : μ ≠ ⊥) : cellPoly D μ 0 = 0 :=
  cellPoly_eq_zero_iff.2 ⟨_, zero_mem_of_ne_bot h, root_zero D⟩

/-- Proposition 11.2: at rank zero every nonconstant mode is null. -/
theorem pivot_rank_zero (h : μ ≠ ⊥) (s : ℝ) : pivot 0 D μ s = 0 := by
  rw [pivot, zero_mul, cellPoly_zero h, zero_mul, zero_div]

/-- The empty partition has pivot `1`: it is the only mode that survives at rank zero. -/
theorem pivot_bot (r D s : ℝ) : pivot r D ⊥ s = 1 := by
  simp [pivot, cellPoly, hook, YoungDiagram.card]

/-- Proposition 11.2: at rank zero every real `s` lies in every locus. -/
theorem locusInf_rank_zero (D : ℝ) : locusInf 0 D = Set.univ := by
  refine Set.eq_univ_of_forall fun s μ => ?_
  rcases eq_or_ne μ ⊥ with rfl | h
  · rw [pivot_bot]; exact zero_le_one
  · rw [pivot_rank_zero h]

theorem locus_rank_zero (D : ℝ) (N : ℕ) : locus 0 D N = Set.univ :=
  Set.eq_univ_of_univ_subset (locusInf_rank_zero D ▸ locusInf_subset 0 D N)

end GindikinRank
