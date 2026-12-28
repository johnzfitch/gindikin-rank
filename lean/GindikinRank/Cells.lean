/-
"The Barnes--Gindikin Symbol at Fractional Rank", Part II: cells of Young diagrams, their roots,
the pivots `π_λ(s)` of the formal Jack--Riesz pairing (Definition 8.1), and the positivity loci
`W_N`, `W_∞` (eq. (57)).

The paper numbers rows and columns from 1. Mathlib's `YoungDiagram` numbers them from 0, so the
paper's cell `(i, j)` is `(i - 1, j - 1)` here. The step is `D = d / 2 > 0`.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GindikinRank

open Finset

/-! ### Definitions -/

/-- The cell root `ξ_{ij} = (i-1)D - (j-1)`, at the 0-indexed cell `c = (i-1, j-1)`. -/
def root (D : ℝ) (c : ℕ × ℕ) : ℝ := c.1 * D - c.2

/-- The cell polynomial `F_{λ,D}(x) = ∏ (x - (i-1)D + (j-1))`, eq. (55). -/
def cellPoly (D : ℝ) (μ : YoungDiagram) (x : ℝ) : ℝ := ∏ c ∈ μ.cells, (x - root D c)

/-- The arm length `λ_i - j` of a cell. -/
def arm (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ := μ.rowLen c.1 - (c.2 + 1)

/-- The leg length `λ'_j - i` of a cell. -/
def leg (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ := μ.colLen c.2 - (c.1 + 1)

/-- The monic Jack hook product `H_λ(D)`, eq. (54). -/
noncomputable def hook (D : ℝ) (μ : YoungDiagram) : ℝ :=
  ∏ c ∈ μ.cells, ((arm μ c : ℝ) / D + leg μ c + 1)

/-- The pivot `π_λ(s)` at rank `r` and step `D = d/2`, eq. (55). -/
noncomputable def pivot (r D : ℝ) (μ : YoungDiagram) (s : ℝ) : ℝ :=
  cellPoly D μ (r * D) * cellPoly D μ s / (D ^ μ.card * hook D μ)

/-- The positivity locus `W_N(r, d)` with `d = 2D`, eq. (57). -/
def locus (r D : ℝ) (N : ℕ) : Set ℝ := {s | ∀ μ : YoungDiagram, μ.card ≤ N → 0 ≤ pivot r D μ s}

/-- The all-degree locus `W_∞(r, d)` with `d = 2D`, eq. (57). -/
def locusInf (r D : ℝ) : Set ℝ := {s | ∀ μ : YoungDiagram, 0 ≤ pivot r D μ s}

/-- The content set `Λ_D = {(i-1)D - (j-1)}`, eq. (70). -/
def contentSet (D : ℝ) : Set ℝ := Set.range (root D)

/-- The product `ij` of the paper's row and column number of a cell. -/
def area (c : ℕ × ℕ) : ℕ := (c.1 + 1) * (c.2 + 1)

/-- The rectangle `(j^i)`, all cells weakly above and to the left of the corner `c`. -/
def rect (c : ℕ × ℕ) : YoungDiagram where
  cells := Finset.Iic c
  isLowerSet := by simpa using isLowerSet_Iic c

variable {r D s : ℝ} {N : ℕ} {μ : YoungDiagram} {c c' c₀ c₁ : ℕ × ℕ}

/-- `W_∞` is the intersection of the `W_N`, as in eq. (57). -/
lemma locusInf_eq_iInter (r D : ℝ) : locusInf r D = ⋂ N, locus r D N := by
  ext s
  simp only [locusInf, locus, Set.mem_ofPred_eq, Set.mem_iInter]
  exact ⟨fun h N μ _ => h μ, fun h μ => h μ.card μ le_rfl⟩

lemma locus_anti (r D : ℝ) : Antitone (locus r D) :=
  fun _ _ h _ hs μ hμ => hs μ (hμ.trans h)

lemma locusInf_subset (r D : ℝ) (N : ℕ) : locusInf r D ⊆ locus r D N := fun _ hs μ _ => hs μ

/-! ### Roots of comparable cells -/

@[simp] lemma root_zero (D : ℝ) : root D (0, 0) = 0 := by simp [root]

@[simp] lemma root_col (D : ℝ) (p : ℕ) : root D (p, 0) = p * D := by simp [root]

lemma root_le_row (D : ℝ) (c : ℕ × ℕ) : root D c ≤ c.1 * D := by
  have : (0 : ℝ) ≤ c.2 := by positivity
  rw [root]; linarith

/-- A cell with the larger root lies below and to the right of a cell with the smaller root as
soon as it is weakly to its right. -/
lemma le_iff_snd (hD : 0 < D) (h : root D c₀ ≤ root D c) : c₀ ≤ c ↔ c₀.2 ≤ c.2 := by
  refine ⟨fun h1 => h1.2, fun h2 => ⟨?_, h2⟩⟩
  have h3 : (c₀.2 : ℝ) ≤ c.2 := by exact_mod_cast h2
  have h4 : (c₀.1 : ℝ) * D ≤ c.1 * D := by simp only [root] at h; linarith
  exact_mod_cast le_of_mul_le_mul_right h4 hD

/-- A cell with the smaller root lies below and to the right of a cell with the larger root as
soon as it is weakly below it. -/
lemma le_iff_fst (hD : 0 < D) (h : root D c ≤ root D c₁) : c₁ ≤ c ↔ c₁.1 ≤ c.1 := by
  refine ⟨fun h1 => h1.1, fun h2 => ⟨h2, ?_⟩⟩
  have h3 : (c₁.1 : ℝ) * D ≤ c.1 * D := by gcongr
  have h4 : (c₁.2 : ℝ) ≤ c.2 := by simp only [root] at h; linarith
  exact_mod_cast h4

/-- Cells with the same root are comparable. -/
lemma le_total_of_root_eq (hD : 0 < D) (h : root D c = root D c') : c ≤ c' ∨ c' ≤ c := by
  rcases le_total c.2 c'.2 with h1 | h1
  · exact .inl ((le_iff_snd hD h.le).2 h1)
  · exact .inr ((le_iff_snd hD h.ge).2 h1)

/-! ### Diagrams and rectangles -/

lemma mem_of_le (hc : c ∈ μ) (h : c' ≤ c) : c' ∈ μ := μ.isLowerSet h hc

@[simp] lemma mem_rect : c' ∈ rect c ↔ c' ≤ c := by
  rw [← YoungDiagram.mem_cells, rect, mem_Iic]

@[simp] lemma card_rect (c : ℕ × ℕ) : (rect c).card = area c := by
  have : (Finset.Iic c) = Finset.Iic c.1 ×ˢ Finset.Iic c.2 := by ext x; simp [Prod.le_def]
  simp only [YoungDiagram.card, rect, this, card_product, Nat.card_Iic, area]

lemma rect_le_iff : rect c ≤ μ ↔ c ∈ μ :=
  ⟨fun h => h (mem_rect.2 le_rfl), fun h _ hx => mem_of_le h (mem_rect.1 hx)⟩

lemma card_mono {ν : YoungDiagram} (h : μ ≤ ν) : μ.card ≤ ν.card :=
  card_le_card (YoungDiagram.cells_subset_iff.2 h)

/-- A diagram containing the cell `(i, j)` has at least `ij` cells. -/
lemma area_le_card (h : c ∈ μ) : area c ≤ μ.card :=
  card_rect c ▸ card_mono (rect_le_iff.2 h)

lemma area_mono (h : c' ≤ c) : area c' ≤ area c :=
  Nat.mul_le_mul (Nat.succ_le_succ h.1) (Nat.succ_le_succ h.2)

lemma area_pos (c : ℕ × ℕ) : 0 < area c := by rw [area]; positivity

/-! ### The sign of a pivot -/

lemma arm_eq (h : c ∈ μ) : (arm μ c : ℤ) = μ.rowLen c.1 - (c.2 + 1) := by
  have := YoungDiagram.mem_iff_lt_rowLen.1 h
  rw [arm]; omega

lemma leg_eq (h : c ∈ μ) : (leg μ c : ℤ) = μ.colLen c.2 - (c.1 + 1) := by
  have := YoungDiagram.mem_iff_lt_colLen.1 h
  rw [leg]; omega

/-- The hook product is positive, eq. (54). -/
lemma hook_pos (hD : 0 < D) (μ : YoungDiagram) : 0 < hook D μ :=
  prod_pos fun _ _ => by positivity

lemma pivot_den_pos (hD : 0 < D) (μ : YoungDiagram) : 0 < D ^ μ.card * hook D μ :=
  mul_pos (pow_pos hD _) (hook_pos hD μ)

/-- A pivot is a positive constant times a product over the cells. -/
lemma pivot_eq (r D : ℝ) (μ : YoungDiagram) (s : ℝ) : pivot r D μ s =
    (∏ c ∈ μ.cells, (r * D - root D c) * (s - root D c)) * (D ^ μ.card * hook D μ)⁻¹ := by
  rw [pivot, cellPoly, cellPoly, prod_mul_distrib, div_eq_mul_inv]

lemma pivot_nonneg_iff (hD : 0 < D) : 0 ≤ pivot r D μ s ↔
    0 ≤ ∏ c ∈ μ.cells, (r * D - root D c) * (s - root D c) := by
  rw [pivot_eq, mul_nonneg_iff_of_pos_right (inv_pos.2 (pivot_den_pos hD μ))]

lemma pivot_pos_iff (hD : 0 < D) : 0 < pivot r D μ s ↔
    0 < ∏ c ∈ μ.cells, (r * D - root D c) * (s - root D c) := by
  rw [pivot_eq, mul_pos_iff_of_pos_right (inv_pos.2 (pivot_den_pos hD μ))]

lemma pivot_neg_iff (hD : 0 < D) : pivot r D μ s < 0 ↔
    ∏ c ∈ μ.cells, (r * D - root D c) * (s - root D c) < 0 := by
  rw [← not_le, pivot_nonneg_iff hD, not_le]

lemma cellPoly_eq_zero_iff {x : ℝ} : cellPoly D μ x = 0 ↔ ∃ c ∈ μ, root D c = x := by
  simp only [cellPoly, prod_eq_zero_iff, YoungDiagram.mem_cells, sub_eq_zero, eq_comm (a := x)]

lemma pivot_eq_zero_iff_cellPoly (hD : 0 < D) :
    pivot r D μ s = 0 ↔ cellPoly D μ (r * D) = 0 ∨ cellPoly D μ s = 0 := by
  rw [pivot, div_eq_zero_iff, mul_eq_zero, or_iff_left (pivot_den_pos hD μ).ne']

/-- A pivot vanishes exactly when the diagram has a cell with root `rD` or `s`. -/
lemma pivot_eq_zero_iff (hD : 0 < D) :
    pivot r D μ s = 0 ↔ ∃ c ∈ μ, root D c = r * D ∨ root D c = s := by
  rw [pivot_eq_zero_iff_cellPoly hD, cellPoly_eq_zero_iff, cellPoly_eq_zero_iff, ← exists_or]
  exact exists_congr fun c => and_or_left.symm

/-- The two factors of a cell have opposite signs exactly when its root lies strictly between
`x` and `s`. -/
lemma mul_neg_iff_mem_uIoo {x s ξ : ℝ} : (x - ξ) * (s - ξ) < 0 ↔ ξ ∈ Set.uIoo x s := by
  rw [Set.uIoo_eq_union, mul_neg_iff]
  simp only [sub_pos, sub_neg, Set.mem_union, Set.mem_Ioo]
  tauto

lemma pivot_pos_of_forall (hD : 0 < D) (h : ∀ c ∈ μ, root D c ∉ Set.uIoo (r * D) s)
    (h1 : ∀ c ∈ μ, root D c ≠ r * D) (h2 : ∀ c ∈ μ, root D c ≠ s) : 0 < pivot r D μ s := by
  rw [pivot_pos_iff hD]
  refine prod_pos fun c hc => lt_of_le_of_ne ?_ (Ne.symm ?_)
  · exact not_lt.1 fun hn => h c hc (mul_neg_iff_mem_uIoo.1 hn)
  · exact mul_ne_zero (sub_ne_zero.2 (h1 c hc).symm) (sub_ne_zero.2 (h2 c hc).symm)

end GindikinRank
