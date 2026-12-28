/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.4, first question: the rectangular
diagrams `(m^n)`. In `n` variables the Jack polynomial of `(m^n)` is `(x₁ ⋯ x_n)^m`, because no
partition with at most `n` rows lies below `(m^n)` in the dominance order, and its pivot is the
product over `i < n` of `(rD - iD)_m (s - iD)_m / ((i+1)D)_m`.
-/
import GindikinRank.JackPolynomials

namespace GindikinRank

open Finset MvPolynomial

variable {D : ℝ} {n m : ℕ}

/-- The diagram `(m^n)` with `n` rows of length `m`. -/
def block (n m : ℕ) : YoungDiagram where
  cells := range n ×ˢ range m
  isLowerSet := fun c c' h hc => by
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hc ⊢
    exact ⟨h.1.trans_lt hc.1, h.2.trans_lt hc.2⟩

lemma mem_block {c : ℕ × ℕ} : c ∈ block n m ↔ c.1 < n ∧ c.2 < m := by
  rw [← YoungDiagram.mem_cells, block, mem_product, mem_range, mem_range]

@[simp] lemma card_block (n m : ℕ) : (block n m).card = n * m := by
  simp [YoungDiagram.card, block]

lemma rowLen_block {i : ℕ} (hi : i < n) (m : ℕ) : (block n m).rowLen i = m := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_block]
  exact and_iff_right hi

lemma colLen_block {j : ℕ} (hj : j < m) (n : ℕ) : (block n m).colLen j = n := by
  refine eq_of_forall_lt_iff fun i => ?_
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_block]
  exact and_iff_left hj

lemma colLen_block_le (n m : ℕ) : (block n m).colLen 0 ≤ n := by
  by_contra! h
  exact absurd (mem_block.1 (YoungDiagram.mem_iff_lt_colLen.2 h)).1 (lt_irrefl n)

lemma block_zero (n : ℕ) : block n 0 = ⊥ := by
  ext c
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_block]
  simp

/-- No partition with at most `n` rows lies strictly below `(m^n)`. -/
lemma lowerSet_block (n m : ℕ) : lowerSet n (block n m) = ∅ := by
  refine eq_empty_of_forall_notMem fun ν hν => ?_
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := mem_lowerSet.1 hν
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine h4 (ext_rowLen h1 (colLen_block_le 0 m) fun i hi => absurd hi (Nat.not_lt_zero i))
  have h5 : ν.rowLen 0 ≤ m := by simpa [rowLen_block hn] using h3 1
  have h6 : ∀ i ∈ range n, ν.rowLen i ≤ m := fun i _ => (ν.rowLen_anti 0 i i.zero_le).trans h5
  have h7 : ∑ i ∈ range n, ν.rowLen i = ∑ _i ∈ range n, m := by
    rw [sum_rowLen h1, h2, card_block, sum_const, card_range, smul_eq_mul]
  have h8 := (sum_eq_sum_iff_of_le h6).1 h7
  exact h4 (ext_rowLen h1 (colLen_block_le n m) fun i hi => by
    rw [h8 i (mem_range.2 hi), rowLen_block hi])

/-- In `n` variables the Jack polynomial of `(m^n)` is `(x₁ ⋯ x_n)^m`. -/
theorem jackPoly_block (hD : 0 < D) (n m : ℕ) : jackPoly D n (block n m) = ∏ i, X i ^ m := by
  obtain ⟨c, hc⟩ := (isJack_jackPoly hD n (block n m)).triangular
  rw [hc, lowerSet_block, sum_empty, add_zero, mSym, ite_eq_left (colLen_block_le n m)]
  have h1 : expo n (block n m) = fun _ => m := funext fun i => rowLen_block i.2 m
  have h2 : orbit n (block n m) = {fun _ => m} := by
    rw [orbit, h1]
    exact eq_singleton_iff_unique_mem.2 ⟨mem_image.2 ⟨1, mem_univ _, rfl⟩, fun b hb => by
      obtain ⟨σ, -, rfl⟩ := mem_image.1 hb; rfl⟩
  rw [h2, sum_singleton]

theorem jack_block (hD : 0 < D) (n m : ℕ) (x : Fin n → ℂ) :
    jack D n (block n m) x = (∏ i, x i) ^ m := by
  rw [jack, jackPoly_block hD, map_prod, ← prod_pow]
  simp

lemma cellPoly_block (D : ℝ) (n m : ℕ) (x : ℝ) :
    cellPoly D (block n m) x = ∏ i ∈ range n, rising (x - i * D) m := by
  rw [cellPoly, block, prod_product]
  refine prod_congr rfl fun i _ => ?_
  rw [rising_eq_prod]
  exact prod_congr rfl fun j _ => by rw [root]; ring

lemma hookBO'_block (D : ℝ) (n m : ℕ) :
    hookBO' D (block n m) = ∏ i ∈ range n, rising ((i + 1) * D) m := by
  have h1 : hookBO' D (block n m) = ∏ i ∈ range n, ∏ j ∈ range m,
      (((m - 1 - j : ℕ) : ℝ) + ((n - 1 - i : ℕ) : ℝ) * D + D) := by
    have h2 : ∀ c ∈ range n ×ˢ range m, ((arm (block n m) c : ℝ) + leg (block n m) c * D + D) =
        ((m - 1 - c.2 : ℕ) : ℝ) + ((n - 1 - c.1 : ℕ) : ℝ) * D + D := fun c hc => by
      obtain ⟨h3, h4⟩ := mem_product.1 hc
      rw [arm, leg, rowLen_block (mem_range.1 h3), colLen_block (mem_range.1 h4)]
      rw [show m - (c.2 + 1) = m - 1 - c.2 by omega, show n - (c.1 + 1) = n - 1 - c.1 by omega]
    rw [hookBO', ← prod_product', ← prod_congr rfl h2]
    rfl
  rw [h1, ← prod_range_reflect]
  refine prod_congr rfl fun i hi => ?_
  rw [rising_eq_prod, ← prod_range_reflect]
  refine prod_congr rfl fun j hj => ?_
  have h3 : n - 1 - (n - 1 - i) = i := by have := mem_range.1 hi; omega
  have h4 : m - 1 - (m - 1 - j) = j := by have := mem_range.1 hj; omega
  rw [h3, h4]; ring

/-- The pivot of `(m^n)`. -/
theorem pivot_block (hD : 0 < D) (r s : ℝ) (n m : ℕ) : pivot r D (block n m) s =
    ∏ i ∈ range n, rising (r * D - i * D) m * rising (s - i * D) m / rising ((i + 1) * D) m := by
  rw [pivot, pow_mul_hook hD, hookBO'_block, cellPoly_block, cellPoly_block, ← prod_mul_distrib,
    ← prod_div_distrib]

/-- The pivot of the row `(m)` is `(rD)_m (s)_m / (D)_m`. -/
theorem pivot_row (hD : 0 < D) (r s : ℝ) (m : ℕ) :
    pivot r D (block 1 m) s = rising (r * D) m * rising s m / rising D m := by
  simp [pivot_block hD]

/-- The diagrams with at most one row. -/
lemma eq_block_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) : μ = block 1 (μ.rowLen 0) :=
  ext_rowLen h (colLen_block_le 1 _) fun i hi => by
    rw [rowLen_block hi, Nat.lt_one_iff.1 hi]

end GindikinRank
