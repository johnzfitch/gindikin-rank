/-
"The Barnes--Gindikin Symbol at Fractional Rank", eq. (55) and Section 12.4, the second question:
the pivot `π_λ(s)` at rank `r` is symmetric in the two numbers `rD` and `s`, with `D = d/2`.

So the pivots at a retained point `s = jD` (Proposition 9.3) are those of the integral rank `j` at
the spectral value `rD`. By a known integral of Kadell, which is not proved here, these are the
moments of the Jack polynomials for the Laguerre ensemble of `j` points, with the density
`∏ x_i^{(r-j+1)D-1} e^{-x_i} ∏_{i<k} |x_i - x_k|^{2D}` up to a constant. This suggests the answer to
the second question of Section 12.4. That the measure `M_{r,jD}` of Theorem 12.3 is the one that
comes from this density needs the theorem itself, with the uniqueness of the measure, and is not
proved here.
-/
import GindikinRank.Pairing

namespace GindikinRank

variable {D : ℝ}

/-- The pivot is symmetric in `rD` and `s`: `π_λ(s)` at rank `r` is `π_λ(rD)` at rank `s/D`. -/
theorem pivot_symm (hD : 0 < D) (r s : ℝ) (μ : YoungDiagram) :
    pivot r D μ s = pivot (s / D) D μ (r * D) := by
  rw [pivot, pivot, div_mul_cancel₀ _ hD.ne', mul_comm (cellPoly D μ s)]

/-- At `s = jD` the pivots of the rank `r` are those of the rank `j` at the spectral value `rD`.
For an integer `j ≥ 1` with `r > j - 1` this is a retained point of Proposition 9.3, and `j` is the
rank of a classical case. -/
theorem pivot_symm_grid (r j D : ℝ) (μ : YoungDiagram) :
    pivot r D μ (j * D) = pivot j D μ (r * D) := by
  rw [pivot, pivot, mul_comm (cellPoly D μ (j * D))]

/-- The symmetry for the loci: `s ∈ W_∞(r, d)` if and only if `rD ∈ W_∞(s/D, d)`. -/
theorem mem_locusInf_symm (hD : 0 < D) (r s : ℝ) :
    s ∈ locusInf r D ↔ r * D ∈ locusInf (s / D) D :=
  forall_congr' fun μ => by rw [← pivot_symm hD]

/-- At a retained point `s = jD` with an integer `j ≥ 1` and `r > j - 1` the pivots of the diagrams
with at most `j` rows are positive, and all others are zero: the pairing has the same null space as
at the integral rank `j`, at any spectral value above `(j - 1)D`. -/
theorem pivot_grid (hD : 0 < D) {r : ℝ} {j : ℕ} (hj : (j : ℝ) - 1 < r) (μ : YoungDiagram) :
    (μ.colLen 0 ≤ j → 0 < pivot r D μ (j * D)) ∧
      (j < μ.colLen 0 → pivot r D μ (j * D) = 0) := by
  refine ⟨fun h => ?_, collapse_null hD⟩
  have h1 : ∀ x : ℝ, (j : ℝ) - 1 < x → 0 < cellPoly D μ (x * D) := fun x hx =>
    Finset.prod_pos fun c hc => by
      have h2 : (c.1, 0) ∈ μ := mem_of_le ((YoungDiagram.mem_cells _).1 hc) ⟨le_rfl, Nat.zero_le _⟩
      have h3 : c.1 + 1 ≤ j := (YoungDiagram.mem_iff_lt_colLen.1 h2).trans_le h
      have h4 : (c.1 : ℝ) + 1 ≤ j := by exact_mod_cast h3
      have h5 : (c.1 : ℝ) * D < x * D := by gcongr; linarith
      have h6 := root_le_row D c
      linarith
  exact div_pos (mul_pos (h1 r hj) (h1 j (by linarith))) (mul_pos (pow_pos hD _) (hook_pos hD μ))

end GindikinRank
