/-
"The Barnes--Gindikin Symbol at Fractional Rank", Part II: the polynomial identities for complex `r`
and `s`. The other files take `r` and `s` real, since the pairing is studied over `ℝ`. Here are the
pivots for complex parameters and, for them, the Gram determinant (Proposition 8.2, eq. (61)), the
comparison with the Jack z-measure weights (Proposition 8.3, eq. (65)) and the conjugation of
partitions (Theorem 11.1, eqs. (112) and (114)). `D = d/2` is real and positive.
-/
import GindikinRank.Pairing
import GindikinRank.Remarks

namespace GindikinRank

open Finset

variable {D : ℝ}

lemma cellPolyC_ofReal (D : ℝ) (μ : YoungDiagram) (x : ℝ) :
    cellPolyC D μ x = (cellPoly D μ x : ℝ) := by
  rw [cellPolyC, cellPoly]; push_cast; rfl

/-- The pivot `π_λ(s)` of eq. (55) for complex `r` and `s`. -/
noncomputable def pivotC (r : ℂ) (D : ℝ) (μ : YoungDiagram) (s : ℂ) : ℂ :=
  cellPolyC D μ (r * D) * cellPolyC D μ s / (D ^ μ.card * hook D μ : ℝ)

/-- For real parameters this is `pivot`. -/
theorem pivotC_ofReal (r D s : ℝ) (μ : YoungDiagram) :
    pivotC r D μ s = (pivot r D μ s : ℝ) := by
  rw [pivotC, pivot, ← Complex.ofReal_mul, cellPolyC_ofReal, cellPolyC_ofReal]; push_cast; rfl

/-! ### The Gram determinant -/

lemma prod_cellPolyC (N : ℕ) (D : ℝ) (x : ℂ) : ∏ μ : Diag N, cellPolyC D μ.1 x =
    ∏ c ∈ allCells N, (x - root D c) ^ cellMult N c := by
  classical
  simp only [cellPolyC]
  rw [prod_comm' (t' := allCells N) (s' := fun c => univ.filter fun μ : Diag N => c ∈ μ.1)]
  · refine prod_congr rfl fun c _ => ?_
    rw [prod_const, cellMult]
  · intro μ c
    simp only [mem_univ, true_and, mem_filter, allCells, mem_biUnion]
    exact ⟨fun h => ⟨h, μ, h⟩, fun h => h.1⟩

/-- Proposition 8.2, eq. (61), for complex `r` and `s`: the determinant of the diagonal matrix of
the pivots. -/
theorem det_gramC (N : ℕ) (r : ℂ) (D : ℝ) (s : ℂ) :
    (Matrix.diagonal fun μ : Diag N => pivotC r D μ.1 s).det = gramConst N D *
      ∏ c ∈ allCells N, (r * D - root D c) ^ cellMult N c * (s - root D c) ^ cellMult N c := by
  rw [Matrix.det_diagonal, prod_mul_distrib, ← prod_cellPolyC, ← prod_cellPolyC, gramConst,
    Complex.ofReal_prod, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun μ _ => by rw [pivotC]; push_cast; ring

/-! ### The Jack z-measure weights -/

/-- The generalized Pochhammer symbol `(z)_{λ,θ}`, eq. (62), for complex `z`. -/
noncomputable def genPochC (θ : ℝ) (μ : YoungDiagram) (z : ℂ) : ℂ :=
  ∏ c ∈ μ.cells, (z + c.2 - c.1 * θ)

/-- The weight `M^{(n)}_{z,z',θ}(λ)`, eq. (64), for complex `z` and `z'`. -/
noncomputable def zWeightC (z z' : ℂ) (θ : ℝ) (μ : YoungDiagram) : ℂ :=
  μ.card.factorial * genPochC θ μ z * genPochC θ μ z' /
    ((ascPochhammer ℂ μ.card).eval (z * z' / θ) * hookBO θ μ * hookBO' θ μ)

/-- Proposition 8.3, the first equality of eq. (65), for complex `r` and `s`. -/
theorem pivotC_eq_genPoch (hD : 0 < D) (r s : ℂ) (μ : YoungDiagram) :
    pivotC r D μ s = genPochC D μ (r * D) * genPochC D μ s / hookBO' D μ := by
  have h1 : ∀ x : ℂ, cellPolyC D μ x = genPochC D μ x := fun x =>
    prod_congr rfl fun c _ => by rw [root]; push_cast; ring
  rw [pivotC, pow_mul_hook hD, h1, h1]

/-- Proposition 8.3, the second equality of eq. (65), for complex `r` and `s` with
`(rs)_n ≠ 0`. -/
theorem pivotC_eq_zWeight (hD : 0 < D) (r s : ℂ) (μ : YoungDiagram)
    (h : (ascPochhammer ℂ μ.card).eval (r * s) ≠ 0) :
    pivotC r D μ s = (ascPochhammer ℂ μ.card).eval (r * s) * hookBO D μ / μ.card.factorial *
      zWeightC (r * D) s D μ := by
  obtain ⟨h1, h2⟩ := hookBO_pos hD μ
  have h1' : (hookBO D μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1.ne'
  have h2' : (hookBO' D μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2.ne'
  have hD' : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD.ne'
  have h3 : r * D * s / D = r * s := by field_simp
  have h4 : (μ.card.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 μ.card.factorial_ne_zero
  rw [pivotC_eq_genPoch hD, zWeightC, h3]
  field_simp

/-! ### Conjugation -/

/-- Theorem 11.1, eq. (112), for complex `y`: `F_{λ',1/D}(-y/D) = (-1/D)^{|λ|} F_{λ,D}(y)`. -/
theorem cellPolyC_transpose (hD : 0 < D) (μ : YoungDiagram) (y : ℂ) :
    cellPolyC (1 / D) μ.transpose (-y / D) = (-1 / D) ^ μ.card * cellPolyC D μ y := by
  have hD' : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD.ne'
  rw [cellPolyC, cellPolyC, YoungDiagram.card, ← prod_const, ← prod_mul_distrib]
  refine prod_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
  · intro c hc; simpa using hc
  · intro c hc; simpa using hc
  · intro c _; simp
  · intro c _; simp
  · intro c _
    conv_lhs => rw [← Prod.swap_swap c, root_swap hD]
    push_cast
    field_simp
    ring

/-- Theorem 11.1, eq. (114), for complex `r` and `s`. -/
theorem pivotC_transpose (hD : 0 < D) (r : ℂ) (μ : YoungDiagram) (s : ℂ) :
    pivotC (-(r * D)) (1 / D) μ.transpose (-s / D) =
      (hook D μ / hook (1 / D) μ.transpose : ℝ) * pivotC r D μ s := by
  have hD' : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD.ne'
  have h1 : (hook D μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hook_pos hD μ).ne'
  have h2 : (hook (1 / D) μ.transpose : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (hook_pos (one_div_pos.2 hD) μ.transpose).ne'
  have h3 : ((-1 : ℂ) ^ μ.card) * (-1) ^ μ.card = 1 := by rw [← mul_pow]; simp
  have h4 : -(r * D) * ((1 / D : ℝ) : ℂ) = -(r * D) / D := by push_cast; ring
  rw [pivotC, pivotC, h4, cellPolyC_transpose hD, cellPolyC_transpose hD,
    YoungDiagram.card_transpose]
  push_cast
  rw [div_pow, div_pow, one_pow]
  field_simp
  linear_combination cellPolyC D μ (r * D) * cellPolyC D μ s * h3

end GindikinRank
