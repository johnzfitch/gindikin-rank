/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3 and eq. (55): the evaluation formula

`P_μ(1^r) = ∏_{(i,j) ∈ μ} (r + j/D - i) / H_μ(D)`, with rows `i` and columns `j` counted from 0

(Macdonald, Ch. VI, (10.20); Stanley, Theorem 5.4). So the pivot is
`π_μ(s) = P_μ(1^r) ∏_{(i,j) ∈ μ} (s + j - i D)` (`pivot_eq`).

By `exists_evalC` only a constant `x_μ` is left. At `x = 1` the identity `P_μ = x_1 ⋯ x_ℓ P_{μ⁻}` of
`FirstColumn.lean` gives a recursion for `x_μ`, and the hook product satisfies the same recursion
(`hook_stripCol`). The formula shows that the edge weights are positive (`jackEdge_pos`).
-/
import JackFunctions.Specialization

namespace JackFunctions

open Finset MvPolynomial GindikinRank

variable {α D : ℝ} {μ ν : YoungDiagram} {n i : ℕ}

/-! ### The value `1/H` -/

lemma aeval_one_toVars (n : ℕ) (f : SymF) :
    aeval (fun _ : Fin n => (1 : ℝ)) (toVars n f) = evalC n f := by
  have h : (aeval fun _ : Fin n => (1 : ℝ)).comp (toVars n) = evalC (n : ℝ) :=
    MvPolynomial.algHom_ext fun k => by simp [toVars_X, psum]
  exact DFunLike.congr_fun h f

/-- `P_μ(1^ℓ) = P_{μ⁻}(1^ℓ)` for `ℓ = ℓ(μ)`. -/
lemma evalC_stripCol (hα : 0 < α) (μ : YoungDiagram) :
    evalC (μ.colLen 0) (jackFun α μ) = evalC (μ.colLen 0) (jackFun α (stripCol μ)) := by
  rw [← aeval_one_toVars, toVars_jackFun_eq hα, map_mul, aeval_one_toVars, prodX, aeval_monomial]
  simp

/-- The product over the rows that relates `μ` and `μ` without its first column. -/
noncomputable def firstCol (α : ℝ) (μ : YoungDiagram) : ℝ :=
  ∏ i ∈ range (μ.colLen 0), ((μ.colLen 0 : ℝ) + α * (stripCol μ).rowLen i - i)

lemma firstCol_pos (hα : 0 < α) (μ : YoungDiagram) : 0 < firstCol α μ :=
  prod_pos fun i hi => by
    have h1 : (i : ℝ) < μ.colLen 0 := by exact_mod_cast mem_range.1 hi
    have h2 : 0 ≤ α * (stripCol μ).rowLen i := by positivity
    linarith

lemma contentProd_stripCol (α : ℝ) (μ : YoungDiagram) : contentProd α μ (μ.colLen 0) =
    contentProd α (stripCol μ) (μ.colLen 0) * firstCol α μ := by
  rw [contentProd, contentProd, prod_cells_rows le_rfl, prod_cells_rows (colLen_stripCol_le μ),
    firstCol, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have h1 : μ.rowLen i = (stripCol μ).rowLen i + 1 := by
    have := rowLen_pos (mem_range.1 hi)
    rw [rowLen_stripCol]; omega
  rw [h1, prod_range_succ]

lemma hook_stripCol (D : ℝ) (μ : YoungDiagram) :
    hook D μ = hook D (stripCol μ) * firstCol (1 / D) μ := by
  rw [hook, hook, prod_cells_rows le_rfl, prod_cells_rows (colLen_stripCol_le μ), firstCol,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have h0 := mem_range.1 hi
  have h1 : μ.rowLen i = (stripCol μ).rowLen i + 1 := by
    have := rowLen_pos h0
    rw [rowLen_stripCol]; omega
  rw [h1, prod_range_succ']
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    rw [arm, leg, arm, leg, h1, colLen_stripCol, Nat.add_sub_add_right]
  · rw [arm, leg, h1, Nat.zero_add, Nat.add_sub_cancel, Nat.cast_sub h0]
    push_cast
    ring

/-- `F_{μ,D}(rD) = D^{|μ|} ∏_{(i,j) ∈ μ} (r + j/D - i)`. -/
lemma cellPoly_mul_right (hD : 0 < D) (r : ℝ) (μ : YoungDiagram) : cellPoly D μ (r * D) =
    D ^ μ.card * ∏ c ∈ μ.cells, (r + (c.2 : ℝ) / D - c.1) := by
  rw [cellPoly, YoungDiagram.card, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun c _ => ?_
  rw [root]; field_simp; ring

/-- The evaluation formula, with the product over the contents as `contentProd`. -/
theorem evalC_jackFun (hD : 0 < D) (μ : YoungDiagram) (r : ℝ) :
    evalC r (jackFun (1 / D) μ) = contentProd (1 / D) μ r / hook D μ := by
  have hα : 0 < 1 / D := one_div_pos.2 hD
  induction h : μ.card using Nat.strong_induction_on generalizing μ r with
  | _ k ih =>
    by_cases h0 : μ = ⊥
    · subst h0
      rw [jackFun_bot hα, map_one, contentProd, hook, YoungDiagram.cells_bot, prod_empty,
        prod_empty, div_one]
    · obtain ⟨x, -, hx⟩ := exists_evalC hα μ
      have h1 : (stripCol μ).card < k := by
        rw [← h, ← sum_rowLen (colLen_stripCol_le μ), ← sum_rowLen (le_refl (μ.colLen 0))]
        have h2 : 0 < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.1 (zero_mem_of_ne_bot h0)
        refine sum_lt_sum (fun i _ => by rw [rowLen_stripCol]; omega) ⟨0, mem_range.2 h2, ?_⟩
        have := rowLen_pos h2
        rw [rowLen_stripCol]; omega
      have h2 := evalC_stripCol hα μ
      rw [hx, ih _ h1 _ _ rfl, contentProd_stripCol] at h2
      have h3 := (contentProd_pos hα (colLen_stripCol_le μ)).ne'
      have h4 := (firstCol_pos hα μ).ne'
      have h5 := (hook_pos hD (stripCol μ)).ne'
      have h6 : x = 1 / hook D μ := by
        rw [hook_stripCol, eq_div_iff (mul_ne_zero h5 h4)]
        rw [eq_div_iff h5] at h2
        exact mul_left_cancel₀ h3 (by linear_combination h2)
      rw [hx, h6]; ring

/-- **The evaluation formula.** `P_μ(1^r) = ∏_{(i,j) ∈ μ} (r + j/D - i) / H_μ(D)`, for every real
number `r` in the place of the number of variables. Rows and columns are counted from 0. -/
theorem jackFun_eval_const (hD : 0 < D) (r : ℝ) (μ : YoungDiagram) :
    aeval (fun _ => r) (jackFun (1 / D) μ) =
      (∏ c ∈ μ.cells, (r + (c.2 : ℝ) / D - c.1)) / hook D μ := by
  refine (evalC_jackFun hD μ r).trans ?_
  rw [contentProd]
  congr 1
  exact prod_congr rfl fun c _ => by ring

/-- The evaluation formula as the proof of Theorem 12.2 uses it: the value of the Jack polynomial in
`n` variables at `x_1 = … = x_n = 1` is `F_{μ,D}(nD) / (D^{|μ|} H_μ(D))`. -/
theorem jackFun_eval_one (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) :
    aeval (fun _ : Fin n => (1 : ℝ)) (toVars n (jackFun (1 / D) μ)) =
      cellPoly D μ (n * D) / (D ^ μ.card * hook D μ) := by
  rw [aeval_one_toVars, evalC, jackFun_eval_const hD, cellPoly_mul_right hD]
  have h1 : D ^ μ.card ≠ 0 := pow_ne_zero _ hD.ne'
  have h2 := (hook_pos hD μ).ne'
  field_simp

/-- The pivot of eq. (55) is `π_μ(s) = P_μ(1^r) ∏_{(i,j) ∈ μ} (s + j - i D)`. -/
theorem pivot_eq (hD : 0 < D) (r s : ℝ) (μ : YoungDiagram) :
    pivot r D μ s = aeval (fun _ => r) (jackFun (1 / D) μ) * cellPoly D μ s := by
  have h1 : D ^ μ.card ≠ 0 := pow_ne_zero _ hD.ne'
  have h2 := (hook_pos hD μ).ne'
  rw [jackFun_eval_const hD, pivot, cellPoly_mul_right hD]
  field_simp

/-- At an integer rank `n` the pivot is `π_μ(s) = P_μ(1, …, 1) ∏_{(i,j) ∈ μ} (s + j - i D)`, with
`n` ones. -/
theorem pivot_nat (hD : 0 < D) (n : ℕ) (s : ℝ) (μ : YoungDiagram) : pivot n D μ s =
    aeval (fun _ : Fin n => (1 : ℝ)) (toVars n (jackFun (1 / D) μ)) * cellPoly D μ s := by
  rw [pivot_eq hD, aeval_one_toVars, evalC]

/-! ### The edge weights of the Jack graph -/

/-- `κ(μ, ν) = c_i H_ν(D) / H_μ(D)`, where `ν` is `μ` with one more cell in row `i`. The weight
`c_i` is given by `weight_mul_prod`. -/
theorem jackEdge_eq (hD : 0 < D) (h : Addable μ i) : jackEdge (1 / D) μ (addCell μ i) =
    weight (1 / D) μ i * hook D (addCell μ i) / hook D μ := by
  have hα : 0 < 1 / D := one_div_pos.2 hD
  have h1 := jackEdge_mul_evalC hα (μ.colLen 0 + 1 : ℕ) h
  have h2 := (add_yc_pos hα h).ne'
  have h3 := (contentProd_pos hα (Nat.le_succ (μ.colLen 0))).ne'
  have h4 := (hook_pos hD μ).ne'
  have h5 := (hook_pos hD (addCell μ i)).ne'
  rw [evalC_jackFun hD, evalC_jackFun hD, contentProd_addCell _ _ h, mul_div_assoc', mul_div_assoc',
    div_eq_div_iff h5 h4] at h1
  rw [eq_div_iff h4]
  exact mul_left_cancel₀ (mul_ne_zero h2 h3) (by linear_combination h1)

/-- The edge weights of the Jack graph are positive. -/
theorem jackEdge_pos (hD : 0 < D) (h : ν ∈ covers μ) : 0 < jackEdge (1 / D) μ ν := by
  obtain ⟨i, hi, rfl⟩ := exists_of_mem_covers h
  rw [jackEdge_eq hD hi]
  exact div_pos (mul_pos (weight_pos (one_div_pos.2 hD) hi) (hook_pos hD _)) (hook_pos hD _)

end JackFunctions
