/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3: the values of the Jack symmetric
functions at `p_1 = p_2 = … = r`, up to a constant.

For `r = n` this is the value at `x_1 = … = x_n = 1`. The specialization of the Lax operator gives
`κ(μ, ν) P_ν(1^r) = (r + y_i) c_i P_μ(1^r)` when `ν` is `μ` with one more cell in row `i`
(`jackEdge_mul_evalC`). By induction `P_μ(1^r)` is `∏_{(i,j) ∈ μ} (r + α j - i)` times a constant
that does not depend on `r` (`exists_evalC`). The constant is computed in `Evaluation.lean`.
-/
import GindikinRank.Duality
import JackFunctions.FirstColumn
import JackFunctions.Pieri

namespace JackFunctions

open Finset MvPolynomial GindikinRank

variable {α : ℝ} {μ ν : YoungDiagram} {n i : ℕ}

/-! ### The specialization `p_k ↦ r` -/

/-- The specialization of `Λ` that sends every power sum to `r`. -/
noncomputable def evalC (r : ℝ) : SymF →ₐ[ℝ] ℝ := aeval fun _ => r

@[simp] lemma evalC_X (r : ℝ) (k : ℕ) : evalC r (X k) = r := aeval_X _ _

lemma evalC_iota (r : ℝ) (F : Polynomial SymF) : evalC r (iota F) = r * evalC r (F.eval 1) := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => rw [map_add, map_add, Polynomial.eval_add, map_add, hF, hG, mul_add]
  | monomial k f => rw [iota_monomial, map_mul, evalC_X, Polynomial.eval_monomial, one_pow, mul_one]

lemma evalC_coeff_zero_lax (α r : ℝ) (F : Polynomial SymF) : evalC r ((lax α F).coeff 0) =
    r * (evalC r (F.eval 1) - evalC r (F.coeff 0)) := by
  obtain ⟨g, G, rfl⟩ := exists_eq_C_add F
  rw [map_add, Polynomial.coeff_add, coeff_zero_lax_C, coeff_zero_lax_w_mul, zero_add, evalC_iota]
  simp

/-- `κ(μ, ν) P_ν(1^r) = (r + y_i) c_i P_μ(1^r)`, where `ν` is `μ` with one more cell in row `i`. -/
theorem jackEdge_mul_evalC (hα : 0 < α) (r : ℝ) (h : Addable μ i) :
    jackEdge α μ (addCell μ i) * evalC r (jackFun α (addCell μ i)) =
      (r + yc α μ i) * weight α μ i * evalC r (jackFun α μ) := by
  have h1 := evalC_coeff_zero_lax α r (vec α μ i)
  rw [lax_vec hα h.mem_range, Polynomial.coeff_smul, coeff_zero_vec hα, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul] at h1
  have h2 := congrArg (evalC r) (iota_vec hα h)
  rw [evalC_iota, map_smul, smul_eq_mul] at h2
  linear_combination -h1 - h2

/-- `∏_{(i,j) ∈ μ} (r + α j - i)`. -/
noncomputable def contentProd (α : ℝ) (μ : YoungDiagram) (r : ℝ) : ℝ :=
  ∏ c ∈ μ.cells, (r + α * c.2 - c.1)

lemma contentProd_addCell (α r : ℝ) (h : Addable μ i) :
    contentProd α (addCell μ i) r = (r + yc α μ i) * contentProd α μ r := by
  rw [contentProd, cells_addCell h, prod_insert (newCell_notMem μ i), contentProd, yc]
  ring

lemma contentProd_pos (hα : 0 < α) (h : μ.colLen 0 ≤ n) : 0 < contentProd α μ n := by
  refine prod_pos fun c hc => ?_
  have h1 : c.1 < n := (YoungDiagram.mem_iff_lt_colLen.1
    (μ.up_left_mem le_rfl (Nat.zero_le c.2) ((μ.mem_cells c).1 hc))).trans_le h
  have h2 : (c.1 : ℝ) < n := by exact_mod_cast h1
  have h3 : 0 ≤ α * c.2 := by positivity
  linarith

lemma add_yc_pos (hα : 0 < α) (h : Addable μ i) :
    (0 : ℝ) < (μ.colLen 0 + 1 : ℕ) + yc α μ i := by
  have h1 : (i : ℝ) < (μ.colLen 0 + 1 : ℕ) := by exact_mod_cast mem_range.1 h.mem_range
  have h2 : 0 ≤ α * μ.rowLen i := by positivity
  rw [yc]; linarith

/-- Every diagram except the empty one arises by adding a cell. -/
lemma exists_eq_addCell (h : μ ≠ ⊥) : ∃ ν i, Addable ν i ∧ μ = addCell ν i := by
  classical
  -- the last cell of the last row
  have h0 : 0 < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.1 (zero_mem_of_ne_bot h)
  set a := μ.colLen 0 - 1 with ha
  have h1 : 0 < μ.rowLen a := YoungDiagram.mem_iff_lt_rowLen.1
    (YoungDiagram.mem_iff_lt_colLen.2 (by omega))
  set b := μ.rowLen a - 1 with hb
  have h2 : (a, b) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
  let ν : YoungDiagram :=
    { cells := μ.cells.erase (a, b)
      isLowerSet := by
        rintro ⟨c, d⟩ ⟨e, f⟩ hcd hab
        obtain ⟨h3, h4⟩ : e ≤ c ∧ f ≤ d := hcd
        rw [mem_coe, mem_erase, YoungDiagram.mem_cells] at hab ⊢
        refine ⟨fun h5 => hab.1 ?_, μ.up_left_mem h3 h4 hab.2⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
        have h6 : c < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.1
          (μ.up_left_mem le_rfl (Nat.zero_le d) hab.2)
        obtain rfl : c = a := by omega
        have h7 := YoungDiagram.mem_iff_lt_rowLen.1 hab.2
        rw [show d = b by omega] }
  have h3 : μ ∈ covers ν := mem_covers.2 ⟨fun c hc => mem_of_mem_erase hc,
    (card_erase_add_one ((μ.mem_cells _).2 h2)).symm⟩
  obtain ⟨i, hi, h4⟩ := exists_of_mem_covers h3
  exact ⟨ν, i, hi, h4⟩

lemma jackFun_bot (hα : 0 < α) : jackFun α ⊥ = 1 := by
  refine symF_ext fun κ => ?_
  have h1 : tail (expF (κ.colLen 0) κ) = dtail κ := tail_expo le_rfl
  by_cases h : κ = ⊥
  · subst h
    rw [mCoeff_jackFun_self hα, ← coeff_toVars _ h1, map_one, coeff_one, ite_eq_left]
    ext j
    exact absurd j.2 (by simp [YoungDiagram.colLen_eq_card, YoungDiagram.col])
  · have h2 : κ.card ≠ 0 := fun h2 => h (YoungDiagram.ext (card_eq_zero.1 h2))
    rw [← coeff_toVars 1 h1, map_one, coeff_one, ite_eq_right]
    · by_contra h3
      have h4 := (under_of_mCoeff_jackFun hα h3).1
      rw [dtail_zero, dtail_zero] at h4
      exact h2 (h4.trans (card_empty))
    · intro h3
      apply h2
      rw [← dtail_zero, ← h1, ← h3]
      simp [tail]

/-- `P_μ(1^r) = x_μ ∏_{(i,j) ∈ μ} (r + α j - i)` with a constant `x_μ ≠ 0`. -/
theorem exists_evalC (hα : 0 < α) (μ : YoungDiagram) :
    ∃ x ≠ 0, ∀ r, evalC r (jackFun α μ) = x * contentProd α μ r := by
  induction h : μ.card generalizing μ with
  | zero =>
    obtain rfl : μ = ⊥ := YoungDiagram.ext (card_eq_zero.1 h)
    exact ⟨1, one_ne_zero, fun r => by rw [jackFun_bot hα, map_one, contentProd]; simp⟩
  | succ k ih =>
    obtain ⟨ν, i, hi, rfl⟩ := exists_eq_addCell (μ := μ) (by
      rintro rfl; exact absurd h (Nat.succ_ne_zero k).symm)
    rw [card_addCell hi, Nat.add_right_cancel_iff] at h
    obtain ⟨x, hx, h1⟩ := ih ν h
    have h2 := (weight_pos hα hi).ne'
    have h3 : jackEdge α ν (addCell ν i) ≠ 0 := fun h3 => by
      have h4 := jackEdge_mul_evalC hα (ν.colLen 0 + 1 : ℕ) hi
      rw [h3, zero_mul, h1] at h4
      exact mul_ne_zero (mul_ne_zero (add_yc_pos hα hi).ne' h2)
        (mul_ne_zero hx (contentProd_pos hα (Nat.le_succ _)).ne') h4.symm
    refine ⟨weight α ν i * x / jackEdge α ν (addCell ν i), div_ne_zero (mul_ne_zero h2 hx) h3,
      fun r => ?_⟩
    have h4 := jackEdge_mul_evalC hα r hi
    rw [h1] at h4
    rw [contentProd_addCell α r hi, div_mul_eq_mul_div, eq_div_iff h3]
    linear_combination h4

end JackFunctions
