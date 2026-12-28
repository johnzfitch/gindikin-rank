/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3: the pivots are harmonic on the
Young graph with Jack edge multiplicities.

`∑_ν κ(μ, ν) π_ν(s) = (r s + |μ|) π_μ(s)`, where `ν` runs over the diagrams with one cell more than
`μ` and `κ(μ, ν)` is the coefficient of `P_ν` in `p_1 P_μ` (`pivot_harmonic`). The paper cites this
theorem of Kerov and of Borodin and Olshanski in the proof of Theorem 12.3. Here it follows from the
relation `κ(μ, ν) P_ν(1^r) = (r + y_i) c_i P_μ(1^r)` and the first moments of the weights:
`∑ c_i = 1`, `∑ c_i y_i = 0` and `∑ c_i y_i² = |μ|/D`.
-/
import JackFunctions.Evaluation
import JackFunctions.Grading

namespace JackFunctions

open Finset MvPolynomial GindikinRank

variable {α D : ℝ} {μ ν : YoungDiagram} {n i : ℕ}

/-! ### Harmonicity -/

lemma exch_of_isSymmetric {o j : Fin n} (h : o ≠ j) {g : MvPolynomial (Fin n) ℝ}
    (hg : g.IsSymmetric) : exch o j g = 0 := by
  have h1 := exch_spec h g
  rw [hg, sub_self, mul_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left (X_sub_X_ne_zero h)

/-- `∑_i c_i y_i² = α |μ|`. -/
theorem sum_weight_mul_yc_sq (hα : 0 < α) (μ : YoungDiagram) :
    ∑ i ∈ range (μ.colLen 0 + 1), weight α μ i * yc α μ i ^ 2 = α * μ.card := by
  have h1 := ham_jackFun_eq hα (Polynomial.X ^ 2) μ
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at h1
  set a := ∑ i ∈ range (μ.colLen 0 + 1), weight α μ i * yc α μ i ^ 2
  have h2 := sum_mark α (μ.colLen 0) (lax α (Polynomial.C (jackFun α μ)))
  have h3 : (lax α (lax α (Polynomial.C (jackFun α μ)))).coeff 0 = a • jackFun α μ := by
    rw [← h1, ham_apply, pow_two, map_mul, Polynomial.aeval_X, Module.End.mul_apply]
  rw [coeff_zero_lax_C, smul_zero, zero_add, h3, map_smul] at h2
  have h4 : ∀ o : Fin (μ.colLen 0), mark o (lax α (Polynomial.C (jackFun α μ))) =
      α • (X o * pderiv o (toVars _ (jackFun α μ))) := fun o => by
    rw [mark_lax, mark_C, cher_apply, sum_eq_zero fun j hj =>
      exch_of_isSymmetric (ne_of_mem_erase hj).symm (isSymmetric_toVars _ _), add_zero]
  rw [sum_congr rfl fun o _ => h4 o] at h2
  have h5 := congrArg (fun F => F.coeff (expF (μ.colLen 0) μ)) h2
  simp only [coeff_sum, coeff_smul, coeff_X_mul_pderiv] at h5
  rw [coeff_toVars _ (tail_expo le_rfl), mCoeff_jackFun_self hα] at h5
  simp only [mul_one, smul_eq_mul, coe_expF, expo] at h5
  rw [← h5, ← mul_sum, Fin.sum_univ_eq_sum_range (fun j => (μ.rowLen j : ℝ)) (μ.colLen 0),
    ← sum_rowLen (le_refl (μ.colLen 0)), Nat.cast_sum]

/-- `[w^0] L² w^0 f = α n f` for `f ∈ Λ_n`. -/
theorem ham_sq_of_degree (hα : 0 < α) {f : SymF} (hf : f ∈ symDeg n) :
    ham α (Polynomial.X ^ 2) f = (α * n) • f := by
  rw [← span_jackFun_degree hα n] at hf
  have h1 : f ∈ LinearMap.ker (ham α (Polynomial.X ^ 2) - (α * n) • LinearMap.id) := by
    refine Submodule.span_le.2 ?_ hf
    rintro _ ⟨μ, rfl, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, ham_jackFun_eq hα]
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    rw [sum_weight_mul_yc_sq hα]
    exact sub_self _
  rw [LinearMap.mem_ker, LinearMap.sub_apply] at h1
  exact sub_eq_zero.1 h1

/-- **Harmonicity.** The pivots satisfy
`∑_ν κ(μ, ν) π_ν(s) = (r s + |μ|) π_μ(s)`, the sum over the diagrams `ν ⊃ μ` with one more cell
(Kerov; Borodin and Olshanski, *Harmonic functions on multiplicative graphs and interpolation
polynomials*, Theorem 3.1). -/
theorem pivot_harmonic (hD : 0 < D) (r s : ℝ) (μ : YoungDiagram) :
    ∑ ν ∈ covers μ, jackEdge (1 / D) μ ν * pivot r D ν s =
      (r * s + μ.card) * pivot r D μ s := by
  classical
  have hα : 0 < 1 / D := one_div_pos.2 hD
  set P := evalC r (jackFun (1 / D) μ) with hP
  have h1 : ∀ i, Addable μ i → jackEdge (1 / D) μ (addCell μ i) * pivot r D (addCell μ i) s =
      weight (1 / D) μ i * ((r + yc (1 / D) μ i) * (s + D * yc (1 / D) μ i)) *
        (P * cellPoly D μ s) := fun i hi => by
    have h2 : cellPoly D (addCell μ i) s = (s + D * yc (1 / D) μ i) * cellPoly D μ s := by
      rw [cellPoly, cells_addCell hi, prod_insert (newCell_notMem μ i), cellPoly, root, yc]
      congr 1
      field_simp
      ring
    have h3 := jackEdge_mul_evalC hα r hi
    rw [pivot_eq hD, h2, ← mul_assoc]
    rw [evalC] at h3
    rw [h3, hP, evalC]
    ring
  rw [sum_covers, sum_congr rfl fun i hi => h1 i (mem_filter.1 hi).2, ← sum_mul, pivot_eq hD]
  congr 1
  rw [sum_filter, sum_congr rfl fun i hi => show (if Addable μ i then _ else (0 : ℝ)) =
    weight (1 / D) μ i * ((r + yc (1 / D) μ i) * (s + D * yc (1 / D) μ i)) by
      split_ifs with h2
      · rfl
      · rw [weight_eq_zero hα hi h2, zero_mul]]
  have h2 : ∀ i, weight (1 / D) μ i * ((r + yc (1 / D) μ i) * (s + D * yc (1 / D) μ i)) =
      r * s * weight (1 / D) μ i + (r * D + s) * (weight (1 / D) μ i * yc (1 / D) μ i) +
        D * (weight (1 / D) μ i * yc (1 / D) μ i ^ 2) := fun i => by ring
  rw [sum_congr rfl fun i _ => h2 i, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, sum_weight hα, sum_weight_mul_yc hα, sum_weight_mul_yc_sq hα]
  field_simp
  ring

/-- The function `φ(μ) = π_μ(s) / (r s)_{|μ|}` from the proof of Theorem 12.3 is harmonic on the
Young graph with Jack edge multiplicities: `φ(μ) = ∑_ν κ(μ, ν) φ(ν)`. -/
theorem normalized_pivot_harmonic (hD : 0 < D) {r s : ℝ} (hrs : 0 < r * s) (μ : YoungDiagram) :
    ∑ ν ∈ covers μ, jackEdge (1 / D) μ ν * (pivot r D ν s / rising (r * s) ν.card) =
      pivot r D μ s / rising (r * s) μ.card := by
  have h1 : ∀ n, 0 < rising (r * s) n := fun n => by
    rw [rising_eq_prod]; exact prod_pos fun j _ => by positivity
  have h2 : r * s + μ.card ≠ 0 := by positivity
  have h3 : ∀ ν ∈ covers μ, jackEdge (1 / D) μ ν * (pivot r D ν s / rising (r * s) ν.card) =
      jackEdge (1 / D) μ ν * pivot r D ν s / rising (r * s) (μ.card + 1) := fun ν hν => by
    rw [(mem_covers.1 hν).2, mul_div_assoc]
  rw [sum_congr rfl h3, ← sum_div, pivot_harmonic hD, rising_eq_prod, prod_range_succ,
    ← rising_eq_prod, mul_comm (r * s + _), mul_div_mul_right _ _ h2]

/-- The pivot of the empty diagram is `1`, so `φ` is normalized. -/
theorem normalized_pivot_bot (r D s : ℝ) :
    pivot r D ⊥ s / rising (r * s) (⊥ : YoungDiagram).card = 1 := by
  rw [pivot_bot, show (⊥ : YoungDiagram).card = 0 from card_empty, rising_eq_prod, prod_range_zero,
    div_one]

end JackFunctions
