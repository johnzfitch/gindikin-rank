/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3 and Theorem 12.2: the two
definitions of the Jack polynomials agree.

`GindikinRank/JackPolynomials.lean` defines `P_μ(x_1, …, x_n)` by triangularity and orthogonality
for the torus scalar product `∫ P conj(Q) ∏_{p<q} |z_p - z_q|^{2D}`. `Definition.lean` defines the
Jack symmetric function `P_μ ∈ Λ` by triangularity and orthogonality for the scalar product
`⟨p_ρ, p_σ⟩ = δ_{ρσ} z_ρ α^{ℓ(ρ)}`. This file proves
`jackPoly D n μ = toVars n (jackFun (1/D) μ)` for all `D > 0`, `n` and `μ` (`jackPoly_eq_toVars`).

The proof: `∑_o Y_o²` is `α²` times the Calogero--Sutherland operator on symmetric polynomials
(`sum_cher_cher`), which is symmetric on the torus (`TorusAdjoint.lean`). Its eigenvalue on `P_μ` is
`2α e_μ + (n + α - 1) α |μ|`, where `e_μ = ∑_{(i,j) ∈ μ} (α j - i)` (`eigB_sq`, `mCoeff_lap_eq`),
and `e_ν < e_μ` if `ν < μ` in the dominance order (`sum_content_lt`). So `P_μ` and `P_ν` are
orthogonal on the torus for `ν < μ`, and `P_μ` is orthogonal to `m_ν` for `ν < μ`.

The last section moves the evaluation formula, the formula for the pivot, the Pieri formula and
the stability of the coefficients to the polynomials `jackPoly`.
-/
import JackFunctions.TorusAdjoint
import JackFunctions.TransitionMoments

namespace JackFunctions

open Finset MvPolynomial GindikinRank

variable {α D : ℝ} {μ ν : YoungDiagram} {n : ℕ}

/-! ### The Calogero--Sutherland operator and the operators `Y_o` -/

lemma sum_erase_eq_sum_pairs {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → M) :
    ∑ o, ∑ j ∈ univ.erase o, f o j = ∑ x ∈ pairs n, (f x.1 x.2 + f x.2 x.1) := by
  classical
  have h1 : ∀ o : Fin n, ∑ j ∈ univ.erase o, f o j =
      ∑ j, ((if o < j then f o j else 0) + if j < o then f o j else 0) := fun o => by
    rw [← filter_ne' univ o, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy o j with h | h | h
    · rw [ite_eq_left h.ne', ite_eq_left h, ite_eq_right h.not_gt, add_zero]
    · rw [ite_eq_right (not_not.2 h.symm), ite_eq_right h.not_lt, ite_eq_right h.not_gt,
        add_zero]
    · rw [ite_eq_left h.ne, ite_eq_right h.not_gt, ite_eq_left h, zero_add]
  simp only [h1, sum_add_distrib]
  rw [pairs, sum_filter, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  exact sum_comm

lemma cher_of_isSymmetric (α : ℝ) (o : Fin n) {F : MvPolynomial (Fin n) ℝ}
    (hF : F.IsSymmetric) : cher α o F = α • eul o F := by
  rw [cher_apply, sum_eq_zero fun j hj => exch_of_isSymmetric (ne_of_mem_erase hj).symm hF,
    add_zero, eul]

/-- `∑_o Y_o² = α² H` on symmetric polynomials, where `H` is the Calogero--Sutherland operator
with `D = 1/α`. -/
lemma sum_cher_cher (hα : α ≠ 0) {F : MvPolynomial (Fin n) ℝ} (hF : F.IsSymmetric) :
    ∑ o, cher α o (cher α o F) = α ^ 2 • csOp (1 / α) F := by
  have h1 : ∀ o : Fin n, cher α o (cher α o F) =
      α ^ 2 • eul o (eul o F) + α • ∑ j ∈ univ.erase o, exch o j (eul o F) := fun o => by
    rw [cher_of_isSymmetric α o hF, map_smul, cher_apply, smul_add, smul_smul, ← pow_two]
    rfl
  rw [sum_congr rfl fun o _ => h1 o, sum_add_distrib, ← smul_sum, ← smul_sum,
    sum_erase_eq_sum_pairs, csOp, smul_add, smul_smul]
  congr 2
  field_simp

/-- The Jack polynomials are eigenvectors of the Calogero--Sutherland operator. -/
lemma csOp_toVars_jackFun (hα : 0 < α) (n : ℕ) (μ : YoungDiagram) :
    α ^ 2 • csOp (1 / α) (toVars n (jackFun α μ)) =
      eigB α n μ (Polynomial.X ^ 2) • toVars n (jackFun α μ) := by
  rw [← sum_cher_cher hα.ne' (isSymmetric_toVars n _), ← sum_aeval_cher hα n μ]
  refine sum_congr rfl fun o _ => ?_
  rw [map_pow, Polynomial.aeval_X, pow_two, Module.End.mul_apply]

/-! ### The eigenvalues -/

lemma mCoeff_lap (hα : 0 < α) (μ : YoungDiagram) :
    mCoeff μ (lap α (jackFun α μ)) = ∑ i ∈ range (μ.colLen 0 + 1), weight α μ i *
      (1 / (2 * α) * (yc α μ i ^ 3 - (α - 1) * yc α μ i ^ 2)) := by
  rw [lap, ham_jackFun_eq hα, map_smul, mCoeff_jackFun_self hα, smul_eq_mul, mul_one]
  refine sum_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X]

lemma eigB_sq (hα : 0 < α) (n : ℕ) (μ : YoungDiagram) :
    eigB α n μ (Polynomial.X ^ 2) =
      2 * α * mCoeff μ (lap α (jackFun α μ)) + (n + α - 1) * (α * μ.card) := by
  rw [mCoeff_lap hα, ← sum_weight_mul_yc_sq hα μ, eigB, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  field_simp
  ring

/-- The eigenvalue of the Laplace--Beltrami operator on `P_μ` is the sum of the contents
`α j - i` of the cells `(i, j)` of `μ`. -/
theorem mCoeff_lap_eq (hα : 0 < α) (μ : YoungDiagram) :
    mCoeff μ (lap α (jackFun α μ)) = ∑ c ∈ μ.cells, (α * c.2 - c.1) := by
  induction h : μ.card generalizing μ with
  | zero =>
    obtain rfl : μ = ⊥ := YoungDiagram.ext (card_eq_zero.1 h)
    rw [mCoeff_lap hα]
    simp [yc, YoungDiagram.colLen_eq_card, YoungDiagram.col, YoungDiagram.rowLen_eq_card,
      YoungDiagram.row]
  | succ m ih =>
    have h1 : μ ≠ ⊥ := fun h1 => by subst h1; simp [YoungDiagram.card] at h
    obtain ⟨ν, i, hi, rfl⟩ := exists_eq_addCell h1
    rw [card_addCell hi, Nat.add_right_cancel_iff] at h
    have h2 := congrArg (lap α) (iota_vec hα hi)
    rw [lap_iota_vec hα hi.mem_range, iota_vec hα hi, map_smul, lap_jackFun hα (addCell ν i),
      smul_smul, smul_smul] at h2
    have h3 := smul_jackFun_injective hα h2
    have h4 : jackEdge α ν (addCell ν i) ≠ 0 := by
      have h5 := jackEdge_pos (one_div_pos.2 hα) (addCell_mem_covers hi)
      rw [one_div_one_div] at h5
      exact h5.ne'
    rw [cells_addCell hi, sum_insert (newCell_notMem ν i), ← ih ν h]
    have h5 : mCoeff ν (lap α (jackFun α ν)) + yc α ν i =
        mCoeff (addCell ν i) (lap α (jackFun α (addCell ν i))) :=
      mul_right_cancel₀ h4 (h3.trans (mul_comm _ _))
    rw [← h5, yc]
    ring

/-! ### The content sum and the dominance order -/

lemma sum_range_tsub {m T : ℕ} (h : m ≤ T) :
    ∑ t ∈ range T, (m - t) = ∑ j ∈ range m, (j + 1) := by
  rw [← sum_subset (range_subset_range.2 h) fun t _ ht =>
    Nat.sub_eq_zero_of_le (not_lt.1 fun h1 => ht (mem_range.2 h1))]
  refine Eq.trans (sum_congr rfl fun t ht => ?_) (sum_range_reflect (fun j => j + 1) m)
  have h1 := mem_range.1 ht
  change m - t = m - 1 - t + 1
  omega

/-- `∑_{(i,j) ∈ μ} (j + 1)` is the function `level` of `Shapes.lean`. -/
lemma sum_cells_snd (μ : YoungDiagram) : ∑ c ∈ μ.cells, (c.2 + 1) = level μ := by
  rw [level, sum_cells_rows (le_refl (μ.colLen 0))]
  refine Eq.trans (sum_congr rfl fun i _ => (sum_range_tsub (T := μ.card) ?_).symm) sum_comm
  rw [YoungDiagram.rowLen_eq_card]
  exact card_le_card (filter_subset _ _)

lemma sum_mul_add_sum (a : ℕ → ℕ) (N : ℕ) :
    ∑ i ∈ range N, a i * i + ∑ k ∈ range N, ∑ i ∈ range (k + 1), a i =
      N * ∑ i ∈ range N, a i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ (fun k => ∑ i ∈ range (k + 1), a i),
      sum_range_succ a N]
    linarith

/-- `∑_{(i,j) ∈ μ} i` decreases in the dominance order. -/
lemma sum_cells_fst_le (h : Dom ν μ) : ∑ c ∈ μ.cells, c.1 ≤ ∑ c ∈ ν.cells, c.1 := by
  have h1 : ∀ κ : YoungDiagram, κ.card = μ.card → ∑ c ∈ κ.cells, c.1 +
      ∑ k ∈ range μ.card, ∑ i ∈ range (k + 1), κ.rowLen i = μ.card * μ.card := fun κ hκ => by
    have h2 : κ.colLen 0 ≤ μ.card := hκ ▸ colLen_le_card κ
    have h3 := sum_mul_add_sum (fun i => κ.rowLen i) μ.card
    rw [sum_rowLen h2, hκ] at h3
    rw [sum_cells_rows h2, ← h3]
    simp
  have h2 := h1 μ rfl
  have h3 := h1 ν h.1
  have h4 : ∑ k ∈ range μ.card, ∑ i ∈ range (k + 1), ν.rowLen i ≤
      ∑ k ∈ range μ.card, ∑ i ∈ range (k + 1), μ.rowLen i :=
    sum_le_sum fun k _ => h.2 (k + 1)
  omega

/-- The content sum increases strictly in the dominance order. -/
lemma sum_content_lt (hα : 0 < α) (h : ν ∈ lowerSet μ.card μ) :
    ∑ c ∈ ν.cells, (α * c.2 - c.1) < ∑ c ∈ μ.cells, (α * c.2 - c.1) := by
  have h1 : ∀ κ : YoungDiagram, ∑ c ∈ κ.cells, (α * (c.2 : ℝ) - c.1) =
      α * ((level κ : ℝ) - κ.card) - (∑ c ∈ κ.cells, c.1 : ℕ) := fun κ => by
    rw [← sum_cells_snd, sum_sub_distrib, ← mul_sum]
    push_cast
    rw [sum_add_distrib]
    simp
  have h2 : (level ν : ℝ) < level μ := by exact_mod_cast level_lt (mem_lowerSet_iff.1 h)
  have h3 : ((∑ c ∈ μ.cells, c.1 : ℕ) : ℝ) ≤ (∑ c ∈ ν.cells, c.1 : ℕ) := by
    exact_mod_cast sum_cells_fst_le (mem_lowerSet.1 h).2.1
  rw [h1, h1, (mem_lowerSet.1 h).2.1.1]
  nlinarith [mul_pos hα (sub_pos.2 h2)]

lemma eigB_sq_ne (hα : 0 < α) (n : ℕ) (h : ν ∈ lowerSet μ.card μ) :
    eigB α n μ (Polynomial.X ^ 2) ≠ eigB α n ν (Polynomial.X ^ 2) := by
  have h1 := sum_content_lt hα h
  rw [eigB_sq hα, eigB_sq hα, mCoeff_lap_eq hα, mCoeff_lap_eq hα, (mem_lowerSet.1 h).2.1.1]
  intro h2
  nlinarith

/-! ### Orthogonality on the torus -/

/-- The Jack polynomials of two partitions that are comparable in the dominance order are
orthogonal for the torus scalar product. -/
lemma torusForm_jackFun_of_mem_lowerSet (hα : 0 < α) (n : ℕ) (h : ν ∈ lowerSet μ.card μ) :
    torusForm (1 / α) (toVars n (jackFun α μ)) (toVars n (jackFun α ν)) = 0 := by
  have hD : 0 < 1 / α := one_div_pos.2 hα
  have h1 : torusBilin hD n (α ^ 2 • csOp (1 / α) (toVars n (jackFun α μ)))
      (toVars n (jackFun α ν)) = torusBilin hD n (toVars n (jackFun α μ))
        (α ^ 2 • csOp (1 / α) (toVars n (jackFun α ν))) := by
    rw [map_smul, map_smul, LinearMap.smul_apply, torusBilin_apply, torusBilin_apply,
      torusForm_csOp_symm hD (isSymmetric_toVars n _) (isSymmetric_toVars n _)]
  rw [csOp_toVars_jackFun hα, csOp_toVars_jackFun hα, map_smul, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h1
  have h2 : torusBilin hD n (toVars n (jackFun α μ)) (toVars n (jackFun α ν)) = 0 :=
    (mul_eq_zero.1 (by linear_combination h1 : (eigB α n μ (Polynomial.X ^ 2) -
      eigB α n ν (Polynomial.X ^ 2)) * torusBilin hD n (toVars n (jackFun α μ))
        (toVars n (jackFun α ν)) = 0)).resolve_left (sub_ne_zero.2 (eigB_sq_ne hα n h))
  rw [← torusForm_re, ← torusBilin_apply hD, h2, Complex.ofReal_zero]

lemma mem_lowerSet_trans {κ : YoungDiagram} (h1 : κ ∈ lowerSet ν.card ν)
    (h2 : ν ∈ lowerSet μ.card μ) : κ ∈ lowerSet μ.card μ := by
  rw [mem_lowerSet_iff] at h1 h2 ⊢
  exact ⟨⟨h1.1.1.trans h2.1.1, h1.1.2.trans h2.1.2⟩,
    fun h3 => h1.2 (le_antisymm h1.1.2 (h3 ▸ h2.1.2))⟩

/-- `P_μ(x_1, …, x_n)` is orthogonal on the torus to the monomial symmetric polynomials `m_ν` with
`ν < μ`. -/
lemma torusForm_jackFun_mSym (hα : 0 < α) (n : ℕ) (μ ν : YoungDiagram)
    (h : ν ∈ lowerSet μ.card μ) :
    torusForm (1 / α) (toVars n (jackFun α μ)) (mSym n ν) = 0 := by
  have hD : 0 < 1 / α := one_div_pos.2 hα
  induction hm : level ν using Nat.strong_induction_on generalizing ν with
  | _ m ih =>
    obtain ⟨c, hc⟩ := toVars_jackFun hα ν
    have h1 := torusForm_jackFun_of_mem_lowerSet hα n h
    have h2 : torusBilin hD n (toVars n (jackFun α μ)) (mSym n ν) = 0 := by
      have h3 : mSym n ν = toVars n (jackFun α ν) -
          ∑ κ ∈ lowerSet ν.card ν, c κ • mSym n κ := by rw [hc n, add_sub_cancel_right]
      rw [h3, map_sub, map_sum, torusBilin_apply, h1, Complex.zero_re, zero_sub, neg_eq_zero]
      refine sum_eq_zero fun κ hκ => ?_
      rw [map_smul, torusBilin_apply, ih (level κ) (hm ▸ level_lt (mem_lowerSet_iff.1 hκ)) κ
        (mem_lowerSet_trans hκ h) rfl, Complex.zero_re, smul_zero]
    rw [← torusForm_re, ← torusBilin_apply hD, h2, Complex.ofReal_zero]

/-! ### The two definitions of the Jack polynomials -/

/-- The restriction of the Jack symmetric function to `n` variables has the two properties that
define the Jack polynomial of `GindikinRank/JackPolynomials.lean`. -/
theorem isJack_toVars_jackFun (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) :
    IsJack D n μ (toVars n (jackFun (1 / D) μ)) := by
  have hα : 0 < 1 / D := one_div_pos.2 hD
  obtain ⟨c, hc⟩ := toVars_jackFun hα μ
  have hsub : lowerSet n μ ⊆ lowerSet μ.card μ := fun ν hν => by
    rw [mem_lowerSet] at hν ⊢
    exact ⟨hν.2.1.1 ▸ colLen_le_card ν, hν.2⟩
  refine ⟨⟨c, ?_⟩, fun ν hν => ?_⟩
  · rw [hc n]
    congr 1
    refine (sum_subset hsub fun ν h1 h2 => ?_).symm
    rw [mSym, ite_eq_right fun h3 => h2 (mem_lowerSet.2 ⟨h3, (mem_lowerSet.1 h1).2⟩), smul_zero]
  · have h1 := torusForm_jackFun_mSym hα n μ ν (hsub hν)
    rwa [one_div_one_div] at h1

/-- **The two definitions of the Jack polynomials agree.** The polynomial `P_μ(x_1, …, x_n)` that
is defined by triangularity and orthogonality on the torus is the restriction to `n` variables of
the Jack symmetric function with `α = 1/D`, which is defined by triangularity and orthogonality
for the scalar product of `Λ`. This holds for all `n` and `μ`. -/
theorem jackPoly_eq_toVars (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) :
    jackPoly D n μ = toVars n (jackFun (1 / D) μ) :=
  (existsUnique_isJack hD n μ).unique (isJack_jackPoly hD n μ) (isJack_toVars_jackFun hD n μ)

/-! ### Theorems for the Jack polynomials of `GindikinRank` -/

/-- `jack D n μ` is the function of the restriction of the Jack symmetric function. -/
theorem jack_eq_aeval_toVars (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) (x : Fin n → ℂ) :
    jack D n μ x = aeval x (toVars n (jackFun (1 / D) μ)) := by
  rw [jack, jackPoly_eq_toVars hD]

/-- The coefficients of the Jack polynomial do not depend on the number of variables. -/
theorem jackPoly_stable (hD : 0 < D) (μ : YoungDiagram) : ∃ c : YoungDiagram → ℝ, ∀ n,
    jackPoly D n μ = mSym n μ + ∑ ν ∈ lowerSet μ.card μ, c ν • mSym n ν := by
  obtain ⟨c, hc⟩ := toVars_jackFun (one_div_pos.2 hD) μ
  exact ⟨c, fun n => by rw [jackPoly_eq_toVars hD, hc]⟩

/-- **The evaluation formula** `P_μ(1, …, 1) = F_{μ,D}(nD) / (D^{|μ|} H_μ(D))` for the Jack
polynomial in `n` variables. -/
theorem jackPoly_eval_one (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) :
    aeval (fun _ : Fin n => (1 : ℝ)) (jackPoly D n μ) =
      cellPoly D μ (n * D) / (D ^ μ.card * hook D μ) := by
  rw [jackPoly_eq_toVars hD, jackFun_eval_one hD]

/-- The evaluation formula for the function `jack D n μ` on `ℂⁿ`. -/
theorem jack_one (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) :
    jack D n μ (fun _ => 1) = ((cellPoly D μ (n * D) / (D ^ μ.card * hook D μ) : ℝ) : ℂ) := by
  rw [← jackPoly_eval_one hD, jack, ← Complex.coe_algebraMap,
    ← aeval_algebraMap_apply ℂ (fun _ : Fin n => (1 : ℝ))]
  exact congrArg (fun x : Fin n → ℂ => aeval x (jackPoly D n μ)) (funext fun _ => by simp)

/-- Eq. (55) at an integer rank: `π_μ(s) = P_μ(1, …, 1) F_{μ,D}(s)` with the Jack polynomial in
`n` variables. -/
theorem pivot_eq_jackPoly (hD : 0 < D) (n : ℕ) (s : ℝ) (μ : YoungDiagram) :
    pivot n D μ s = aeval (fun _ : Fin n => (1 : ℝ)) (jackPoly D n μ) * cellPoly D μ s := by
  rw [jackPoly_eq_toVars hD, pivot_nat hD]

/-- **The Pieri formula** `(x_1 + ⋯ + x_n) P_μ = ∑_ν κ(μ, ν) P_ν` for the Jack polynomials in `n`
variables. The sum is over the diagrams `ν ⊃ μ` with one more cell. -/
theorem jackPoly_pieri (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) :
    (∑ i, X i) * jackPoly D n μ = ∑ ν ∈ covers μ, jackEdge (1 / D) μ ν • jackPoly D n ν := by
  have h := congrArg (toVars n) (jack_pieri (one_div_pos.2 hD) μ)
  simp only [map_mul, map_sum, map_smul, toVars_X, ← jackPoly_eq_toVars hD] at h
  simpa [psum] using h

end JackFunctions
