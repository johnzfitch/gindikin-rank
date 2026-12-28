/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3: the Pieri formula
`p_1 P_μ = ∑_ν κ(μ, ν) P_ν`, the sum over the diagrams `ν` with one cell more than `μ`.

The paper takes the edge weights `κ(μ, ν)` of the Jack graph from the literature and does not write
them out. Here the formula is derived from the Lax operator. Write `w^0 P_μ = ∑ v_i` for the
decomposition into eigenvectors. The second operator `lapW` shows that for a given `ν` at most one
of the numbers `τ_i = ⟨ι v_i, P_ν⟩` is not zero. The commutation relations of `L` with `w` and with
`p_1` give
`G_μ(z) (z - y_i) (z - y_i - α + 1) = G_ν(z) ((z - y_i) (z - y_i - α + 1) - α)` when `τ_i ≠ 0`. This
is the relation between `G_μ` and the function of the diagram with one more cell in row `i`, and the
function determines the diagram (`eq_addCell`).
-/
import JackFunctions.Spectrum

namespace JackFunctions

open Finset MvPolynomial GindikinRank

variable {α : ℝ} {μ ν : YoungDiagram} {i k : ℕ}

/-! ### Diagrams with one more cell -/

open Classical in
/-- The diagram `μ` with one more cell in row `i`; it is `μ` if no cell can be added there. -/
noncomputable def addCell (μ : YoungDiagram) (i : ℕ) : YoungDiagram :=
  if h : Addable μ i then
    { cells := insert (i, μ.rowLen i) μ.cells
      isLowerSet := by
        rintro ⟨a, b⟩ ⟨c, d⟩ hcd hab
        obtain ⟨h1, h2⟩ : c ≤ a ∧ d ≤ b := hcd
        rw [mem_coe, mem_insert, YoungDiagram.mem_cells] at hab ⊢
        rcases hab with hab | hab
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
          rcases h1.lt_or_eq with h3 | rfl
          · exact .inr (YoungDiagram.mem_iff_lt_rowLen.2 (h2.trans_lt (h c h3)))
          · rcases h2.lt_or_eq with h4 | rfl
            · exact .inr (YoungDiagram.mem_iff_lt_rowLen.2 h4)
            · exact .inl rfl
        · exact .inr (μ.up_left_mem h1 h2 hab) }
  else μ

lemma cells_addCell (h : Addable μ i) :
    (addCell μ i).cells = insert (i, μ.rowLen i) μ.cells := by
  rw [addCell, dite_eq_left h]

lemma mem_addCell (h : Addable μ i) {c : ℕ × ℕ} :
    c ∈ addCell μ i ↔ c = (i, μ.rowLen i) ∨ c ∈ μ := by
  rw [← YoungDiagram.mem_cells, cells_addCell h, mem_insert, YoungDiagram.mem_cells]

lemma newCell_notMem (μ : YoungDiagram) (i : ℕ) : (i, μ.rowLen i) ∉ μ.cells := by
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  exact lt_irrefl _

lemma rowLen_addCell (h : Addable μ i) (k : ℕ) :
    (addCell μ i).rowLen k = if k = i then μ.rowLen i + 1 else μ.rowLen k := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_addCell h, YoungDiagram.mem_iff_lt_rowLen]
  split_ifs with h1
  · subst h1; simp only [Prod.mk.injEq, true_and]; omega
  · simp [h1]

lemma card_addCell (h : Addable μ i) : (addCell μ i).card = μ.card + 1 := by
  rw [YoungDiagram.card, cells_addCell h, card_insert_of_notMem (newCell_notMem μ i)]

lemma addCell_inj (hi : Addable μ i) (hk : Addable μ k) (h : addCell μ i = addCell μ k) :
    i = k := by
  by_contra h1
  have h2 := rowLen_addCell hi i
  rw [h, rowLen_addCell hk, ite_eq_right h1, ite_eq_left rfl] at h2
  omega

open Classical in
/-- The diagrams with one cell more than `μ`, see `mem_covers`. -/
noncomputable def covers (μ : YoungDiagram) : Finset YoungDiagram :=
  ((range (μ.colLen 0 + 1)).filter (Addable μ)).image (addCell μ)

lemma addCell_mem_covers (h : Addable μ i) : addCell μ i ∈ covers μ := by
  classical
  exact mem_image_of_mem _ (mem_filter.2 ⟨h.mem_range, h⟩)

lemma exists_of_mem_covers (h : ν ∈ covers μ) : ∃ i, Addable μ i ∧ ν = addCell μ i := by
  classical
  obtain ⟨i, hi, rfl⟩ := mem_image.1 h
  exact ⟨i, (mem_filter.1 hi).2, rfl⟩

theorem mem_covers : ν ∈ covers μ ↔ μ ≤ ν ∧ ν.card = μ.card + 1 := by
  classical
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := exists_of_mem_covers h
    exact ⟨fun c hc => (mem_addCell hi).2 (.inr hc), card_addCell hi⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨⟨i, j⟩, h3, h4⟩ := exists_eq_insert_iff.2
      ⟨YoungDiagram.cells_subset_iff.2 h1, (show μ.cells.card + 1 = ν.cells.card from h2.symm)⟩
    have h5 : ∀ c, c ∈ ν ↔ c = (i, j) ∨ c ∈ μ := fun c => by
      rw [← YoungDiagram.mem_cells, ← h4, mem_insert, YoungDiagram.mem_cells]
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, not_lt] at h3
    have h6 : (i, j) ∈ ν := (h5 _).2 (.inl rfl)
    have h7 : j = μ.rowLen i := by
      refine le_antisymm (not_lt.1 fun h8 => ?_) h3
      rcases (h5 _).1 (ν.up_left_mem le_rfl h8.le h6) with h9 | h9
      · exact h8.ne (Prod.mk.inj h9).2
      · exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.1 h9)
    subst h7
    have h8 : Addable μ i := fun k hk => by
      rcases (h5 _).1 (ν.up_left_mem hk.le le_rfl h6) with h9 | h9
      · exact absurd (Prod.mk.inj h9).1 hk.ne
      · exact YoungDiagram.mem_iff_lt_rowLen.1 h9
    have h9 : ν = addCell μ i := YoungDiagram.ext (by rw [cells_addCell h8, h4])
    exact h9 ▸ addCell_mem_covers h8

lemma sum_covers {M : Type*} [AddCommMonoid M] (μ : YoungDiagram) (f : YoungDiagram → M)
    [DecidablePred (Addable μ)] : ∑ ν ∈ covers μ, f ν =
      ∑ i ∈ (range (μ.colLen 0 + 1)).filter (Addable μ), f (addCell μ i) := by
  classical
  rw [covers]
  convert sum_image fun i hi k hk h => addCell_inj (mem_filter.1 hi).2 (mem_filter.1 hk).2 h

/-- The generating function of the diagram with one more cell. -/
lemma genG_addCell (hα : 0 < α) (h : Addable μ i) : ∃ S : Finset ℝ, ∀ z ∉ S,
    genG α μ z * ((z - yc α μ i) * (z - (yc α μ i + α - 1))) = genG α (addCell μ i) z *
      ((z - yc α μ i) * (z - (yc α μ i + α - 1)) - α) := by
  classical
  set m := μ.colLen 0 + 1 with hm
  have hi : i ∈ range m := h.mem_range
  have h1 : (addCell μ i).colLen 0 ≤ m := not_lt.1 fun h2 => by
    have h3 := YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 h2)
    rw [rowLen_addCell h, ite_eq_right (mem_range.1 hi).ne', rowLen_eq_zero le_rfl
      (Nat.le_succ _)] at h3
    exact lt_irrefl _ h3
  have h2 : ∀ k, yc α (addCell μ i) k = if k = i then yc α μ i + α else yc α μ k := fun k => by
    rw [yc, rowLen_addCell h]
    split_ifs with h3
    · subst h3; rw [yc]; push_cast; ring
    · rfl
  refine ⟨poles α μ m ∪ poles α (addCell μ i) m, fun z hz => ?_⟩
  rw [notMem_union] at hz
  have h3 := ne_of_notMem_poles hz.1 (mem_range.1 hi).le
  have h4 := ne_of_notMem_poles hz.2 (mem_range.1 hi).le
  have h5 := ne_of_notMem_poles hz.1 (le_refl m)
  rw [yc_of_le (show μ.colLen 0 ≤ m from Nat.le_succ _), sub_neg_eq_add] at h5
  rw [h2, ite_eq_left rfl] at h4
  have h6 : ∏ k ∈ (range m).erase i, (z - yc α (addCell μ i) k + 1) / (z - yc α (addCell μ i) k) =
      ∏ k ∈ (range m).erase i, (z - yc α μ k + 1) / (z - yc α μ k) := prod_congr rfl fun k hk => by
    rw [h2 k, ite_eq_right (ne_of_mem_erase hk)]
  rw [genG_eq_of_le hα (m := m) (Nat.le_succ _) hz.1, genG_eq_of_le hα h1 hz.2,
    ← mul_prod_erase _ _ hi, ← mul_prod_erase _ (fun j => (z - yc α (addCell μ i) j + 1) / _) hi,
    h6, h2, ite_eq_left rfl]
  generalize ∏ k ∈ (range m).erase i, (z - yc α μ k + 1) / (z - yc α μ k) = p
  field_simp
  ring

/-! ### The scalar products of the eigenvectors -/

lemma lap_jackFun (hα : 0 < α) (μ : YoungDiagram) :
    lap α (jackFun α μ) = mCoeff μ (lap α (jackFun α μ)) • jackFun α μ := ham_jackFun hα _ μ

lemma lap_symm (α : ℝ) (f g : SymF) : zForm α (lap α f) g = zForm α f (lap α g) :=
  ham_symm α _ f g

lemma lap_iota_vec (hα : 0 < α) (hk : k ∈ range (μ.colLen 0 + 1)) : lap α (iota (vec α μ k)) =
    (mCoeff μ (lap α (jackFun α μ)) + yc α μ k) • iota (vec α μ k) := by
  have h1 : lapW α (vec α μ k) = mCoeff μ (lap α (jackFun α μ)) • vec α μ k := by
    rw [vec, lapW_aeval hα, lapW_C]
    conv_lhs => rw [lap_jackFun hα]
    rw [← Polynomial.smul_C, map_smul]
  rw [lap_iota hα.ne', h1, lax_vec hα hk, ← add_smul, iota_smul]

/-- For given `ν` at most one of the numbers `⟨ι v_i, P_ν⟩` is not zero. -/
lemma tau_unique (hα : 0 < α) (hi : i ∈ range (μ.colLen 0 + 1))
    (hk : k ∈ range (μ.colLen 0 + 1)) (h1 : zForm α (iota (vec α μ i)) (jackFun α ν) ≠ 0)
    (h2 : zForm α (iota (vec α μ k)) (jackFun α ν) ≠ 0) : i = k := by
  have h3 : ∀ j ∈ range (μ.colLen 0 + 1), zForm α (iota (vec α μ j)) (jackFun α ν) ≠ 0 →
      mCoeff μ (lap α (jackFun α μ)) + yc α μ j = mCoeff ν (lap α (jackFun α ν)) :=
    fun j hj h4 => by
      have h5 := lap_symm α (iota (vec α μ j)) (jackFun α ν)
      rw [lap_iota_vec hα hj, lap_jackFun hα ν, map_smul, map_smul, LinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul] at h5
      exact mul_right_cancel₀ h4 h5
  exact (yc_strictAnti hα μ).injective (by linarith [h3 i hi h1, h3 k hk h2])

lemma sum_iota_vec (hα : 0 < α) (μ : YoungDiagram) :
    ∑ k ∈ range (μ.colLen 0 + 1), iota (vec α μ k) = X 0 * jackFun α μ := by
  rw [← map_sum, sum_vec hα, iota_C]

/-- `(y'_q - y_k - α + 1) ⟨w v_k, v'_q⟩ = c'_q ⟨ι v_k, P_ν⟩`. -/
lemma wForm_X_vec (hα : 0 < α) (hk : k ∈ range (μ.colLen 0 + 1)) {q : ℕ}
    (hq : q ∈ range (ν.colLen 0 + 1)) : (yc α ν q - (yc α μ k + α - 1)) *
      wForm α (Polynomial.X * vec α μ k) (vec α ν q) =
        weight α ν q * zForm α (iota (vec α μ k)) (jackFun α ν) := by
  have h := lax_symm α (Polynomial.X * vec α μ k) (vec α ν q)
  rw [lax_w_mul, lax_vec hα hk, lax_vec hα hq, map_add, map_add, LinearMap.add_apply,
    LinearMap.add_apply, wForm_C, coeff_zero_vec hα, mul_smul_comm, map_smul, map_smul, map_smul,
    map_smul, LinearMap.smul_apply, LinearMap.smul_apply] at h
  simp only [smul_eq_mul] at h
  linear_combination -h

lemma sum_wForm_X_vec (hα : 0 < α) (F : Polynomial SymF) :
    ∑ q ∈ range (ν.colLen 0 + 1), wForm α (Polynomial.X * F) (vec α ν q) = 0 := by
  rw [← map_sum, sum_vec hα, wForm_comm, wForm_C, Polynomial.coeff_X_mul_zero, map_zero]

/-- If `⟨ι v_k, P_ν⟩ = 0`, then `⟨w v_k, v'_q⟩ = 0` for all `q`. -/
lemma wForm_X_vec_eq_zero (hα : 0 < α) (hk : k ∈ range (μ.colLen 0 + 1))
    (h : zForm α (iota (vec α μ k)) (jackFun α ν) = 0) {q : ℕ}
    (hq : q ∈ range (ν.colLen 0 + 1)) :
    wForm α (Polynomial.X * vec α μ k) (vec α ν q) = 0 := by
  have h1 : ∀ p ∈ range (ν.colLen 0 + 1), (yc α ν p - (yc α μ k + α - 1)) *
      wForm α (Polynomial.X * vec α μ k) (vec α ν p) = 0 := fun p hp => by
    rw [wForm_X_vec hα hk hp, h, mul_zero]
  by_contra h2
  have h3 := (mul_eq_zero.1 (h1 q hq)).resolve_right h2
  have h4 := sum_wForm_X_vec (ν := ν) hα (vec α μ k)
  rw [sum_eq_single_of_mem q hq fun p hp hne => (mul_eq_zero.1 (h1 p hp)).resolve_left fun h5 =>
    hne ((yc_strictAnti hα ν).injective (by linarith))] at h4
  exact h2 h4

/-- `(y'_q - y_k) ⟨p_1 v_k, v'_q⟩ = α ⟨w v_k, v'_q⟩`. -/
lemma wForm_p_vec (hα : 0 < α) (hk : k ∈ range (μ.colLen 0 + 1)) {q : ℕ}
    (hq : q ∈ range (ν.colLen 0 + 1)) : (yc α ν q - yc α μ k) *
      wForm α (Polynomial.C (X 0) * vec α μ k) (vec α ν q) =
        α * wForm α (Polynomial.X * vec α μ k) (vec α ν q) := by
  have h := lax_symm α (Polynomial.C (X 0) * vec α μ k) (vec α ν q)
  rw [lax_X_mul, lax_vec hα hk, lax_vec hα hq, map_add, LinearMap.add_apply, mul_smul_comm,
    map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply] at h
  simp only [smul_eq_mul, Nat.cast_zero, zero_add, mul_one, pow_one] at h
  linear_combination -h

lemma sum_wForm_p_vec (hα : 0 < α) (k : ℕ) :
    ∑ q ∈ range (ν.colLen 0 + 1), wForm α (Polynomial.C (X 0) * vec α μ k) (vec α ν q) =
      weight α μ k * zForm α (X 0 * jackFun α μ) (jackFun α ν) := by
  rw [← map_sum, sum_vec hα, wForm_comm, wForm_C, Polynomial.coeff_C_mul, coeff_zero_vec hα,
    mul_smul_comm, map_smul, smul_eq_mul, zForm_comm]

lemma sum_wForm_p_vec' (hα : 0 < α) (q : ℕ) :
    ∑ k ∈ range (μ.colLen 0 + 1), wForm α (Polynomial.C (X 0) * vec α μ k) (vec α ν q) =
      weight α ν q * zForm α (X 0 * jackFun α μ) (jackFun α ν) := by
  rw [← LinearMap.sum_apply, ← map_sum, ← mul_sum, sum_vec hα, ← map_mul, wForm_C,
    coeff_zero_vec hα, map_smul, smul_eq_mul]

lemma zForm_X_mul_jackFun (hα : 0 < α) (hi : i ∈ range (μ.colLen 0 + 1))
    (h : zForm α (iota (vec α μ i)) (jackFun α ν) ≠ 0) :
    zForm α (X 0 * jackFun α μ) (jackFun α ν) =
      zForm α (iota (vec α μ i)) (jackFun α ν) := by
  rw [← sum_iota_vec hα, map_sum, LinearMap.sum_apply]
  exact sum_eq_single_of_mem i hi fun k hk hne => by_contra fun h1 =>
    hne (tau_unique hα hk hi h1 h)

/-- The relation between `G_μ` and `G_ν` when `⟨ι v_i, P_ν⟩ ≠ 0`. -/
lemma genG_of_tau (hα : 0 < α) (hi : i ∈ range (μ.colLen 0 + 1))
    (h : zForm α (iota (vec α μ i)) (jackFun α ν) ≠ 0) {z : ℝ}
    (hz : z ∉ poles α μ (μ.colLen 0)) (hz' : z ∉ poles α ν (ν.colLen 0)) :
    genG α μ z * ((z - yc α μ i) * (z - (yc α μ i + α - 1))) =
      genG α ν z * ((z - yc α μ i) * (z - (yc α μ i + α - 1)) - α) := by
  set τ := zForm α (iota (vec α μ i)) (jackFun α ν)
  set y := yc α μ i
  set b := y + α - 1
  set s : ℕ → ℕ → ℝ := fun k q => wForm α (Polynomial.X * vec α μ k) (vec α ν q)
  set t : ℕ → ℕ → ℝ := fun k q => wForm α (Polynomial.C (X 0) * vec α μ k) (vec α ν q)
  have hy : ∀ k ∈ range (μ.colLen 0 + 1), z - yc α μ k ≠ 0 := fun k hk =>
    ne_of_notMem_poles hz (Nat.lt_succ_iff.1 (mem_range.1 hk))
  have hy' : ∀ q ∈ range (ν.colLen 0 + 1), z - yc α ν q ≠ 0 := fun q hq =>
    ne_of_notMem_poles hz' (Nat.lt_succ_iff.1 (mem_range.1 hq))
  have hT := zForm_X_mul_jackFun hα hi h
  have h1 : ∑ k ∈ range (μ.colLen 0 + 1), ∑ q ∈ range (ν.colLen 0 + 1), t k q / (z - yc α ν q) =
      τ * genG α ν z := by
    rw [sum_comm, genG, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_div, sum_wForm_p_vec' hα, hT]; ring
  have h2 : ∑ k ∈ range (μ.colLen 0 + 1), ∑ q ∈ range (ν.colLen 0 + 1), t k q / (z - yc α μ k) =
      τ * genG α μ z := by
    rw [genG, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_div, sum_wForm_p_vec hα, hT]; ring
  have h3 : ∑ k ∈ range (μ.colLen 0 + 1), ∑ q ∈ range (ν.colLen 0 + 1),
      (t k q / (z - yc α ν q) - t k q / (z - yc α μ k)) =
        α / (z - y) * ∑ q ∈ range (ν.colLen 0 + 1), s i q / (z - yc α ν q) := by
    have h4 : ∀ k ∈ range (μ.colLen 0 + 1), ∀ q ∈ range (ν.colLen 0 + 1),
        t k q / (z - yc α ν q) - t k q / (z - yc α μ k) =
          α / (z - yc α μ k) * (s k q / (z - yc α ν q)) := fun k hk q hq => by
      have h5 : (yc α ν q - yc α μ k) * t k q = α * s k q := wForm_p_vec hα hk hq
      have h6 := hy k hk
      have h7 := hy' q hq
      field_simp
      linear_combination h5
    rw [sum_eq_single_of_mem i hi fun k hk hne => sum_eq_zero fun q hq => by
      rw [h4 k hk q hq, show s k q = 0 from wForm_X_vec_eq_zero hα hk (by_contra fun h5 =>
        hne (tau_unique hα hk hi h5 h)) hq, zero_div, mul_zero], mul_sum]
    exact sum_congr rfl fun q hq => h4 i hi q hq
  have h5 : (z - b) * ∑ q ∈ range (ν.colLen 0 + 1), s i q / (z - yc α ν q) =
      τ * genG α ν z := by
    have h6 : ∑ q ∈ range (ν.colLen 0 + 1), s i q = 0 := sum_wForm_X_vec hα _
    rw [← zero_add (τ * _), ← h6, genG, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    have h7 : (yc α ν q - b) * s i q = weight α ν q * τ := wForm_X_vec hα hi hq
    have h8 := hy' q hq
    field_simp
    linear_combination h7
  simp only [sum_sub_distrib] at h3
  rw [h1, h2] at h3
  have h6 := hy i hi
  refine mul_left_cancel₀ h ?_
  rw [div_mul_eq_mul_div, eq_div_iff h6] at h3
  linear_combination (-(z - b)) * h3 - α * h5

/-- `⟨ι v_i, P_ν⟩ ≠ 0` only if `ν` is the diagram `μ` with one more cell in row `i`. -/
theorem eq_addCell (hα : 0 < α) (hi : i ∈ range (μ.colLen 0 + 1))
    (h : zForm α (iota (vec α μ i)) (jackFun α ν) ≠ 0) : Addable μ i ∧ ν = addCell μ i := by
  classical
  have h1 : Addable μ i := by
    by_contra h2
    rw [vec_eq_zero hα hi (weight_eq_zero hα hi h2), map_zero, map_zero] at h
    exact h rfl
  refine ⟨h1, ?_⟩
  obtain ⟨S, hS⟩ := genG_addCell hα h1
  refine eq_of_genG hα (S ∪ (poles α μ (μ.colLen 0) ∪ (poles α ν (ν.colLen 0) ∪
    {yc α μ i + α, yc α μ i - 1}))) fun z hz => ?_
  simp only [notMem_union, mem_insert, mem_singleton, not_or] at hz
  obtain ⟨h2, h3, h4, h5, h6⟩ := hz
  have h7 : (z - yc α μ i) * (z - (yc α μ i + α - 1)) - α ≠ 0 := by
    rw [show (z - yc α μ i) * (z - (yc α μ i + α - 1)) - α =
      (z - (yc α μ i + α)) * (z - (yc α μ i - 1)) by ring]
    exact mul_ne_zero (sub_ne_zero.2 h5) (sub_ne_zero.2 h6)
  exact mul_right_cancel₀ h7 ((genG_of_tau hα hi h h3 h4).symm.trans (hS z h2))

/-! ### The Pieri formula -/

/-- The weight `κ(μ, ν)` of an edge of the Jack graph: the coefficient of `P_ν` in `p_1 P_μ`. -/
noncomputable def jackEdge (α : ℝ) (μ ν : YoungDiagram) : ℝ :=
  zForm α (X 0 * jackFun α μ) (jackFun α ν) / zForm α (jackFun α ν) (jackFun α ν)

/-- `ι v_i = κ(μ, ν) P_ν`, where `ν` is `μ` with one more cell in row `i`. -/
theorem iota_vec (hα : 0 < α) (h : Addable μ i) :
    iota (vec α μ i) = jackEdge α μ (addCell μ i) • jackFun α (addCell μ i) := by
  refine sub_eq_zero.1 (eq_zero_of_forall_jackFun hα fun ν => ?_)
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  by_cases h1 : ν = addCell μ i
  · subst h1
    rw [jackEdge, div_mul_cancel₀ _ (normSq_pos hα _).ne']
    by_cases h2 : zForm α (iota (vec α μ i)) (jackFun α (addCell μ i)) = 0
    · rw [h2, zero_sub, neg_eq_zero, ← sum_iota_vec hα, map_sum, LinearMap.sum_apply]
      refine sum_eq_zero fun k hk => by_contra fun h3 => ?_
      obtain ⟨h4, h5⟩ := eq_addCell hα hk h3
      exact h3 (addCell_inj h h4 h5 ▸ h2)
    · rw [zForm_X_mul_jackFun hα h.mem_range h2, sub_self]
  · rw [jackFun_orthogonal hα (Ne.symm h1), mul_zero, sub_zero]
    exact by_contra fun h2 => h1 (eq_addCell hα h.mem_range h2).2

/-- **The Pieri formula** `p_1 P_μ = ∑_ν κ(μ, ν) P_ν` for the Jack symmetric functions. The sum is
over the diagrams `ν ⊃ μ` with one more cell. -/
theorem jack_pieri (hα : 0 < α) (μ : YoungDiagram) :
    X 0 * jackFun α μ = ∑ ν ∈ covers μ, jackEdge α μ ν • jackFun α ν := by
  classical
  rw [sum_covers, ← sum_iota_vec hα, sum_filter]
  refine sum_congr rfl fun i hi => ?_
  split_ifs with h
  · exact iota_vec hα h
  · rw [vec_eq_zero hα hi (weight_eq_zero hα hi h), map_zero]

end JackFunctions
