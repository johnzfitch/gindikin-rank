/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 10.2 and 10.3: integral defect
`ν = D(⌈r⌉ - r) ∈ ℤ_{>0}`. Lemma 10.3 (the pivot on the terminal chamber is a product of two
falling factorials), Lemma 10.4 (their common nonnegativity), Theorem 10.5 (the exact locus at
every cutoff), Corollary 10.6 (the all-degree locus) and Corollary 10.7 (the exact stabilization
degree `N_* = ν(k + 1)`).

The falling factorial `x(x-1)...(x-m+1)` is `(descPochhammer ℝ m).eval x`.
-/
import GindikinRank.Stabilize
import GindikinRank.UpperEdge
import Mathlib.RingTheory.Polynomial.Pochhammer

namespace GindikinRank

open Finset

variable {r D s σ : ℝ} {N n k m : ℕ} {μ : YoungDiagram} {c c' c₀ c₁ : ℕ × ℕ}

/-- The falling factorial `x(x-1)...(x-m+1)`. -/
noncomputable def falling (x : ℝ) (m : ℕ) : ℝ := (descPochhammer ℝ m).eval x

lemma falling_eq (x : ℝ) (m : ℕ) : falling x m = ∏ q ∈ range m, (x - q) :=
  descPochhammer_eval_eq_prod_range m x

/-! ### Lemma 10.3 -/

/-- At integral defect a partition that is not rank-null has `λ_{k+1} ≤ ν`. -/
lemma rowLen_le_defect (hD : 0 < D) (hn : defect r D = n) (hμ : rankPoly D μ r ≠ 0) :
    μ.rowLen ⌈r⌉₊ ≤ n := by
  by_contra! h
  refine hμ ((rankPoly_eq_zero_iff_cellPoly hD).2 (cellPoly_eq_zero_iff.2 ⟨(⌈r⌉₊, n), ?_, ?_⟩))
  · exact YoungDiagram.mem_iff_lt_rowLen.2 h
  · rw [rD_eq, hn, root]

lemma prod_row_eq (D x σ : ℝ) (μ : YoungDiagram) (k : ℕ) :
    ∏ c ∈ μ.cells.filter (fun c => c.1 = k), (uval D k c - x) * (uval D k c - σ) =
      falling x (μ.rowLen k) * falling σ (μ.rowLen k) := by
  have h1 : μ.cells.filter (fun c => c.1 = k) = {k} ×ˢ range (μ.rowLen k) := by
    rw [← YoungDiagram.row_eq_prod]; rfl
  rw [h1, prod_product, prod_singleton, falling_eq, falling_eq, ← prod_mul_distrib]
  refine prod_congr rfl fun q _ => ?_
  simp only [uval, sub_self, zero_mul, sub_zero]
  ring

/-- The factor `C_λ(σ)` of Lemma 10.3: the cells outside row `k + 1`, over the denominator. -/
noncomputable def terminalFactor (r D : ℝ) (μ : YoungDiagram) (σ : ℝ) : ℝ :=
  (∏ c ∈ μ.cells.filter (fun c => ¬ c.1 = ⌈r⌉₊),
    (uval D ⌈r⌉₊ c - defect r D) * (uval D ⌈r⌉₊ c - σ)) * (D ^ μ.card * hook D μ)⁻¹

lemma terminal_cell (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) (hn : defect r D = n)
    (hμ : rankPoly D μ r ≠ 0) (hσ : σ ∈ Set.Icc 0 D) (hc : c ∈ μ) (hck : ¬ c.1 = ⌈r⌉₊) :
    0 ≤ (uval D ⌈r⌉₊ c - defect r D) * (uval D ⌈r⌉₊ c - σ) ∧
      (σ < D → 0 < (uval D ⌈r⌉₊ c - defect r D) * (uval D ⌈r⌉₊ c - σ)) := by
  obtain ⟨h1, h2⟩ := defect_pos_lt hD hr hr'
  rcases lt_or_gt_of_ne hck with h | h
  · have h3 := uval_of_lt hD h
    exact ⟨mul_nonneg (by linarith) (by linarith [hσ.2]),
      fun h4 => mul_pos (by linarith) (by linarith)⟩
  · have h3 : c.2 < n := by
      have h4 : (⌈r⌉₊, c.2) ∈ μ := mem_of_le hc ⟨h.le, le_rfl⟩
      exact (YoungDiagram.mem_iff_lt_rowLen.1 h4).trans_le (rowLen_le_defect hD hn hμ)
    have h5 : (c.2 : ℝ) < defect r D := by rw [hn]; exact_mod_cast h3
    have h6 : (⌈r⌉₊ : ℝ) + 1 ≤ c.1 := by exact_mod_cast h
    have h7 : uval D ⌈r⌉₊ c < 0 := by rw [uval]; nlinarith
    have h8 := mul_pos_of_neg_of_neg (show uval D ⌈r⌉₊ c - defect r D < 0 by linarith)
      (show uval D ⌈r⌉₊ c - σ < 0 by linarith [hσ.1])
    exact ⟨h8.le, fun _ => h8⟩

/-- Lemma 10.3: let `ν` be a natural number `n`, let `λ` be outside the rank-null ideal and
`m = λ_{k+1}`. Then `m ≤ ν`, and `π_λ(kD - σ) = C_λ(σ) ν^{\underline m} σ^{\underline m}` for all
`σ`, with `C_λ(σ) > 0` for `0 ≤ σ < D` and `C_λ(D) ≥ 0`. -/
theorem terminal_reduction (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hn : defect r D = n) (hμ : rankPoly D μ r ≠ 0) :
    μ.rowLen ⌈r⌉₊ ≤ n ∧
    (∀ σ, pivot r D μ (⌈r⌉₊ * D - σ) =
      terminalFactor r D μ σ * falling n (μ.rowLen ⌈r⌉₊) * falling σ (μ.rowLen ⌈r⌉₊)) ∧
    (∀ σ ∈ Set.Ico 0 D, 0 < terminalFactor r D μ σ) ∧ 0 ≤ terminalFactor r D μ D := by
  refine ⟨rowLen_le_defect hD hn hμ, fun σ => ?_, fun σ hσ => ?_, ?_⟩
  · rw [pivot_eq, terminalFactor, prod_congr rfl fun c _ => factor_eq r D σ c,
      ← prod_filter_mul_prod_filter_not _ (fun c : ℕ × ℕ => c.1 = ⌈r⌉₊), prod_row_eq, hn]
    ring
  · refine mul_pos (prod_pos fun c hc => ?_) (inv_pos.2 (pivot_den_pos hD μ))
    rw [mem_filter] at hc
    exact (terminal_cell hD hr hr' hn hμ (Set.Ico_subset_Icc_self hσ) hc.1 hc.2).2 hσ.2
  · refine mul_nonneg (prod_nonneg fun c hc => ?_) (inv_pos.2 (pivot_den_pos hD μ)).le
    rw [mem_filter] at hc
    exact (terminal_cell hD hr hr' hn hμ ⟨hD.le, le_rfl⟩ hc.1 hc.2).1

lemma falling_nat_pos (h : m ≤ n) : 0 < falling n m := by
  rw [falling_eq]
  refine prod_pos fun q hq => sub_pos.2 ?_
  exact_mod_cast (mem_range.1 hq).trans_le h

/-- Lemma 10.3: for `0 ≤ σ < D` the sign of the pivot is the sign of `σ^{\underline m}`. -/
theorem terminal_sign (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) (hn : defect r D = n)
    (hμ : rankPoly D μ r ≠ 0) (hσ : σ ∈ Set.Ico 0 D) :
    SignType.sign (pivot r D μ (⌈r⌉₊ * D - σ)) =
      SignType.sign (falling σ (μ.rowLen ⌈r⌉₊)) := by
  obtain ⟨h1, h2, h3, -⟩ := terminal_reduction hD hr hr' hn hμ
  rw [h2, sign_mul, sign_pos (mul_pos (h3 σ hσ) (falling_nat_pos h1)), one_mul]

/-! ### Lemma 10.4 -/

/-- Lemma 10.4: the falling factorials `σ^{\underline m}`, `1 ≤ m ≤ M`, are all nonnegative if and
only if `σ ∈ {0, 1, ..., M - 2} ∪ [M - 1, ∞)`. -/
theorem falling_nonneg_iff {M : ℕ} (hM : 1 ≤ M) :
    {σ : ℝ | ∀ m, 1 ≤ m → m ≤ M → 0 ≤ falling σ m} =
      {σ : ℝ | ∃ j : ℕ, j + 2 ≤ M ∧ σ = j} ∪ Set.Ici ((M : ℝ) - 1) := by
  ext σ
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici]
  constructor
  · intro h
    refine or_iff_not_imp_right.2 fun h1 => ?_
    have h0 : 0 ≤ σ := by simpa [falling_eq] using h 1 le_rfl hM
    refine ⟨⌊σ⌋₊, ?_, ?_⟩
    · have h2 := Nat.floor_le h0
      have h3 : ((⌊σ⌋₊ + 1 : ℕ) : ℝ) < M := by push_cast; linarith
      have : ⌊σ⌋₊ + 1 < M := by exact_mod_cast h3
      omega
    · by_contra h2
      have h3 : (⌊σ⌋₊ : ℝ) < σ := lt_of_le_of_ne (Nat.floor_le h0) (Ne.symm h2)
      have h4 := Nat.lt_floor_add_one σ
      have h5 : ⌊σ⌋₊ + 2 ≤ M := by
        have h6 : ((⌊σ⌋₊ + 1 : ℕ) : ℝ) < M := by push_cast; linarith
        have : ⌊σ⌋₊ + 1 < M := by exact_mod_cast h6
        omega
      refine (h (⌊σ⌋₊ + 2) (by omega) h5).not_gt ?_
      rw [falling_eq, prod_range_succ]
      refine mul_neg_of_pos_of_neg (prod_pos fun q hq => sub_pos.2 ?_) ?_
      · have : q ≤ ⌊σ⌋₊ := Nat.lt_succ_iff.1 (mem_range.1 hq)
        exact lt_of_le_of_lt (by exact_mod_cast this) h3
      · push_cast; linarith
  · rintro (⟨j, hj, rfl⟩ | h) m h1 h2
    · rcases le_or_gt m j with h3 | h3
      · exact (falling_nat_pos h3).le
      · rw [falling_eq, prod_eq_zero (mem_range.2 h3) (sub_self _)]
    · rw [falling_eq]
      refine prod_nonneg fun q hq => sub_nonneg.2 (le_trans ?_ h)
      have : q + 1 ≤ M := (mem_range.1 hq).trans_le h2
      have : ((q + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast this
      push_cast at this; linarith

/-! ### Theorem 10.5 -/

/-- The level `M_N = min(ν, ⌊N/(k+1)⌋)`, eq. (104). -/
def level (n k N : ℕ) : ℕ := min n (N / (k + 1))

lemma rowLen_rect (k q : ℕ) : (rect (k, q)).rowLen k = q + 1 := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_rect]
  exact ⟨fun h => Nat.lt_succ_of_le h.2, fun h => ⟨le_rfl, Nat.le_of_lt_succ h⟩⟩

/-- On the terminal chamber `[(k-1)D, kD]` the locus at cutoff `N` is given by the falling
factorials of order at most `M_N`. -/
lemma mem_locus_terminal (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) (hn : defect r D = n)
    (hσ : σ ∈ Set.Icc 0 D) : ⌈r⌉₊ * D - σ ∈ locus r D N ↔
      ∀ m, 1 ≤ m → m ≤ level n ⌈r⌉₊ N → 0 ≤ falling σ m := by
  obtain ⟨-, h2⟩ := defect_pos_lt hD hr hr'
  constructor
  · intro h m h3 h4
    obtain ⟨h5, h6⟩ := le_min_iff.1 h4
    rcases hσ.2.lt_or_eq with h7 | rfl
    · have hrow : (rect (⌈r⌉₊, m - 1)).rowLen ⌈r⌉₊ = m := by rw [rowLen_rect]; omega
      have hnull : rankPoly D (rect (⌈r⌉₊, m - 1)) r ≠ 0 := by
        rw [ne_eq, (rankNull_principal hD (defect_least_of_nat hD hn)).1, hrow]
        simp only; omega
      have h8 := h (rect (⌈r⌉₊, m - 1)) (by
        rw [card_rect, area, mul_comm]
        simp only [Nat.sub_add_cancel h3]
        exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).1 h6)
      rw [← sign_nonneg_iff, terminal_sign hD hr hr' hn hnull ⟨hσ.1, h7⟩, hrow,
        sign_nonneg_iff] at h8
      exact h8
    · rw [falling_eq]
      refine prod_nonneg fun q hq => sub_nonneg.2 ?_
      have : (q : ℝ) ≤ n := by exact_mod_cast ((mem_range.1 hq).trans_le h5).le
      linarith
  · intro h μ hμ
    by_cases hnull : rankPoly D μ r = 0
    · rw [pivot_eq_zero_of_rankNull hD hnull]
    · obtain ⟨h3, h4, h5, h6⟩ := terminal_reduction hD hr hr' hn hnull
      rw [h4]
      have hC : 0 ≤ terminalFactor r D μ σ := by
        rcases hσ.2.lt_or_eq with h7 | rfl
        · exact (h5 σ ⟨hσ.1, h7⟩).le
        · exact h6
      refine mul_nonneg (mul_nonneg hC (falling_nat_pos h3).le) ?_
      rcases Nat.eq_zero_or_pos (μ.rowLen ⌈r⌉₊) with h7 | h7
      · simp [h7, falling_eq]
      · refine h _ h7 (le_min h3 ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).2 ?_))
        have h8 : (⌈r⌉₊, μ.rowLen ⌈r⌉₊ - 1) ∈ μ :=
          YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
        have h9 := (area_le_card h8).trans hμ
        rw [area, mul_comm] at h9
        simpa only [Nat.sub_add_cancel h7] using h9

/-- Theorem 10.5, the erosion staircase: let the defect `ν = D(⌈r⌉ - r)` be a positive integer
`n`, `k = ⌈r⌉`, and `N ≥ k + 1`. With `M_N = min(ν, ⌊N/(k+1)⌋)`,
`W_N(r, d) = {jD : 0 ≤ j ≤ k-2} ∪ [(k-1)D, kD - M_N + 1] ∪ {kD - j : 0 ≤ j ≤ M_N - 2}`.
Positivity of `ν` follows from `r ∉ ℤ`. -/
theorem staircase (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) (hn : defect r D = n)
    (hN : ⌈r⌉₊ + 1 ≤ N) : locus r D N =
      {s : ℝ | ∃ j : ℕ, j + 2 ≤ ⌈r⌉₊ ∧ s = j * D} ∪
      Set.Icc (((⌈r⌉₊ : ℝ) - 1) * D) (⌈r⌉₊ * D - level n ⌈r⌉₊ N + 1) ∪
      {s : ℝ | ∃ j : ℕ, j + 2 ≤ level n ⌈r⌉₊ N ∧ s = ⌈r⌉₊ * D - j} := by
  obtain ⟨h1, h2⟩ := defect_pos_lt hD hr hr'
  obtain ⟨h3, -, -⟩ := ceil_spec hr hr'
  have hfl : (⌊r⌋₊ : ℝ) = (⌈r⌉₊ : ℝ) - 1 := by rw [h3]; push_cast; ring
  have hn0 : 0 < n := by rw [hn] at h1; exact_mod_cast h1
  have hM1 : 1 ≤ level n ⌈r⌉₊ N :=
    le_min hn0 ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).2 (by simpa using hN))
  have hMn : (level n ⌈r⌉₊ N : ℝ) ≤ n := by exact_mod_cast min_le_left _ _
  rw [hn] at h2
  have hterm : ∀ σ ∈ Set.Icc 0 D, ⌈r⌉₊ * D - σ ∈ locus r D N ↔
      (∃ j : ℕ, j + 2 ≤ level n ⌈r⌉₊ N ∧ σ = j) ∨ (level n ⌈r⌉₊ N : ℝ) - 1 ≤ σ := by
    intro σ hσ
    rw [mem_locus_terminal hD hr hr' hn hσ]
    exact Set.ext_iff.1 (falling_nonneg_iff hM1) σ
  ext s
  constructor
  · intro hs
    rcases locus_subset_Wpre hD hr hr' hN hs with ⟨j, hj, rfl⟩ | h
    · exact .inl (.inl ⟨j, by omega, rfl⟩)
    · rw [hfl] at h
      have h4 : s = ⌈r⌉₊ * D - (⌈r⌉₊ * D - s) := by ring
      rw [h4, hterm _ ⟨by linarith [h.2], by linarith [h.1]⟩] at hs
      rcases hs with ⟨j, hj, h5⟩ | h5
      · exact .inr ⟨j, hj, by linarith⟩
      · exact .inl (.inr ⟨h.1, by linarith⟩)
  · rintro ((⟨j, hj, rfl⟩ | h) | ⟨j, hj, rfl⟩)
    · exact locusInf_subset _ _ _ (grid_mem hD (by omega))
    · have h4 : s = ⌈r⌉₊ * D - (⌈r⌉₊ * D - s) := by ring
      have h5 : (1 : ℝ) ≤ level n ⌈r⌉₊ N := by exact_mod_cast hM1
      rw [h4, hterm _ ⟨by linarith [h.2], by linarith [h.1]⟩]
      exact .inr (by linarith [h.2])
    · have h5 : (j : ℝ) + 2 ≤ level n ⌈r⌉₊ N := by exact_mod_cast hj
      exact (hterm j ⟨by positivity, by linarith⟩).2 (.inl ⟨j, hj, rfl⟩)

/-! ### Corollaries 10.6 and 10.7 -/

lemma level_of_le (hN : n * (k + 1) ≤ N) : level n k N = n :=
  min_eq_left ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).2 hN)

lemma level_eq (h : m * (k + 1) ≤ N) (h' : N < (m + 1) * (k + 1)) (hm : m ≤ n) :
    level n k N = m := by
  have : N / (k + 1) = m := Nat.div_eq_of_lt_le h h'
  rw [level, this, min_eq_right hm]

/-- Corollary 10.7: at integral defect `ν = n` the cutoff `N_* = ν(k + 1)` is stabilizing. -/
theorem stab_integral_defect (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hn : defect r D = n) : Stab r D (n * (⌈r⌉₊ + 1)) := by
  obtain ⟨h1, -⟩ := defect_pos_lt hD hr hr'
  have hn0 : 0 < n := by rw [hn] at h1; exact_mod_cast h1
  have h2 : ⌈r⌉₊ + 1 ≤ n * (⌈r⌉₊ + 1) := Nat.le_mul_of_pos_left _ hn0
  refine stab_iff_eq.2 (Set.Subset.antisymm (fun s hs => ?_) (locusInf_subset _ _ _))
  rw [locusInf_eq_iInter, Set.mem_iInter]
  intro N
  rcases le_total (n * (⌈r⌉₊ + 1)) N with h3 | h3
  · rw [staircase hD hr hr' hn (h2.trans h3), level_of_le h3]
    rwa [staircase hD hr hr' hn h2, level_of_le le_rfl] at hs
  · exact locus_anti r D h3 hs

/-- Corollary 10.6: at integral defect `ν = n`,
`W_∞(r, d) = {jD : 0 ≤ j < ⌊r⌋} ∪ [⌊r⌋D, rD + 1] ∪ {rD + ℓ : 2 ≤ ℓ ≤ ν}`. -/
theorem locusInf_integral_defect (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hn : defect r D = n) : locusInf r D =
      {s : ℝ | ∃ j : ℕ, j < ⌊r⌋₊ ∧ s = j * D} ∪ Set.Icc (⌊r⌋₊ * D) (r * D + 1) ∪
      {s : ℝ | ∃ l : ℕ, 2 ≤ l ∧ l ≤ n ∧ s = r * D + l} := by
  obtain ⟨h1, -⟩ := defect_pos_lt hD hr hr'
  obtain ⟨h3, -, -⟩ := ceil_spec hr hr'
  have hfl : (⌊r⌋₊ : ℝ) = (⌈r⌉₊ : ℝ) - 1 := by rw [h3]; push_cast; ring
  have hn0 : 0 < n := by rw [hn] at h1; exact_mod_cast h1
  have h2 : ⌈r⌉₊ + 1 ≤ n * (⌈r⌉₊ + 1) := Nat.le_mul_of_pos_left _ hn0
  rw [← stab_integral_defect hD hr hr' hn _ le_rfl, staircase hD hr hr' hn h2, level_of_le le_rfl,
    hfl, rD_eq r D, hn]
  congr 1
  · congr 1
    ext s
    exact exists_congr fun j => and_congr_left' (by omega)
  · ext s
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨n - j, by omega, by omega, ?_⟩
      rw [Nat.cast_sub (by omega)]; ring
    · rintro ⟨l, hl, hl', rfl⟩
      refine ⟨n - l, by omega, ?_⟩
      rw [Nat.cast_sub hl']; ring

/-- At a cutoff `N ≤ k` the whole ray `[(k-1)D, ∞)` belongs to the locus. -/
lemma ray_subset_locus (hD : 0 < D) (hr : 0 < r) (hN : N ≤ ⌈r⌉₊) :
    Set.Ici (((⌈r⌉₊ : ℝ) - 1) * D) ⊆ locus r D N := by
  intro s hs
  refine (mem_locus_iff hD).2 fun c hc h => ?_
  have h1 : c.1 + 1 ≤ ⌈r⌉₊ := by
    have : c.1 + 1 ≤ area c := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have h2 : (c.1 : ℝ) ≤ ⌈r⌉₊ - 1 := by
    have : ((c.1 + 1 : ℕ) : ℝ) ≤ ⌈r⌉₊ := by exact_mod_cast h1
    push_cast at this; linarith
  have h3 : root D c ≤ (⌈r⌉₊ - 1) * D := (root_le_row D c).trans (by gcongr)
  have h4 : ((⌈r⌉₊ : ℝ) - 1) * D ≤ r * D := by
    have := (Nat.ceil_lt_add_one hr.le).le
    gcongr; linarith
  rw [Set.uIoo_eq_union] at h
  rcases h with h | h
  · linarith [h.1]
  · rw [Set.mem_Ici] at hs; linarith [h.1]

/-- Corollary 10.7: the locus at the cutoff `N_* - 1` is strictly larger than `W_∞(r, d)`. -/
theorem locus_ssupset_integral_defect (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hn : defect r D = n) : locusInf r D ⊂ locus r D (n * (⌈r⌉₊ + 1) - 1) := by
  obtain ⟨h1, h2⟩ := defect_pos_lt hD hr hr'
  have hn0 : 0 < n := by rw [hn] at h1; exact_mod_cast h1
  refine (Set.ssubset_iff_of_subset (locusInf_subset _ _ _)).2 ?_
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hn0) with h3 | h3
  · -- `ν = 1`: the point `kD + 1` is retained at cutoff `k`
    subst h3
    refine ⟨⌈r⌉₊ * D + 1, ray_subset_locus hD hr (by simp) ?_, fun h => ?_⟩
    · rw [Set.mem_Ici]; linarith
    · have := (locusInf_subset_cap hD hr hr' h).2
      linarith
  · -- `ν ≥ 2`: the point `rD + 3/2` is retained at cutoff `ν(k+1) - 1`
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h4 : 0 < m := by omega
    have h5 : ⌈r⌉₊ + 1 ≤ m * (⌈r⌉₊ + 1) := Nat.le_mul_of_pos_left _ h4
    have h6 : (m + 1) * (⌈r⌉₊ + 1) = m * (⌈r⌉₊ + 1) + (⌈r⌉₊ + 1) := by ring
    have h7 : level (m + 1) ⌈r⌉₊ ((m + 1) * (⌈r⌉₊ + 1) - 1) = m :=
      level_eq (by omega) (by omega) (by omega)
    have hx := rD_eq r D
    have hfl : ((⌈r⌉₊ : ℝ) - 1) * D ≤ r * D := by rw [hx]; linarith
    push_cast at hn
    refine ⟨r * D + 3 / 2, ?_, fun h => ?_⟩
    · rw [staircase hD hr hr' (n := m + 1) (by push_cast; exact hn) (by omega), h7]
      refine .inl (.inr ⟨by linarith, ?_⟩)
      rw [hx, hn]; linarith
    · rw [locusInf_integral_defect hD hr hr' (n := m + 1) (by push_cast; exact hn)] at h
      rcases h with (⟨j, hj, h⟩ | h) | ⟨l, hl, -, h⟩
      · have h8 : (j : ℝ) * D ≤ ⌊r⌋₊ * D := by gcongr
        have h9 : (⌊r⌋₊ : ℝ) * D ≤ r * D := by gcongr; exact Nat.floor_le hr.le
        linarith
      · linarith [h.2]
      · have h8 : (2 : ℝ) ≤ l := by exact_mod_cast hl
        linarith

/-- Corollary 10.7: at integral defect the least stabilizing cutoff is `N_* = ν(k + 1)`. -/
theorem leastCutoff_integral_defect (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hn : defect r D = n) : IsLeast {N | Stab r D N} (n * (⌈r⌉₊ + 1)) := by
  refine ⟨stab_integral_defect hD hr hr' hn, fun N hN => not_lt.1 fun h => ?_⟩
  have h1 : Stab r D (n * (⌈r⌉₊ + 1) - 1) := Stab.mono hN (by omega)
  exact (locus_ssupset_integral_defect hD hr hr' hn).ne (stab_iff_eq.1 h1).symm

/-- Corollary 10.7: between the cutoffs `m(k + 1)` and `(m + 1)(k + 1)` with `1 ≤ m ≤ ν` the locus
does not change, and its band ends at `kD - m + 1`. For `m = 1` it is the initial locus of
Theorem 9.1. -/
theorem staircase_level (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) (hn : defect r D = n)
    (hm : 1 ≤ m) (hmn : m ≤ n) (h : m * (⌈r⌉₊ + 1) ≤ N) (h' : N < (m + 1) * (⌈r⌉₊ + 1)) :
    locus r D N = {s : ℝ | ∃ j : ℕ, j + 2 ≤ ⌈r⌉₊ ∧ s = j * D} ∪
      Set.Icc (((⌈r⌉₊ : ℝ) - 1) * D) (⌈r⌉₊ * D - m + 1) ∪
      {s : ℝ | ∃ j : ℕ, j + 2 ≤ m ∧ s = ⌈r⌉₊ * D - j} := by
  rw [staircase hD hr hr' hn ((Nat.le_mul_of_pos_left _ hm).trans h), level_eq h h' hmn]

/-- Corollary 10.7, the erosion event at level `m`, `2 ≤ m ≤ ν`: from the cutoff `m(k+1) - 1` to
`m(k+1)` the end of the band drops from `kD - m + 2` to `kD - m + 1`, that is, exactly the open
interval between the two is lost, and the old end `kD - m + 2` stays as an isolated point. -/
theorem erosion_event (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) (hn : defect r D = n)
    (hm : 2 ≤ m) (hmn : m ≤ n) :
    locus r D (m * (⌈r⌉₊ + 1)) = locus r D (m * (⌈r⌉₊ + 1) - 1) \
        Set.Ioo (⌈r⌉₊ * D - m + 1) (⌈r⌉₊ * D - m + 2) ∧
      Set.Ioo (⌈r⌉₊ * D - m + 1) (⌈r⌉₊ * D - m + 2) ⊆ locus r D (m * (⌈r⌉₊ + 1) - 1) ∧
      locus r D (m * (⌈r⌉₊ + 1)) ∩ Set.Ioo (⌈r⌉₊ * D - m + 1) (⌈r⌉₊ * D - m + 3) =
        {⌈r⌉₊ * D - m + 2} := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨-, h2⟩ := defect_pos_lt hD hr hr'
  have h6 : (m + 1) * (⌈r⌉₊ + 1) = m * (⌈r⌉₊ + 1) + (⌈r⌉₊ + 1) := by ring
  have h7 : (m + 1 + 1) * (⌈r⌉₊ + 1) = (m + 1) * (⌈r⌉₊ + 1) + (⌈r⌉₊ + 1) := by ring
  rw [staircase_level hD hr hr' hn (by omega) hmn le_rfl (by omega),
    staircase_level hD hr hr' hn (m := m) (by omega) (by omega) (by omega) (by omega)]
  rw [hn] at h2
  have h8 : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hmn
  push_cast at h8 ⊢
  -- the ladder points lie below the band
  have hlad : ∀ j : ℕ, j + 2 ≤ ⌈r⌉₊ → (j : ℝ) * D ≤ ⌈r⌉₊ * D - D - D := by
    intro j hj
    have : ((j + 2 : ℕ) : ℝ) ≤ ⌈r⌉₊ := by exact_mod_cast hj
    push_cast at this; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · ext s
    constructor
    · rintro ((⟨j, hj, rfl⟩ | h) | ⟨j, hj, rfl⟩)
      · exact ⟨.inl (.inl ⟨j, hj, rfl⟩), fun h => by linarith [h.1, hlad j hj]⟩
      · exact ⟨.inl (.inr ⟨h.1, by linarith [h.2]⟩), fun h' => by linarith [h.2, h'.1]⟩
      · have hj' : j ≤ m - 1 := by omega
        refine ⟨?_, fun h => ?_⟩
        · rcases Nat.lt_or_ge (j + 1) m with h9 | h9
          · exact .inr ⟨j, by omega, rfl⟩
          · have h10 : (m : ℝ) = j + 1 := by exact_mod_cast (by omega : m = j + 1)
            exact .inl (.inr ⟨by linarith, by linarith⟩)
        · have : ((j + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega : j + 1 ≤ m)
          push_cast at this
          linarith [h.2]
    · rintro ⟨(⟨j, hj, rfl⟩ | h) | ⟨j, hj, rfl⟩, h'⟩
      · exact .inl (.inl ⟨j, hj, rfl⟩)
      · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at h'
        rcases h' with h' | h'
        · exact .inl (.inr ⟨h.1, by linarith⟩)
        · refine .inr ⟨m - 1, by omega, ?_⟩
          rw [Nat.cast_sub (by omega)]
          push_cast; linarith [h.2]
      · exact .inr ⟨j, by omega, rfl⟩
  · intro s hs
    exact .inl (.inr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  · ext s
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨(⟨j, hj, rfl⟩ | h) | ⟨j, hj, rfl⟩, h1, h3⟩
      · linarith [hlad j hj]
      · linarith [h.2]
      · have h4 : (j : ℝ) < m := by linarith
        have h5 : (m : ℝ) < j + 2 := by linarith
        have h4' : j < m := by exact_mod_cast h4
        have h5' : m < j + 2 := by exact_mod_cast h5
        have h9 : m = j + 1 := by omega
        rw [h9]; push_cast; ring
    · rintro rfl
      refine ⟨.inr ⟨m - 1, by omega, ?_⟩, by linarith, by linarith⟩
      rw [Nat.cast_sub (by omega)]
      push_cast; ring

end GindikinRank
