/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 9.4: erosion of the band at its upper
edge `kD`, `k = ⌈r⌉`, in terms of the defect `ν = D(k - r)`. Lemma 9.8 (signs of the factors just
below the edge), Theorem 9.9 (the lattice-gap criterion) and Proposition 9.10 (the exact
criterion).

For a cell in row `i = k + 1 + t` put `u = j - 1 - tD`. Its two factors at `s = kD - ε` are
`u - ν` (up to the factor `D`) and `u - ε`.
-/
import GindikinRank.Ladder
import GindikinRank.RankNull
import Mathlib.Basic.Sign.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

namespace GindikinRank

open Finset Filter Topology

variable {r D s ε : ℝ} {N k : ℕ} {μ : YoungDiagram} {c c' c₀ c₁ : ℕ × ℕ}

/-- The defect `ν = D(⌈r⌉ - r)`, eq. (76). -/
noncomputable def defect (r D : ℝ) : ℝ := D * (⌈r⌉₊ - r)

lemma defect_pos_lt (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    0 < defect r D ∧ defect r D < D := by
  obtain ⟨h1, h2, h3⟩ := ceil_spec hr hr'
  have h4 : ((⌈r⌉₊ : ℕ) : ℝ) = ⌊r⌋₊ + 1 := by rw [h1]; push_cast; rfl
  rw [defect, h4]
  constructor
  · exact mul_pos hD (by linarith)
  · nlinarith

lemma rD_eq (r D : ℝ) : r * D = ⌈r⌉₊ * D - defect r D := by rw [defect]; ring

/-- The number `u(c) = j - 1 - tD` of a cell in row `k + 1 + t`, extended to all rows. -/
def uval (D : ℝ) (k : ℕ) (c : ℕ × ℕ) : ℝ := c.2 - (c.1 - k) * D

lemma sub_root_eq (D x : ℝ) (k : ℕ) (c : ℕ × ℕ) : k * D - x - root D c = uval D k c - x := by
  rw [root, uval]; ring

lemma uval_of_lt (hD : 0 < D) (h : c.1 < k) : D ≤ uval D k c := by
  have h1 : (c.1 : ℝ) + 1 ≤ k := by exact_mod_cast h
  have h2 : (0 : ℝ) ≤ c.2 := by positivity
  rw [uval]; nlinarith

lemma factor_eq (r D ε : ℝ) (c : ℕ × ℕ) :
    (r * D - root D c) * (⌈r⌉₊ * D - ε - root D c) =
      (uval D ⌈r⌉₊ c - defect r D) * (uval D ⌈r⌉₊ c - ε) := by
  rw [rD_eq r D, sub_root_eq, sub_root_eq]

/-! ### Lemma 9.8 -/

/-- Lemma 9.8: a cell `(k + 1 + t, j)` has rank factor `(u - ν)/D` and spectral factor `u - ε`,
where `u = j - 1 - tD`. -/
theorem upper_factors (hD : 0 < D) (r ε : ℝ) (t q : ℕ) :
    r - (⌈r⌉₊ + t : ℕ) + 1 / D * q = ((q - t * D) - defect r D) / D ∧
      ⌈r⌉₊ * D - ε - root D (⌈r⌉₊ + t, q) = (q - t * D) - ε := by
  constructor
  · rw [defect]; push_cast; field_simp; ring
  · rw [root]; push_cast; ring

/-- Lemma 9.8: for `0 < ε < D` the cells in rows `i ≤ k` have positive factors. -/
theorem upper_rows_pos (hD : 0 < D) (hε : ε < D) (hc : c.1 < ⌈r⌉₊) :
    0 < r - c.1 + 1 / D * c.2 ∧ 0 < ⌈r⌉₊ * D - ε - root D c := by
  constructor
  · have h1 : (c.1 : ℝ) < r := Nat.lt_ceil.1 hc
    have : 0 ≤ 1 / D * (c.2 : ℝ) := by positivity
    linarith
  · rw [sub_root_eq]; linarith [uval_of_lt hD hc]

/-- Lemma 9.8, the sign rule: let `ε` be smaller than `D` and than every positive `u(c)` occurring
in `λ`. Then a cell `c` of `λ` contributes factors of opposite sign exactly when
`0 < j - 1 - tD < ν`, and it is rank-null exactly when `j - 1 - tD = ν`. -/
theorem upper_sign_rule (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) (h0 : 0 < ε)
    (hε : ε < D) (hμ : ∀ c ∈ μ, 0 < uval D ⌈r⌉₊ c → ε < uval D ⌈r⌉₊ c) (hc : c ∈ μ) :
    ((r * D - root D c) * (⌈r⌉₊ * D - ε - root D c) < 0 ↔
      ∃ t : ℕ, c.1 = ⌈r⌉₊ + t ∧ 0 < (c.2 : ℝ) - t * D ∧ (c.2 : ℝ) - t * D < defect r D) ∧
    (root D c = r * D ↔ ∃ t : ℕ, c.1 = ⌈r⌉₊ + t ∧ (c.2 : ℝ) - t * D = defect r D) := by
  obtain ⟨h1, h2⟩ := defect_pos_lt hD hr hr'
  rw [factor_eq, ← sub_eq_zero, ← neg_eq_zero, neg_sub, rD_eq r D, sub_root_eq, sub_eq_zero]
  rcases lt_or_ge c.1 ⌈r⌉₊ with h | h
  · have h3 := uval_of_lt hD h
    constructor
    · refine iff_of_false (not_lt.2 (mul_nonneg ?_ ?_)) ?_
      · linarith
      · linarith
      · rintro ⟨t, h4, -⟩; omega
    · refine iff_of_false (by linarith) ?_
      rintro ⟨t, h4, -⟩; omega
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
    have h3 : uval D ⌈r⌉₊ c = c.2 - t * D := by rw [uval, ht]; push_cast; ring
    have h4 : ∀ P : ℕ → Prop, (∃ t' : ℕ, c.1 = ⌈r⌉₊ + t' ∧ P t') ↔ P t := fun P =>
      ⟨fun ⟨t', h5, h6⟩ => by obtain rfl : t' = t := by omega
                              exact h6, fun h5 => ⟨t, ht, h5⟩⟩
    rw [h4 fun t => 0 < (c.2 : ℝ) - t * D ∧ (c.2 : ℝ) - t * D < defect r D,
      h4 fun t => (c.2 : ℝ) - t * D = defect r D, ← h3]
    refine ⟨?_, Iff.rfl⟩
    rw [mul_neg_iff]
    constructor
    · rintro (⟨h5, h6⟩ | ⟨h5, h6⟩)
      · have := hμ c hc (by linarith); linarith
      · exact ⟨by linarith, by linarith⟩
    · rintro ⟨h5, h6⟩
      exact .inr ⟨by linarith, by linarith [hμ c hc h5]⟩

/-! ### Theorem 9.9 -/

/-- Condition (92): no interval `(tD, tD + ν)`, `t ≥ 0`, contains an integer. -/
def NoLattice (D ν : ℝ) : Prop := ∀ t : ℕ, ∀ m : ℤ, (m : ℝ) ∉ Set.Ioo (t * D) (t * D + ν)

lemma NoLattice.uval (h : NoLattice D (defect r D)) (hc : ⌈r⌉₊ ≤ c.1) :
    uval D ⌈r⌉₊ c ≤ 0 ∨ defect r D ≤ uval D ⌈r⌉₊ c := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hc
  have h3 : GindikinRank.uval D ⌈r⌉₊ c = c.2 - t * D := by
    rw [GindikinRank.uval, ht]; push_cast; ring
  have h4 := h t c.2
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt, Int.cast_natCast] at h4
  rw [h3]
  exact h4.imp (fun h => by linarith) fun h => by linarith

/-- Theorem 9.9: under condition (92) no cell separates `rD` from a point of `[rD, kD]`. -/
lemma gap_factor (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (h : NoLattice D (defect r D)) (hs : s ∈ Set.Icc (r * D) (⌈r⌉₊ * D)) (c : ℕ × ℕ) :
    root D c ∉ Set.uIoo (r * D) s := by
  obtain ⟨h1, h2⟩ := defect_pos_lt hD hr hr'
  rw [Set.uIoo_of_le hs.1]
  rintro ⟨h3, h4⟩
  have h5 := (sub_root_eq D (defect r D) ⌈r⌉₊ c)
  have h6 := (sub_root_eq D 0 ⌈r⌉₊ c)
  rw [← rD_eq] at h5
  rcases lt_or_ge c.1 ⌈r⌉₊ with h7 | h7
  · linarith [uval_of_lt hD h7]
  · rcases h.uval h7 with h8 | h8 <;> linarith [hs.2]

/-- Theorem 9.9, eq. (94): condition (92) protects the upper half-band,
`[rD, kD] ⊆ W_∞(r, d)`. -/
theorem gap_band (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (h : NoLattice D (defect r D)) : Set.Icc (r * D) (⌈r⌉₊ * D) ⊆ locusInf r D :=
  fun _ hs _ => pivot_nonneg_of hD fun c _ hc => (gap_factor hD hr hr' h hs c hc).elim

/-- Theorem 9.9, eq. (93): the same at every cutoff. -/
theorem gap_band_cutoff (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (h : NoLattice D (defect r D)) (N : ℕ) : Set.Icc (r * D) (⌈r⌉₊ * D) ⊆ locus r D N :=
  (gap_band hD hr hr' h).trans (locusInf_subset r D N)

/-- Theorem 9.9: under condition (92) every pivot outside the rank-null ideal is positive for
`rD < s < kD`. -/
theorem gap_band_pos (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (h : NoLattice D (defect r D)) (hs : s ∈ Set.Ioo (r * D) (⌈r⌉₊ * D))
    (hμ : rankPoly D μ r ≠ 0) : 0 < pivot r D μ s := by
  refine lt_of_le_of_ne (gap_band hD hr hr' h (Set.Ioo_subset_Icc_self hs) μ) (Ne.symm ?_)
  rw [ne_eq, pivot_eq_zero_iff hD]
  rintro ⟨c, hc, h1 | h1⟩
  · exact hμ ((rankPoly_eq_zero_iff_cellPoly hD).2 (cellPoly_eq_zero_iff.2 ⟨c, hc, h1⟩))
  · refine gap_factor hD hr hr' h (s := ⌈r⌉₊ * D) ⟨(hs.1.trans hs.2).le, le_rfl⟩ c ?_
    rw [h1, Set.uIoo_of_lt (hs.1.trans hs.2)]; exact hs

/-- Theorem 9.9, eq. (95): for `D = a/b` in lowest terms, condition (92) holds if and only if
`ν ≤ 1/b`. -/
theorem noLattice_rat {a b : ℕ} {ν : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    NoLattice ((a : ℝ) / b) ν ↔ ν ≤ 1 / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · intro h
    by_contra! h1
    obtain ⟨c, hc⟩ : ((-1 : ℤ) : ℝ) / b ∈ contentSet ((a : ℝ) / b) := by
      rw [contentSet_rat ha hb hab]; exact ⟨-1, rfl⟩
    have h2 : (c.2 : ℝ) = c.1 * ((a : ℝ) / b) + 1 / b := by
      rw [root] at hc; push_cast at hc; rw [neg_div] at hc; linarith
    refine h c.1 c.2 ⟨?_, ?_⟩
    · rw [Int.cast_natCast, h2]; linarith [one_div_pos.2 hb']
    · rw [Int.cast_natCast, h2]; linarith
  · rintro h t m ⟨h1, h2⟩
    have h3 : (0 : ℝ) < (m * b - t * a : ℤ) := by
      push_cast; rw [← mul_div_assoc, div_lt_iff₀ hb'] at h1; linarith
    have h4 : (1 : ℝ) ≤ (m * b - t * a : ℤ) := by exact_mod_cast h3
    have h5 : (m : ℝ) < (t * a + 1) / b := by rw [add_div, mul_div_assoc]; linarith
    rw [lt_div_iff₀ hb'] at h5
    push_cast at h4; linarith

/-- Theorem 9.9: for irrational `D` condition (92) fails for every `ν > 0`. -/
theorem not_noLattice_irrational {ν : ℝ} (hD : 0 < D) (h : Irrational D) (hν : 0 < ν) :
    ¬ NoLattice D ν := by
  intro h1
  obtain ⟨c, -, h2, h3⟩ := exists_root_near hD h (neg_lt_zero.2 hν) 0
  rw [root] at h2 h3
  exact h1 c.1 c.2 ⟨by rw [Int.cast_natCast]; linarith, by rw [Int.cast_natCast]; linarith⟩

lemma noLattice_int {D : ℕ} {ν : ℝ} (hD : 0 < D) : NoLattice (D : ℝ) ν ↔ ν ≤ 1 := by
  have := noLattice_rat (ν := ν) hD one_pos (Nat.coprime_one_right D)
  simpa using this

/-- Theorem 9.9 (i): for `D ∈ ℤ_{>0}` and `ν < 1` every pivot outside the rank-null ideal is
positive for `rD < s < kD`. -/
theorem gap_int_lt {D : ℕ} (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hν : defect r D < 1) (hs : s ∈ Set.Ioo (r * D) (⌈r⌉₊ * D)) (hμ : rankPoly D μ r ≠ 0) :
    0 < pivot r D μ s :=
  gap_band_pos (by exact_mod_cast hD) hr hr' ((noLattice_int hD).2 hν.le) hs hμ

/-- Theorem 9.9 (ii): for `D ∈ ℤ_{>0}` and `ν = 1` the rectangle `(2^{k+1})` is rank-null and the
upper half-band `[rD, kD]` lies in `W_∞(r, d)`. -/
theorem gap_int_eq {D : ℕ} (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hν : defect r D = 1) : rankPoly D (rect (⌈r⌉₊, 1)) r = 0 ∧
      Set.Icc (r * D) (⌈r⌉₊ * D) ⊆ locusInf r D := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨?_, gap_band hD' hr hr' ((noLattice_int hD).2 hν.le)⟩
  rw [rankPoly_eq_zero_iff_cellPoly hD', cellPoly_eq_zero_iff]
  refine ⟨(⌈r⌉₊, 1), mem_rect.2 le_rfl, ?_⟩
  rw [rD_eq, hν, root]; push_cast; ring

/-- Theorem 9.9 (iii): if `ν > 1`, the rectangle `(2^{k+1})` has a negative pivot at `kD - ε` for
every `0 < ε < 1`. The paper takes `D ∈ ℤ_{>0}`; this is not needed. -/
theorem erode_of_one_lt (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) (hν : 1 < defect r D)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) : pivot r D (rect (⌈r⌉₊, 1)) (⌈r⌉₊ * D - ε) < 0 := by
  obtain ⟨h1, h2⟩ := defect_pos_lt hD hr hr'
  have h3 : uval D ⌈r⌉₊ (⌈r⌉₊, 1) = 1 := by simp [uval]
  refine pivot_rect_neg hD ?_ fun x hx hne => ?_
  · rw [← mul_neg_iff_mem_uIoo, factor_eq, h3]
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith [hε.2])
  · rw [factor_eq]
    rcases lt_or_ge x.1 ⌈r⌉₊ with h | h
    · have h4 := uval_of_lt hD h
      exact mul_pos (by linarith) (by linarith [hε.2])
    · obtain ⟨p, q⟩ := x
      have h5 : p = ⌈r⌉₊ := le_antisymm hx.1 h
      subst h5
      have h6 : q ≤ 1 := hx.2
      have h7 : q = 0 := by
        by_contra h8
        exact hne (by rw [show q = 1 by omega])
      subst h7
      have h8 : uval D ⌈r⌉₊ (⌈r⌉₊, 0) = 0 := by simp [uval]
      rw [h8]
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith [hε.1])

/-! ### Proposition 9.10 -/

/-- The set `M = {(k + 1 + t, j) : 0 < j - 1 - tD < ν}` of eq. (96). -/
def upperM (r D : ℝ) : Set (ℕ × ℕ) :=
  {c | ∃ t : ℕ, c.1 = ⌈r⌉₊ + t ∧ 0 < (c.2 : ℝ) - t * D ∧ (c.2 : ℝ) - t * D < defect r D}

/-- The set `Z = {(k + 1 + t, j) : j - 1 - tD = ν}` of eq. (96). -/
def upperZ (r D : ℝ) : Set (ℕ × ℕ) :=
  {c | ∃ t : ℕ, c.1 = ⌈r⌉₊ + t ∧ (c.2 : ℝ) - t * D = defect r D}

open scoped Classical in
/-- The number of cells of `λ` in `M`. -/
noncomputable def countM (r D : ℝ) (μ : YoungDiagram) : ℕ :=
  (μ.cells.filter (· ∈ upperM r D)).card

lemma eventually_small (hD : 0 < D) (μ : YoungDiagram) (k : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < D ∧ ∀ c ∈ μ, 0 < uval D k c → ε < uval D k c := by
  refine eventually_mem_nhdsWithin.and ((eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds hD)).and ?_)
  have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c ∈ μ.cells, 0 < uval D k c → ε < uval D k c := by
    rw [eventually_all_finset]
    intro c _
    by_cases h : 0 < uval D k c
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds h)] with ε h1 _
      exact h1
    · exact Eventually.of_forall fun ε h1 => (h h1).elim
  exact this

/-- Proposition 9.10: fix `λ`. For all sufficiently small `ε > 0`, if `λ` meets `Z` then
`π_λ(kD - ε) = 0`, and if it does not, the sign of `π_λ(kD - ε)` is `(-1)^{|λ ∩ M|}`. -/
theorem upper_edge_sign (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) (μ : YoungDiagram) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((∃ c ∈ μ, c ∈ upperZ r D) → pivot r D μ (⌈r⌉₊ * D - ε) = 0) ∧
      ((∀ c ∈ μ, c ∉ upperZ r D) →
        SignType.sign (pivot r D μ (⌈r⌉₊ * D - ε)) = (-1) ^ countM r D μ) := by
  classical
  filter_upwards [eventually_small hD μ ⌈r⌉₊] with ε ⟨h0, h1, h2⟩
  have hrule := fun c (hc : c ∈ μ) => upper_sign_rule hD hr hr' h0 h1 h2 hc
  constructor
  · rintro ⟨c, hc, h3⟩
    exact (pivot_eq_zero_iff hD).2 ⟨c, hc, .inl ((hrule c hc).2.2 h3)⟩
  · intro h3
    have h4 : ∀ c ∈ μ.cells, SignType.sign ((r * D - root D c) * (⌈r⌉₊ * D - ε - root D c)) =
        if c ∈ upperM r D then -1 else 1 := by
      intro c hc
      split_ifs with h5
      · exact sign_neg ((hrule c hc).1.2 h5)
      · refine sign_pos (lt_of_le_of_ne (not_lt.1 fun h6 => h5 ((hrule c hc).1.1 h6)) ?_)
        refine Ne.symm (mul_ne_zero (sub_ne_zero.2 fun h6 => h3 c hc ((hrule c hc).2.1 h6.symm)) ?_)
        intro h6
        rw [sub_root_eq] at h6
        have h7 : uval D ⌈r⌉₊ c = ε := by linarith
        linarith [h2 c hc (h7 ▸ h0)]
    have h5 : SignType.sign (∏ c ∈ μ.cells, (r * D - root D c) * (⌈r⌉₊ * D - ε - root D c)) =
        ∏ c ∈ μ.cells, SignType.sign ((r * D - root D c) * (⌈r⌉₊ * D - ε - root D c)) :=
      map_prod (signHom (α := ℝ)) _ _
    rw [pivot_eq, sign_mul, sign_pos (inv_pos.2 (pivot_den_pos hD μ)), mul_one, h5,
      prod_congr rfl h4, prod_ite, prod_const, prod_const, one_pow, mul_one, countM]

/-- Proposition 9.10: the upper edge erodes, that is, some pivot is negative at all points just
below `kD`, if and only if some diagram avoids `Z` and has an odd number of cells in `M`. -/
theorem upper_edge_erodes_iff (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    (∃ μ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), pivot r D μ (⌈r⌉₊ * D - ε) < 0) ↔
      ∃ μ : YoungDiagram, (∀ c ∈ μ, c ∉ upperZ r D) ∧ Odd (countM r D μ) := by
  refine exists_congr fun μ => ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨ε, h1, h2, h3⟩ := (h.and (upper_edge_sign hD hr hr' μ)).exists
    have h4 : ∀ c ∈ μ, c ∉ upperZ r D := fun c hc h5 => h1.ne (h2 ⟨c, hc, h5⟩)
    refine ⟨h4, Nat.not_even_iff_odd.1 fun h5 => ?_⟩
    have h6 := h3 h4
    rw [sign_neg h1, h5.neg_one_pow] at h6
    exact absurd h6 (by decide)
  · filter_upwards [upper_edge_sign hD hr hr' μ] with ε h3
    have h4 := h3.2 h1
    rwa [h2.neg_one_pow, sign_eq_neg_one_iff] at h4

/-- Condition (92) is the case in which `M` is empty. -/
theorem noLattice_iff_upperM_eq_empty (hD : 0 < D) :
    NoLattice D (defect r D) ↔ upperM r D = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro h c ⟨t, -, h1, h2⟩
    exact h t c.2 ⟨by rw [Int.cast_natCast]; linarith, by rw [Int.cast_natCast]; linarith⟩
  · rintro h t m ⟨h1, h2⟩
    have h3 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) h1
    have h4 : 0 < m := by exact_mod_cast h3
    have h5 : ((m.toNat : ℕ) : ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg h4.le
    exact h (⌈r⌉₊ + t, m.toNat) ⟨t, rfl, by rw [h5]; linarith, by rw [h5]; linarith⟩

end GindikinRank
