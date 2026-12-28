/-
"The Barnes--Gindikin Symbol at Fractional Rank": the loci near the point `rD` and the ladder
points `jD`. Theorem 8.4 (chamber positivity), Theorem 8.5 (integer rank), Theorem 9.1 (the
initial locus at fractional rank), Proposition 9.2 (the cap), Proposition 9.3 (the retained grid),
Theorem 10.1 and Corollary 10.2 (unit-numerator steps).

Every proof is an application of Theorem 10.11: a point is excluded by one cell, and retained
because each cell with a separating root dominates a cell `(j + 1, 1)` of the first column.
-/
import GindikinRank.Rectangles
import GindikinRank.Content
import Mathlib.Data.ENat.Lattice
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.IntermediateValue

namespace GindikinRank

open Finset

variable {r D s : ℝ} {N : ℕ} {μ : YoungDiagram} {c c' c₀ c₁ : ℕ × ℕ}

/-! ### Theorem 8.4 -/

/-- Theorem 8.4: if no point of the content set lies strictly between `rD` and `s`, every pivot is
nonnegative. The paper assumes also that `rD` is not in the content set; this is not needed. -/
theorem chamber (hD : 0 < D) (h : ∀ ξ ∈ contentSet D, ξ ∉ Set.uIoo (r * D) s) (μ : YoungDiagram) :
    0 ≤ pivot r D μ s :=
  pivot_nonneg_of hD fun c _ hc => (h _ ⟨c, rfl⟩ hc).elim

/-- Theorem 8.4: if moreover neither `rD` nor `s` is in the content set, every pivot is
positive. -/
theorem chamber_pos (hD : 0 < D) (hr : r * D ∉ contentSet D)
    (h : ∀ ξ ∈ contentSet D, ξ ∉ Set.uIoo (r * D) s) (hs : s ∉ contentSet D) (μ : YoungDiagram) :
    0 < pivot r D μ s :=
  pivot_pos_of_forall hD (fun c _ => h _ ⟨c, rfl⟩) (fun c _ hc => hr ⟨c, hc⟩)
    fun c _ hc => hs ⟨c, hc⟩

/-- An interval around `rD` without content points in its interior lies in `W_∞`. -/
lemma Icc_subset_locusInf (hD : 0 < D) {u v : ℝ} (hx : r * D ∈ Set.Icc u v)
    (h : ∀ ξ ∈ contentSet D, ξ ∉ Set.Ioo u v) : Set.Icc u v ⊆ locusInf r D := fun _ hs =>
  chamber hD fun ξ hξ h1 => h ξ hξ
    (Set.uIoo_subset_Ioo hx hs h1)

lemma continuous_pivot (r D : ℝ) (μ : YoungDiagram) : Continuous (pivot r D μ) := by
  unfold pivot cellPoly
  fun_prop

/-- `W_∞` is closed. -/
lemma isClosed_locusInf (r D : ℝ) : IsClosed (locusInf r D) := by
  have : locusInf r D = ⋂ μ, {s | 0 ≤ pivot r D μ s} := by ext; simp [locusInf]
  rw [this]
  exact isClosed_iInter fun μ => isClosed_le continuous_const (continuous_pivot r D μ)

/-- The cell chamber of `rD`: the connected component of `rD` in the complement of `Λ_D`. -/
def cellChamber (r D : ℝ) : Set ℝ := connectedComponentIn (contentSet D)ᶜ (r * D)

lemma uIcc_subset_cellChamber (hr : r * D ∉ contentSet D) (hs : s ∈ cellChamber r D) :
    Set.uIcc (r * D) s ⊆ (contentSet D)ᶜ :=
  (isPreconnected_connectedComponentIn.ordConnected.uIcc_subset
    (mem_connectedComponentIn hr) hs).trans (connectedComponentIn_subset _ _)

/-- Theorem 8.4: the closed cell chamber containing `rD` lies in `W_∞(r, d)`. -/
theorem closure_cellChamber_subset (hD : 0 < D) (hr : r * D ∉ contentSet D) :
    closure (cellChamber r D) ⊆ locusInf r D := by
  refine closure_minimal (fun s hs => ?_) (isClosed_locusInf r D)
  exact chamber hD fun ξ h1 h2 =>
    uIcc_subset_cellChamber hr hs (Set.uIoo_subset_uIcc_self h2) h1

/-- Theorem 8.4: all pivots are positive in the open cell chamber containing `rD`. -/
theorem pivot_pos_of_mem_cellChamber (hD : 0 < D) (hr : r * D ∉ contentSet D)
    (hs : s ∈ cellChamber r D) (μ : YoungDiagram) : 0 < pivot r D μ s :=
  chamber_pos hD hr (fun _ h1 h2 =>
    uIcc_subset_cellChamber hr hs (Set.uIoo_subset_uIcc_self h2) h1)
    (uIcc_subset_cellChamber hr hs Set.right_mem_uIcc) μ

section Rational

variable {a b : ℕ}

lemma rat_mem_Icc (hb : 0 < b) (r : ℝ) :
    r * ((a : ℝ) / b) ∈ Set.Icc ((⌊a * r⌋ : ℝ) / b) ((⌊a * r⌋ + 1 : ℝ) / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [← mul_div_assoc, mul_comm r]
  constructor
  · gcongr; exact Int.floor_le _
  · gcongr; exact (Int.lt_floor_add_one _).le

lemma content_notMem_Ioo (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (n : ℤ) :
    ∀ ξ ∈ contentSet ((a : ℝ) / b), ξ ∉ Set.Ioo ((n : ℝ) / b) ((n + 1 : ℝ) / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [contentSet_rat ha hb hab]
  rintro _ ⟨m, rfl⟩ ⟨h1, h2⟩
  rw [div_lt_div_iff_of_pos_right hb'] at h1 h2
  have h3 : n < m := by exact_mod_cast h1
  have h4 : m < n + 1 := by exact_mod_cast h2
  omega

/-- Theorem 8.4, eq. (71): at `D = a/b` in lowest terms, `[⌊ar⌋/b, (⌊ar⌋+1)/b] ⊆ W_∞(r, d)`. The
paper assumes `ar ∉ ℤ`; this is needed only for positive definiteness. -/
theorem chamber_rat (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (r : ℝ) :
    Set.Icc ((⌊a * r⌋ : ℝ) / b) ((⌊a * r⌋ + 1 : ℝ) / b) ⊆ locusInf r ((a : ℝ) / b) :=
  Icc_subset_locusInf (by positivity) (rat_mem_Icc hb r) (content_notMem_Ioo ha hb hab _)

/-- Theorem 8.4: if `ar ∉ ℤ`, all pivots are positive on the open interval of eq. (71). -/
theorem chamber_rat_pos (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (har : ¬ ∃ m : ℤ, a * r = m)
    (hs : s ∈ Set.Ioo ((⌊a * r⌋ : ℝ) / b) ((⌊a * r⌋ + 1 : ℝ) / b)) (μ : YoungDiagram) :
    0 < pivot r ((a : ℝ) / b) μ s := by
  have h := content_notMem_Ioo ha hb hab ⌊a * r⌋
  refine chamber_pos (by positivity) (by rwa [mem_contentSet_rat ha hb hab])
    (fun ξ hξ h1 => h ξ hξ ?_) (fun h1 => h s h1 hs) μ
  exact Set.uIoo_subset_Ioo (rat_mem_Icc hb r) (Set.Ioo_subset_Icc_self hs) h1

/-- Section 8.3: if `ar ∈ ℤ`, the interval `[rD - 1/b, rD + 1/b]` lies in `W_∞(r, d)`. -/
theorem two_chambers_rat (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) {m : ℤ} (hm : a * r = m) :
    Set.Icc (r * ((a : ℝ) / b) - 1 / b) (r * ((a : ℝ) / b) + 1 / b) ⊆
      locusInf r ((a : ℝ) / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hx : r * ((a : ℝ) / b) = m / b := by rw [← hm]; ring
  intro s hs
  refine chamber (by positivity) fun ξ hξ h1 => ?_
  rw [hx] at hs h1
  rw [contentSet_rat ha hb hab] at hξ
  obtain ⟨n, rfl⟩ := hξ
  rw [Set.uIoo_eq_union] at h1
  rcases h1 with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · have h3 := h2.trans_le hs.2
    rw [← add_div, div_lt_div_iff_of_pos_right hb'] at h3
    rw [div_lt_div_iff_of_pos_right hb'] at h1
    have h4 : m < n := by exact_mod_cast h1
    have h5 : n < m + 1 := by exact_mod_cast h3
    omega
  · have h3 := hs.1.trans_lt h2
    rw [← sub_div, div_lt_div_iff_of_pos_right hb'] at h3
    rw [div_lt_div_iff_of_pos_right hb'] at h1
    have h4 : n < m := by exact_mod_cast h1
    have h5 : m - 1 < n := by exact_mod_cast h3
    omega

end Rational

/-! ### Cells of the first column -/

lemma col_le_iff {j : ℕ} : ((j, 0) : ℕ × ℕ) ≤ c ↔ j ≤ c.1 :=
  ⟨fun h => h.1, fun h => ⟨h, zero_le⟩⟩

lemma lt_fst_of_lt_root (hD : 0 < D) {y : ℝ} (h : y * D < root D c) : y < c.1 :=
  lt_of_mul_lt_mul_right (h.trans_le (root_le_row D c)) hD.le

/-- A column cell excludes `s` if no smaller multiple of `D` is `rD` or `s`. -/
lemma notMem_of_col (hD : 0 < D) {j : ℕ} (hN : j + 1 ≤ N)
    (hc : (j : ℝ) * D ∈ Set.uIoo (r * D) s)
    (h : ∀ i : ℕ, i ≤ j → r ≠ i ∧ s ≠ i * D) : s ∉ locus r D N := by
  refine notMem_locus (c := (j, 0)) hD (by simpa [area] using hN) (by rwa [root_col]) ?_
  rintro ⟨i, q⟩ ⟨h1, h2⟩
  obtain rfl : q = 0 := Nat.le_zero.1 h2
  rw [root_col]
  exact ⟨fun h3 => (h i h1).1 (mul_right_cancel₀ hD.ne' h3).symm, fun h3 => (h i h1).2 h3.symm⟩

/-- For `r > 0` every locus with `N ≥ 1` lies in `[0, ∞)`. -/
lemma nonneg_of_mem (hD : 0 < D) (hr : 0 < r) (hN : 1 ≤ N) (hs : s ∈ locus r D N) : 0 ≤ s := by
  by_contra! h
  refine notMem_of_col (j := 0) hD (by simpa using hN) ?_ (fun i hi => ?_) hs
  · rw [Nat.cast_zero, zero_mul]
    exact Set.mem_uIoo_of_gt h (by positivity)
  · obtain rfl : i = 0 := Nat.le_zero.1 hi
    rw [Nat.cast_zero, zero_mul]
    exact ⟨hr.ne', h.ne⟩

/-- A gap `(jD, (j+1)D)` below `rD` is excluded by the column of height `j + 2`. -/
lemma notMem_gap (hD : 0 < D) {j : ℕ} (hN : j + 2 ≤ N) (hr : (j + 1 : ℝ) < r)
    (h1 : j * D < s) (h2 : s < (j + 1) * D) : s ∉ locus r D N := by
  refine notMem_of_col (j := j + 1) hD hN ?_ fun i hi => ⟨?_, ?_⟩
  · push_cast
    exact Set.mem_uIoo_of_gt h2 (by gcongr)
  · have : (i : ℝ) ≤ j + 1 := by exact_mod_cast hi
    exact (this.trans_lt hr).ne'
  · rintro rfl
    have h3 : (j : ℝ) < i := lt_of_mul_lt_mul_right h1 hD.le
    have h4 : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_right h2 hD.le
    have h5 : j < i := by exact_mod_cast h3
    have h6 : i < j + 1 := by exact_mod_cast h4
    omega

/-! ### Theorem 8.5: integer rank -/

section IntegerRank

variable {R : ℕ}

lemma intRank_subset (hD : 0 < D) :
    {s : ℝ | ∃ j : ℕ, j + 1 < R ∧ s = j * D} ∪ Set.Ici (((R : ℝ) - 1) * D) ⊆
      locusInf (R : ℝ) D := by
  intro s hs
  rw [mem_locusInf_iff hD]
  intro c hc
  -- a cell in row `R + 1` or later dominates the cell `(R + 1, 1)` with root `RD`
  have key : ((R : ℝ) - 1) * D < root D c → ∃ c₀ ≤ c, root D c₀ = R * D ∨ root D c₀ = s := by
    intro h
    have h1 : ((R : ℝ) - 1) < c.1 := lt_fst_of_lt_root hD h
    have h2 : R ≤ c.1 := by
      have : (R : ℝ) < c.1 + 1 := by linarith
      have : R < c.1 + 1 := by exact_mod_cast this
      omega
    exact ⟨(R, 0), col_le_iff.2 h2, .inl (root_col D R)⟩
  have hR1 : ((R : ℝ) - 1) * D ≤ R * D := by gcongr; linarith
  rcases hs with ⟨j, hj, rfl⟩ | hs
  · have h1 : (j : ℝ) * D < R * D := by gcongr; omega
    rw [Set.uIoo_of_gt h1] at hc
    exact ⟨(j, 0), col_le_iff.2 (by exact_mod_cast (lt_fst_of_lt_root hD hc.1).le),
      .inr (root_col D j)⟩
  · refine key ?_
    rcases le_total s (R * D) with h1 | h1
    · rw [Set.uIoo_of_ge h1] at hc; exact lt_of_le_of_lt hs hc.1
    · rw [Set.uIoo_of_le h1] at hc; exact hR1.trans_lt hc.1

/-- Theorem 8.5: at integer rank `R` the locus is the classical Wallach set,
`W_N(R, d) = {jD : 0 ≤ j < R - 1} ∪ [(R - 1)D, ∞)` for every `N ≥ R`. -/
theorem locus_int (hD : 0 < D) (hR : 0 < R) (hN : R ≤ N) : locus (R : ℝ) D N =
    {s : ℝ | ∃ j : ℕ, j + 1 < R ∧ s = j * D} ∪ Set.Ici (((R : ℝ) - 1) * D) := by
  refine Set.Subset.antisymm (fun s hs => ?_) ((intRank_subset hD).trans (locusInf_subset _ _ _))
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h0 := nonneg_of_mem hD hR' (by omega) hs
  refine or_iff_not_imp_right.2 fun h1 => ?_
  rw [Set.mem_Ici, not_le] at h1
  have h2 : (⌊s / D⌋₊ : ℝ) ≤ s / D := Nat.floor_le (div_nonneg h0 hD.le)
  have h3 : s / D < ⌊s / D⌋₊ + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hD] at h2
  rw [div_lt_iff₀ hD] at h3
  have h4 : ⌊s / D⌋₊ + 1 < R := by
    have : (⌊s / D⌋₊ : ℝ) < R - 1 := lt_of_mul_lt_mul_right (h2.trans_lt h1) hD.le
    have : (⌊s / D⌋₊ + 1 : ℝ) < R := by linarith
    exact_mod_cast this
  refine ⟨_, h4, h2.eq_of_not_lt' fun h5 => ?_⟩
  exact notMem_gap hD (by omega) (by exact_mod_cast h4) h5 h3 hs

/-- Theorem 8.5: the locus does not depend on the cutoff `N ≥ R`, so it equals `W_∞(R, d)`. -/
theorem locusInf_int (hD : 0 < D) (hR : 0 < R) : locusInf (R : ℝ) D =
    {s : ℝ | ∃ j : ℕ, j + 1 < R ∧ s = j * D} ∪ Set.Ici (((R : ℝ) - 1) * D) :=
  Set.Subset.antisymm ((locusInf_subset _ _ R).trans (locus_int hD hR le_rfl).le)
    (intRank_subset hD)

end IntegerRank

/-! ### Fractional rank: the cap and the retained grid -/

/-- For `r > 0` not an integer, `k = ⌈r⌉` satisfies `k - 1 = ⌊r⌋` and `k - 1 < r < k`. -/
lemma ceil_spec (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    ⌈r⌉₊ = ⌊r⌋₊ + 1 ∧ (⌊r⌋₊ : ℝ) < r ∧ r < (⌊r⌋₊ : ℝ) + 1 := by
  have h1 : (⌊r⌋₊ : ℝ) < r := lt_of_le_of_ne (Nat.floor_le hr.le) fun h =>
    hr' ⌊r⌋₊ (by exact_mod_cast h.symm)
  have h2 := Nat.lt_floor_add_one r
  refine ⟨?_, h1, h2⟩
  rw [Nat.ceil_eq_iff (by omega)]
  exact ⟨by simpa using h1, by exact_mod_cast h2.le⟩

/-- Proposition 9.2, eq. (80): `W_M(r, d) ⊆ [0, D⌈r⌉]` for every `M ≥ ⌈r⌉ + 1`. -/
theorem locus_subset_cap (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) {M : ℕ}
    (hM : ⌈r⌉₊ + 1 ≤ M) : locus r D M ⊆ Set.Icc 0 (D * ⌈r⌉₊) := by
  intro s hs
  refine ⟨nonneg_of_mem hD hr (by omega) hs, not_lt.1 fun h => ?_⟩
  obtain ⟨h1, h2, h3⟩ := ceil_spec hr hr'
  have h4 : r < (⌈r⌉₊ : ℝ) := by rw [h1]; push_cast; exact h3
  rw [mul_comm] at h
  refine notMem_of_col hD hM (Set.mem_uIoo_of_lt (by gcongr) h) (fun i hi => ⟨?_, ?_⟩) hs
  · exact fun h5 => hr' i (by exact_mod_cast h5)
  · have : (i : ℝ) * D ≤ ⌈r⌉₊ * D := by gcongr
    exact (this.trans_lt h).ne'

/-- Proposition 9.2 for the all-degree locus. -/
theorem locusInf_subset_cap (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    locusInf r D ⊆ Set.Icc 0 (D * ⌈r⌉₊) :=
  (locusInf_subset r D _).trans (locus_subset_cap hD hr hr' le_rfl)

/-- Proposition 9.3: the ladder points `jD`, `0 ≤ j ≤ ⌈r⌉`, lie in `W_∞(r, d)`. The paper assumes
`r > 0`; for `r ≤ 0` the natural number `⌈r⌉₊` is `0` and the statement is `0 ∈ W_∞(r, d)`. -/
theorem grid_mem (hD : 0 < D) {j : ℕ} (hj : j ≤ ⌈r⌉₊) :
    (j : ℝ) * D ∈ locusInf r D := by
  rw [mem_locusInf_iff hD]
  intro c hc
  refine ⟨(j, 0), col_le_iff.2 ?_, .inr (root_col D j)⟩
  rcases le_total ((j : ℝ) * D) (r * D) with h | h
  · rw [Set.uIoo_of_ge h] at hc
    exact_mod_cast (lt_fst_of_lt_root hD hc.1).le
  · rw [Set.uIoo_of_le h] at hc
    exact hj.trans (Nat.ceil_le.2 (lt_fst_of_lt_root hD hc.1).le)

/-- Eq. (82): for `r > 0` not an integer, `max W_∞(r, d) = D⌈r⌉`. -/
theorem isGreatest_locusInf (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    IsGreatest (locusInf r D) (D * ⌈r⌉₊) :=
  ⟨mul_comm D _ ▸ grid_mem hD le_rfl, fun _ hs => (locusInf_subset_cap hD hr hr' hs).2⟩

/-! ### Theorem 9.1: the initial locus -/

/-- The set `W_pre(r, d)` of eq. (79). -/
def Wpre (r D : ℝ) : Set ℝ :=
  {s : ℝ | ∃ j : ℕ, j < ⌊r⌋₊ ∧ s = j * D} ∪ Set.Icc (⌊r⌋₊ * D) (⌈r⌉₊ * D)

/-- `N_er(r, d)`, eq. (78): the least degree of a pivot that is negative somewhere on the band
`[⌊r⌋D, ⌈r⌉D]`, equal to `∞` if there is none. -/
noncomputable def Ner (r D : ℝ) : ℕ∞ :=
  ⨅ μ : {μ : YoungDiagram // ∃ s ∈ Set.Icc (⌊r⌋₊ * D) (⌈r⌉₊ * D), pivot r D μ s < 0},
    (μ.1.card : ℕ∞)

/-- Between the ladder points: a locus with `N ≥ ⌈r⌉ + 1` meets `[0, ⌊r⌋D)` only in ladder
points, so it lies in `W_pre`. -/
theorem locus_subset_Wpre (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hN : ⌈r⌉₊ + 1 ≤ N) : locus r D N ⊆ Wpre r D := by
  intro s hs
  obtain ⟨h1, h2, h3⟩ := ceil_spec hr hr'
  obtain ⟨h0, h5⟩ := locus_subset_cap hD hr hr' hN hs
  rw [mul_comm] at h5
  refine or_iff_not_imp_right.2 fun h4 => ?_
  have h6 : s < ⌊r⌋₊ * D := not_le.1 fun h => h4 ⟨h, h5⟩
  have h7 : (⌊s / D⌋₊ : ℝ) ≤ s / D := Nat.floor_le (div_nonneg h0 hD.le)
  have h8 : s / D < ⌊s / D⌋₊ + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hD] at h7
  rw [div_lt_iff₀ hD] at h8
  have h9 : ⌊s / D⌋₊ < ⌊r⌋₊ := by
    have := lt_of_mul_lt_mul_right (h7.trans_lt h6) hD.le
    exact_mod_cast this
  refine ⟨_, h9, h7.eq_of_not_lt' fun h => ?_⟩
  refine notMem_gap hD (by omega) (lt_of_le_of_lt ?_ h2) h h8 hs
  exact_mod_cast h9

/-- Theorem 9.1: `N_er ≥ ⌈r⌉ + 2`. -/
theorem Ner_ge (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    ((⌈r⌉₊ + 2 : ℕ) : ℕ∞) ≤ Ner r D := by
  refine le_iInf fun ⟨μ, s, hs, hμ⟩ => ?_
  obtain ⟨h1, h2, h3⟩ := ceil_spec hr hr'
  have h1' : ((⌈r⌉₊ : ℕ) : ℝ) = ⌊r⌋₊ + 1 := by rw [h1]; push_cast; rfl
  have h4 : ¬ ∀ c ∈ μ, root D c ∈ Set.uIoo (r * D) s →
      ∃ c₀ ≤ c, root D c₀ = r * D ∨ root D c₀ = s := fun h => hμ.not_ge (pivot_nonneg_of hD h)
  push Not at h4
  obtain ⟨c, hc, h5, -⟩ := h4
  have h6 := Set.uIoo_subset_Ioo (a₂ := (⌊r⌋₊ : ℝ) * D) (b₂ := ⌈r⌉₊ * D)
    ⟨by gcongr, by rw [h1']; gcongr⟩ hs h5
  have h7 : ⌈r⌉₊ ≤ c.1 := by
    have : ⌊r⌋₊ < c.1 := by exact_mod_cast lt_fst_of_lt_root hD h6.1
    omega
  have h8 : 1 ≤ c.2 := by
    by_contra! h9
    have h10 : c.2 = 0 := by omega
    have h11 : root D c = c.1 * D := by simp [root, h10]
    have h12 : (⌈r⌉₊ : ℝ) * D ≤ c.1 * D := by gcongr
    linarith [h6.2]
  have h9 := area_le_card hc
  rw [area] at h9
  have h10 : ⌈r⌉₊ + 2 ≤ μ.card := by nlinarith
  exact_mod_cast h10

/-- Theorem 9.1: for `⌈r⌉ + 1 ≤ N < N_er` the locus is
`W_pre(r, d) = {jD : 0 ≤ j < ⌊r⌋} ∪ [⌊r⌋D, ⌈r⌉D]`. -/
theorem locus_eq_Wpre (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) (h1 : ⌈r⌉₊ + 1 ≤ N)
    (h2 : (N : ℕ∞) < Ner r D) : locus r D N = Wpre r D := by
  refine Set.Subset.antisymm (locus_subset_Wpre hD hr hr' h1) ?_
  rintro s (⟨j, hj, rfl⟩ | hs)
  · exact locusInf_subset _ _ _ (grid_mem hD (hj.le.trans (Nat.floor_le_ceil r)))
  · intro μ hμ
    by_contra! h3
    refine h2.not_ge ((iInf_le _ (⟨μ, s, hs, h3⟩ : {μ : YoungDiagram //
      ∃ s ∈ Set.Icc (⌊r⌋₊ * D) (⌈r⌉₊ * D), pivot r D μ s < 0})).trans ?_)
    exact_mod_cast hμ

/-! ### Theorem 10.1 and Corollary 10.2: unit-numerator steps -/

/-- The chamber of eq. (71) at `D = 1/b` is the whole band. -/
lemma band_unit {b : ℕ} (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    Set.Icc ((⌊r⌋₊ : ℝ) * ((1 : ℕ) / b)) (⌈r⌉₊ * ((1 : ℕ) / b)) =
      Set.Icc ((⌊((1 : ℕ) : ℝ) * r⌋ : ℝ) / b) ((⌊((1 : ℕ) : ℝ) * r⌋ + 1 : ℝ) / b) := by
  have h1 : (⌊((1 : ℕ) : ℝ) * r⌋ : ℝ) = ⌊r⌋₊ := by
    rw [Nat.cast_one, one_mul, ← Int.natCast_floor_eq_floor hr.le, Int.cast_natCast]
  rw [h1, (ceil_spec hr hr').1]
  push_cast
  rw [mul_one_div, mul_one_div]

/-- Corollary 10.2: at `D = 1/b`, that is `d = 2/b`, and nonintegral `r > 0`,
`W_∞(r, 2/b) = {j/b : 0 ≤ j < ⌊r⌋} ∪ [⌊r⌋/b, ⌈r⌉/b]`. -/
theorem locusInf_unit_numerator {b : ℕ} (hb : 0 < b) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    locusInf r (1 / b) = {s : ℝ | ∃ j : ℕ, j < ⌊r⌋₊ ∧ s = j / b} ∪
      Set.Icc ((⌊r⌋₊ : ℝ) / b) ((⌈r⌉₊ : ℝ) / b) := by
  have hD : (0 : ℝ) < 1 / b := by positivity
  have h1 : Wpre r (1 / b) = {s : ℝ | ∃ j : ℕ, j < ⌊r⌋₊ ∧ s = j / b} ∪
      Set.Icc ((⌊r⌋₊ : ℝ) / b) ((⌈r⌉₊ : ℝ) / b) := by simp only [Wpre, mul_one_div]
  rw [← h1]
  refine Set.Subset.antisymm
    ((locusInf_subset _ _ _).trans (locus_subset_Wpre hD hr hr' le_rfl)) ?_
  rintro s (⟨j, hj, rfl⟩ | hs)
  · exact grid_mem hD (hj.le.trans (Nat.floor_le_ceil r))
  · have h2 := chamber_rat one_pos hb (Nat.coprime_one_left b) r
    rw [← band_unit hr hr', Nat.cast_one] at h2
    exact h2 hs

/-- At `D = 1/b` all pivots are positive inside the band. -/
theorem pivot_pos_unit_numerator {b : ℕ} (hb : 0 < b) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hs : s ∈ Set.Ioo ((⌊r⌋₊ : ℝ) / b) ((⌊r⌋₊ + 1 : ℝ) / b)) (μ : YoungDiagram) :
    0 < pivot r (1 / b) μ s := by
  have h1 : (⌊((1 : ℕ) : ℝ) * r⌋ : ℝ) = ⌊r⌋₊ := by
    rw [Nat.cast_one, one_mul, ← Int.natCast_floor_eq_floor hr.le, Int.cast_natCast]
  have h2 := chamber_rat_pos (s := s) one_pos hb (Nat.coprime_one_left b) (r := r)
    (fun ⟨m, hm⟩ => hr' m (by simpa using hm)) (by rw [h1]; exact hs) μ
  rwa [Nat.cast_one] at h2

/-- Theorem 10.1: at `d = 2` and nonintegral `r > 0` with `m = ⌊r⌋`,
`W_∞(r, 2) = {0, 1, ..., m - 1} ∪ [m, m + 1]`. -/
theorem locusInf_two (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) : locusInf r 1 =
    {s : ℝ | ∃ j : ℕ, j < ⌊r⌋₊ ∧ s = j} ∪ Set.Icc (⌊r⌋₊ : ℝ) (⌊r⌋₊ + 1) := by
  have h := locusInf_unit_numerator one_pos hr hr'
  simp only [Nat.cast_one, div_one, (ceil_spec hr hr').1] at h
  push_cast at h
  exact h

/-- Theorem 10.1: at `d = 2` the pairing is positive definite for `m < s < m + 1`. -/
theorem pivot_pos_two (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hs : s ∈ Set.Ioo (⌊r⌋₊ : ℝ) (⌊r⌋₊ + 1)) (μ : YoungDiagram) : 0 < pivot r 1 μ s := by
  have h := pivot_pos_unit_numerator (s := s) one_pos hr hr' (by simpa using hs) μ
  simpa using h

end GindikinRank
