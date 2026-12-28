/-
"The Barnes--Gindikin Symbol at Fractional Rank", Sections 9.2 and 9.3: the diagrams on which a
pivot vanishes. Lemma 9.4 (spectral nulls), Lemma 9.5 (rank-null partitions), Proposition 9.6 (the
rank-null partitions form a principal ideal) and Corollary 9.7 (its form in terms of the defect
`ν = D(⌈r⌉ - r)`).

A partition `λ` is a Young diagram `μ` here, and containment of diagrams is the order `≤`.
-/
import GindikinRank.Content

namespace GindikinRank

open Finset

variable {r D s : ℝ} {N : ℕ} {μ ν : YoungDiagram} {c c' c₀ c₁ : ℕ × ℕ}

/-- Lemma 9.4, eq. (83): `F_{λ,D}(s) = 0` if and only if for some row index `i` the number
`k = (i-1)D - s` is a nonnegative integer and `λ_i ≥ k + 1`. The row index is `i + 1` here. -/
theorem cellPoly_eq_zero_iff_row : cellPoly D μ s = 0 ↔
    ∃ i k : ℕ, (i : ℝ) * D - s = k ∧ k + 1 ≤ μ.rowLen i := by
  rw [cellPoly_eq_zero_iff]
  constructor
  · rintro ⟨⟨i, k⟩, h1, rfl⟩
    exact ⟨i, k, by simp [root], YoungDiagram.mem_iff_lt_rowLen.1 h1⟩
  · rintro ⟨i, k, h1, h2⟩
    exact ⟨(i, k), YoungDiagram.mem_iff_lt_rowLen.2 h2, by simp only [root]; linarith⟩

/-- The rank numerator `Π_λ(r) = ∏ (r - (i-1) + α(j-1))`, `α = 1/D`, eq. (58). -/
noncomputable def rankPoly (D : ℝ) (μ : YoungDiagram) (r : ℝ) : ℝ :=
  ∏ c ∈ μ.cells, (r - c.1 + 1 / D * c.2)

/-- Eq. (58): `Π_λ(r) = D^{-|λ|} F_{λ,D}(rD)`. -/
lemma rankPoly_eq (hD : 0 < D) (μ : YoungDiagram) (r : ℝ) :
    rankPoly D μ r = (D ^ μ.card)⁻¹ * cellPoly D μ (r * D) := by
  rw [rankPoly, cellPoly, YoungDiagram.card, ← prod_const, ← prod_inv_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun c _ => ?_
  rw [root]; field_simp; ring

/-- Lemma 9.5: `Π_λ(r) = 0` if and only if `λ` contains a cell `(i, j)` with
`r + 1 - i + α(j - 1) = 0`. -/
theorem rankPoly_eq_zero_iff :
    rankPoly D μ r = 0 ↔ ∃ c ∈ μ, r - c.1 + 1 / D * c.2 = 0 := by
  simp only [rankPoly, prod_eq_zero_iff, YoungDiagram.mem_cells]

lemma rankPoly_eq_zero_iff_cellPoly (hD : 0 < D) :
    rankPoly D μ r = 0 ↔ cellPoly D μ (r * D) = 0 := by
  rw [rankPoly_eq hD, mul_eq_zero, or_iff_right (inv_ne_zero (pow_pos hD _).ne')]

/-- Lemma 9.5: the rank-null partitions form an ideal in the containment order. -/
theorem rankPoly_ideal (h : μ ≤ ν) (hμ : rankPoly D μ r = 0) : rankPoly D ν r = 0 := by
  rw [rankPoly_eq_zero_iff] at hμ ⊢
  obtain ⟨c, h1, h2⟩ := hμ
  exact ⟨c, h h1, h2⟩

/-- Lemma 9.5: rank-null partitions drop out of the pairing at every `s`. -/
theorem pivot_eq_zero_of_rankNull (hD : 0 < D) (h : rankPoly D μ r = 0) (s : ℝ) :
    pivot r D μ s = 0 :=
  (pivot_eq_zero_iff_cellPoly hD).2 (.inl ((rankPoly_eq_zero_iff_cellPoly hD).1 h))

/-! ### Proposition 9.6 -/

/-- Proposition 9.6: there is a rank-null partition if and only if `rD` is in the content set, that
is, if and only if there is a rank-null cell. -/
theorem exists_rankNull_iff (hD : 0 < D) :
    (∃ μ, rankPoly D μ r = 0) ↔ r * D ∈ contentSet D := by
  simp only [rankPoly_eq_zero_iff_cellPoly hD, cellPoly_eq_zero_iff]
  exact ⟨fun ⟨_, c, _, h⟩ => ⟨c, h⟩, fun ⟨c, h⟩ => ⟨rect c, c, mem_rect.2 le_rfl, h⟩⟩

/-- Proposition 9.6: for `D = a/b` in lowest terms a rank-null cell exists if and only if
`ar ∈ ℤ`. -/
theorem exists_rankNull_cell_rat {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    (∃ c, root ((a : ℝ) / b) c = r * ((a : ℝ) / b)) ↔ ∃ m : ℤ, a * r = m :=
  mem_contentSet_rat ha hb hab

/-- Proposition 9.6: for irrational `D` there is at most one rank-null cell. -/
theorem rankNull_cell_unique (h : Irrational D) (h1 : root D c = r * D)
    (h2 : root D c' = r * D) : c = c' :=
  root_injective h (h1.trans h2.symm)

/-- Proposition 9.6, eq. (89): if `(i₀, j₀)` is the least rank-null cell, a partition is rank-null
if and only if `λ_{i₀} ≥ j₀`, that is, if and only if it contains the rectangle `(j₀^{i₀})`. -/
theorem rankNull_principal (hD : 0 < D) (hc : IsLeast {c | root D c = r * D} c₀) :
    (rankPoly D μ r = 0 ↔ c₀.2 + 1 ≤ μ.rowLen c₀.1) ∧
      (rankPoly D μ r = 0 ↔ rect c₀ ≤ μ) := by
  have h1 : rankPoly D μ r = 0 ↔ c₀ ∈ μ := by
    rw [rankPoly_eq_zero_iff_cellPoly hD, cellPoly_eq_zero_iff]
    exact ⟨fun ⟨c, h, h2⟩ => mem_of_le h (hc.2 h2), fun h => ⟨c₀, h, hc.1⟩⟩
  exact ⟨h1.trans YoungDiagram.mem_iff_lt_rowLen, h1.trans rect_le_iff.symm⟩

/-- Proposition 9.6: the ideal is first active at degree `i₀j₀`. -/
theorem rankNull_degree (hD : 0 < D) (hc : IsLeast {c | root D c = r * D} c₀) :
    IsLeast {n | ∃ μ : YoungDiagram, μ.card = n ∧ rankPoly D μ r = 0} (area c₀) := by
  refine ⟨⟨rect c₀, card_rect c₀, ((rankNull_principal hD hc).2).2 le_rfl⟩, ?_⟩
  rintro _ ⟨μ, rfl, h⟩
  exact card_rect c₀ ▸ card_mono (((rankNull_principal hD hc).2).1 h)

/-! ### Corollary 9.7: the defect form -/

section Defect

variable {a b : ℕ}

/-- A cell with root at least `rD` lies in a row `i ≥ ⌈r⌉ + 1`. -/
lemma ceil_le_fst (hD : 0 < D) (h : r * D ≤ root D c) : ⌈r⌉₊ ≤ c.1 :=
  Nat.ceil_le.2 (le_of_mul_le_mul_right (h.trans (root_le_row D c)) hD)

lemma ar_eq (hb : 0 < b) (k : ℝ) :
    (a : ℝ) * r = a * k - b * ((a : ℝ) / b * (k - r)) := by
  have : (b : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- Corollary 9.7: for `D = a/b` in lowest terms, `k = ⌈r⌉` and `ν = D(k - r)`, a rank-null cell
exists if and only if `bν ∈ ℤ`. -/
theorem exists_rankNull_cell_iff_defect (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    (∃ c, root ((a : ℝ) / b) c = r * ((a : ℝ) / b)) ↔
      ∃ m : ℤ, b * ((a : ℝ) / b * (⌈r⌉₊ - r)) = m := by
  rw [exists_rankNull_cell_rat ha hb hab, ar_eq hb (⌈r⌉₊ : ℝ)]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨a * ⌈r⌉₊ - m, by push_cast; rw [← hm]; ring⟩
  · rintro ⟨m, hm⟩
    exact ⟨a * ⌈r⌉₊ - m, by push_cast; rw [← hm]⟩

/-- Corollary 9.7 (i): if `bν ∉ ℤ`, no partition is rank-null. -/
theorem defect_none (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (h : ¬ ∃ m : ℤ, b * ((a : ℝ) / b * (⌈r⌉₊ - r)) = m) (μ : YoungDiagram) :
    rankPoly ((a : ℝ) / b) μ r ≠ 0 := fun h1 =>
  h ((exists_rankNull_cell_iff_defect ha hb hab).1
    ((exists_rankNull_iff (by positivity)).1 ⟨μ, h1⟩))

/-- Corollary 9.7 (ii), for any `D > 0`: if the defect `ν` is a natural number `n`, the least
rank-null cell is `(k + 1, n + 1)`. -/
theorem defect_least_of_nat (hD : 0 < D) {n : ℕ} (hn : D * (⌈r⌉₊ - r) = n) :
    IsLeast {c | root D c = r * D} (⌈r⌉₊, n) := by
  have h : root D (⌈r⌉₊, n) = r * D := by simp only [root, ← hn]; ring
  exact ⟨h, fun c hc => (le_iff_fst hD (hc.trans h.symm).le).2 (ceil_le_fst hD hc.ge)⟩

/-- Corollary 9.7, eq. (90): let `m = bν` be a natural number and `t₀` the least natural number
with `m + at₀ ≡ 0 (mod b)`. Then `t₀ < b` and the least rank-null cell is
`(k + 1 + t₀, 1 + (m + at₀)/b)`. -/
theorem defect_least_cell (ha : 0 < a) (hb : 0 < b) {m t₀ : ℕ}
    (hm : b * ((a : ℝ) / b * (⌈r⌉₊ - r)) = m) (ht : IsLeast {t : ℕ | b ∣ m + a * t} t₀) :
    t₀ < b ∧ IsLeast {c | root ((a : ℝ) / b) c = r * ((a : ℝ) / b)}
      (⌈r⌉₊ + t₀, (m + a * t₀) / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hD : (0 : ℝ) < (a : ℝ) / b := by positivity
  have key : ∀ t q : ℕ, root ((a : ℝ) / b) (⌈r⌉₊ + t, q) = r * ((a : ℝ) / b) ↔
      q * b = m + a * t := by
    intro t q
    have h1 : root ((a : ℝ) / b) (⌈r⌉₊ + t, q) - r * ((a : ℝ) / b) = (m + a * t - q * b) / b := by
      rw [← hm, root]; push_cast; field_simp; ring
    rw [← sub_eq_zero, h1, div_eq_zero_iff, or_iff_left hb'.ne', sub_eq_zero, eq_comm]
    exact_mod_cast Iff.rfl
  have h1 : (m + a * t₀) / b * b = m + a * t₀ := Nat.div_mul_cancel ht.1
  refine ⟨?_, (key _ _).2 h1, fun c hc => ?_⟩
  · by_contra! h2
    have h3 : b ∣ m + a * (t₀ - b) := by
      have h4 : m + a * t₀ = m + a * (t₀ - b) + a * b := by
        rw [add_assoc, ← mul_add, Nat.sub_add_cancel h2]
      have h5 : b ∣ m + a * (t₀ - b) + a * b := h4 ▸ ht.1
      exact (Nat.dvd_add_iff_left (Dvd.intro_left a rfl)).2 h5
    have := ht.2 h3
    omega
  · obtain ⟨t, h2⟩ := Nat.exists_eq_add_of_le (ceil_le_fst hD (ge_of_eq hc))
    have h3 : root ((a : ℝ) / b) (⌈r⌉₊ + t, c.2) = r * ((a : ℝ) / b) := h2 ▸ hc
    refine (le_iff_fst hD (hc.trans ((key _ _).2 h1).symm).le).2 ?_
    have h4 := ht.2 (show b ∣ m + a * t from ⟨c.2, by rw [← (key _ _).1 h3, mul_comm]⟩)
    simp only; omega

/-- The congruence `m + at ≡ 0 (mod b)` has a least solution in the natural numbers. -/
lemma exists_isLeast_congr (hb : 0 < b) (hab : a.Coprime b) (m : ℕ) :
    ∃ t₀, IsLeast {t : ℕ | b ∣ m + a * t} t₀ := by
  classical
  have h : ∃ t : ℕ, b ∣ m + a * t := by
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hab
    have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
    refine ⟨((-(m * u)) % b).toNat, ?_⟩
    zify
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hb')]
    refine (Int.modEq_zero_iff_dvd).1 ?_
    calc (m + a * ((-(m * u)) % b) : ℤ) ≡ m + a * (-(m * u)) [ZMOD b] :=
          Int.ModEq.add_left _ (Int.ModEq.mul_left _ (Int.mod_modEq _ _))
      _ = m * v * b := by linear_combination -(m : ℤ) * huv
      _ ≡ 0 [ZMOD b] := Int.modEq_zero_iff_dvd.2 (Dvd.intro_left _ rfl)
  exact ⟨Nat.find h, Nat.find_spec h, fun t ht => Nat.find_min' h ht⟩

/-- Corollary 9.7 (iii): if `bν ∈ ℤ` but `ν ∉ ℤ`, the least rank-null cell exists and lies in a
row strictly later than `k + 1`. -/
theorem defect_later_row (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (h : ∃ m : ℤ, b * ((a : ℝ) / b * (⌈r⌉₊ - r)) = m)
    (h' : ¬ ∃ n : ℤ, (a : ℝ) / b * (⌈r⌉₊ - r) = n) :
    ∃ c₀, IsLeast {c | root ((a : ℝ) / b) c = r * ((a : ℝ) / b)} c₀ ∧ ⌈r⌉₊ < c₀.1 := by
  have hD : (0 : ℝ) < (a : ℝ) / b := by positivity
  obtain ⟨c₀, h1⟩ := exists_isLeast_root hD ((exists_rankNull_cell_iff_defect ha hb hab).2 h)
  refine ⟨c₀, h1, lt_of_le_of_ne (ceil_le_fst hD (ge_of_eq h1.1)) fun h2 => h' ⟨c₀.2, ?_⟩⟩
  have h3 : root ((a : ℝ) / b) c₀ = r * ((a : ℝ) / b) := h1.1
  rw [root, ← h2] at h3
  push_cast; linarith

end Defect

end GindikinRank
