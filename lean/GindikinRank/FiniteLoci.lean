/-
"The Barnes--Gindikin Symbol at Fractional Rank", Table 1 of Section 9 and the finite-cutoff loci of
Remark 9.1: the sets `W_N(r, d)` at the listed ranks, steps and cutoffs.

By Theorem 10.11 membership of `s` in `W_N(r, d)` depends only on the order relations between `s`,
`rD` and the roots of the cells `(i, j)` with `ij ≤ N`. For rational `D` these are relations between
integers, and each entry of the table becomes a finite computation.
-/
import GindikinRank.Ladder
import Mathlib.Tactic.IntervalCases

namespace GindikinRank

open Finset

/-- For `D = a/u`: the integer `⌊ux⌋ + ⌈ux⌉`, which has the same position as `2ux` with respect to
all even integers. -/
noncomputable def posn (u : ℕ) (x : ℝ) : ℤ := ⌊(u : ℝ) * x⌋ + ⌈(u : ℝ) * x⌉

/-- Twice `u` times the root of a cell, for `D = a/u`. -/
def rootInt (a u : ℕ) (c : ℕ × ℕ) : ℤ := 2 * (a * c.1 - u * c.2)

variable {a u N : ℕ} {x : ℝ} {c : ℕ × ℕ} {m : ℤ}

lemma lt_posn_iff : 2 * m < posn u x ↔ (m : ℝ) < u * x := by
  have h1 := Int.floor_le_ceil ((u : ℝ) * x)
  have h2 := Int.ceil_le_floor_add_one ((u : ℝ) * x)
  rw [← Int.lt_ceil, posn]
  constructor
  · intro h; omega
  · intro h
    rcases h2.lt_or_eq with h3 | h3
    · omega
    · omega

lemma posn_lt_iff : posn u x < 2 * m ↔ (u * x : ℝ) < m := by
  have h1 := Int.floor_le_ceil ((u : ℝ) * x)
  have h2 := Int.ceil_le_floor_add_one ((u : ℝ) * x)
  rw [← Int.floor_lt, posn]
  constructor
  · intro h; omega
  · intro h; omega

lemma posn_eq_iff : posn u x = 2 * m ↔ (u * x : ℝ) = m := by
  rw [← not_iff_not, ← ne_eq, ← ne_eq, ne_iff_lt_or_gt, ne_iff_lt_or_gt, posn_lt_iff,
    lt_posn_iff]

lemma le_posn_iff : 2 * m ≤ posn u x ↔ (m : ℝ) ≤ u * x := by
  rw [← not_lt, posn_lt_iff, not_lt]

lemma posn_le_iff : posn u x ≤ 2 * m ↔ (u * x : ℝ) ≤ m := by
  rw [← not_lt, lt_posn_iff, not_lt]

lemma mul_root (hu : 0 < u) (c : ℕ × ℕ) :
    (u : ℝ) * root (a / u) c = ((a * c.1 - u * c.2 : ℤ) : ℝ) := by
  have : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [root]; push_cast; field_simp

lemma root_lt_iff (hu : 0 < u) : root (a / u) c < x ↔ rootInt a u c < posn u x := by
  rw [rootInt, lt_posn_iff, ← mul_root hu, mul_lt_mul_iff_right₀ (by exact_mod_cast hu)]

lemma lt_root_iff (hu : 0 < u) : x < root (a / u) c ↔ posn u x < rootInt a u c := by
  rw [rootInt, posn_lt_iff, ← mul_root hu, mul_lt_mul_iff_right₀ (by exact_mod_cast hu)]

lemma root_eq_iff (hu : 0 < u) : root (a / u) c = x ↔ rootInt a u c = posn u x := by
  rw [← not_iff_not, ← ne_eq, ← ne_eq, ne_iff_lt_or_gt, ne_iff_lt_or_gt, root_lt_iff hu,
    lt_root_iff hu]

/-- The criterion of Theorem 10.11 for integer positions `t₀` of `rD` and `t` of `s`. -/
def Check (a u N : ℕ) (t₀ t : ℤ) : Prop := ∀ i ∈ range N, ∀ j ∈ range N, area (i, j) ≤ N →
  (t₀ < rootInt a u (i, j) ∧ rootInt a u (i, j) < t ∨
    t < rootInt a u (i, j) ∧ rootInt a u (i, j) < t₀) →
  ∃ i' ∈ range (i + 1), ∃ j' ∈ range (j + 1), rootInt a u (i', j') = t₀ ∨ rootInt a u (i', j') = t

instance (a u N : ℕ) (t₀ t : ℤ) : Decidable (Check a u N t₀ t) := by unfold Check; infer_instance

theorem mem_locus_iff_check (ha : 0 < a) (hu : 0 < u) {r s : ℝ} :
    s ∈ locus r (a / u) N ↔ Check a u N (posn u (r * (a / u))) (posn u s) := by
  have hD : (0 : ℝ) < a / u := div_pos (by exact_mod_cast ha) (by exact_mod_cast hu)
  rw [mem_locus_iff hD]
  have key : ∀ c, root (a / u) c ∈ Set.uIoo (r * (a / u)) s ↔
      (posn u (r * (a / u)) < rootInt a u c ∧ rootInt a u c < posn u s ∨
        posn u s < rootInt a u c ∧ rootInt a u c < posn u (r * (a / u))) := fun c => by
    rw [← lt_root_iff hu, ← lt_root_iff hu, ← root_lt_iff hu, ← root_lt_iff hu, Set.uIoo,
      Set.mem_Ioo, min_lt_iff, lt_max_iff]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact (lt_asymm h1 h2).elim
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨h1, h2⟩
      · exact (lt_asymm h1 h2).elim
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨.inl h1, .inr h2⟩
      · exact ⟨.inr h1, .inl h2⟩
  constructor
  · intro h i _ j _ hij hc
    obtain ⟨c₀, h1, h2⟩ := h (i, j) hij ((key _).2 hc)
    refine ⟨c₀.1, mem_range.2 (Nat.lt_succ_of_le h1.1), c₀.2,
      mem_range.2 (Nat.lt_succ_of_le h1.2), ?_⟩
    rwa [root_eq_iff hu, root_eq_iff hu] at h2
  · intro h c hc hc'
    have h3 : c.1 < N ∧ c.2 < N := by
      rw [area] at hc
      constructor <;> nlinarith [Nat.zero_le c.1, Nat.zero_le c.2]
    obtain ⟨i', hi, j', hj, h2⟩ := h c.1 (mem_range.2 h3.1) c.2 (mem_range.2 h3.2) hc
      ((key c).1 hc')
    refine ⟨(i', j'), ⟨Nat.lt_succ_iff.1 (mem_range.1 hi), Nat.lt_succ_iff.1 (mem_range.1 hj)⟩, ?_⟩
    rwa [root_eq_iff hu, root_eq_iff hu]

/-- A locus at positive nonintegral rank from a computation on the positions up to the cap. -/
lemma locus_of_check (ha : 0 < a) (hu : 0 < u) {r : ℝ} (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) {k : ℕ}
    (hk : ⌈r⌉₊ = k) (hN : k + 1 ≤ N) {t₀ : ℤ} (ht₀ : posn u (r * (a / u)) = t₀) {S : ℤ → Prop}
    (hS : ∀ t ∈ Finset.Icc (0 : ℤ) (2 * (a * k)), Check a u N t₀ t ↔ S t)
    (hS' : ∀ t, S t → t ∈ Finset.Icc (0 : ℤ) (2 * (a * k))) (s : ℝ) :
    s ∈ locus r (a / u) N ↔ S (posn u s) := by
  have hD : (0 : ℝ) < a / u := div_pos (by exact_mod_cast ha) (by exact_mod_cast hu)
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have h1 := mem_locus_iff_check (N := N) (r := r) (s := s) ha hu
  rw [ht₀] at h1
  constructor
  · intro hs
    have h2 := locus_subset_cap hD hr hr' (hk ▸ hN) hs
    rw [hk] at h2
    refine (hS _ (Finset.mem_Icc.2 ⟨?_, ?_⟩)).1 (h1.1 hs)
    · have := (le_posn_iff (u := u) (x := s) (m := 0)).2 (by
        rw [Int.cast_zero]; exact mul_nonneg hu'.le h2.1)
      simpa using this
    · refine posn_le_iff.2 ?_
      have h3 := mul_le_mul_of_nonneg_left h2.2 hu'.le
      push_cast
      refine h3.trans (le_of_eq ?_)
      field_simp
  · intro hs
    exact h1.2 ((hS _ (hS' _ hs)).2 hs)

/-! ### Table 1 -/

lemma posn_eq (u : ℕ) {x : ℝ} (n : ℤ) (h1 : (n : ℝ) < u * x) (h2 : (u * x : ℝ) < n + 1) :
    posn u x = 2 * n + 1 := by
  have h3 := lt_posn_iff.2 h1
  have h4 := (posn_lt_iff (u := u) (x := x) (m := n + 1)).2 (by push_cast; exact h2)
  omega

lemma not_int_half (n : ℤ) (h : ¬ 2 ∣ n) (m : ℤ) : (n : ℝ) / 2 ≠ m := fun h1 => by
  rw [div_eq_iff two_ne_zero] at h1
  exact h ⟨m, by rw [mul_comm]; exact_mod_cast h1⟩

/-- The entry of Table 1 at `r = n/2`, `n` odd, and `d = 2D` with `D` an integer. -/
lemma locus_half {D k : ℕ} {n : ℤ} (hD : 0 < D) (hn : 0 < n) (hn' : ¬ 2 ∣ n)
    (hk : n = 2 * k - 1) (hN : k + 1 ≤ N) {t₀ : ℤ} (ht₀ : t₀ = n * D) {S : ℤ → Prop}
    (hS : ∀ t ∈ Finset.Icc (0 : ℤ) (2 * (D * k)), Check D 1 N t₀ t ↔ S t)
    (hS' : ∀ t, S t → t ∈ Finset.Icc (0 : ℤ) (2 * (D * k))) (s : ℝ) :
    s ∈ locus (n / 2) D N ↔ S (posn 1 s) := by
  have h1 : ((D : ℝ) / ((1 : ℕ) : ℝ)) = D := by simp
  have h2 : (0 : ℝ) < n / 2 := by positivity
  have h3 : (n : ℝ) = 2 * k - 1 := by exact_mod_cast hk
  rw [← h1]
  refine locus_of_check hD one_pos h2 (not_int_half n hn') (k := k) ?_ hN ?_ hS hS' s
  · have hk0 : k ≠ 0 := by rintro rfl; omega
    rw [Nat.ceil_eq_iff hk0]
    have : ((k - 1 : ℕ) : ℝ) = k - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [this, h3]
    constructor <;> linarith
  · rw [h1, ht₀]
    rcases Int.even_or_odd (n * D) with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [show n * D = 2 * m by omega, posn_eq_iff]
      have : (n * D : ℝ) = m + m := by exact_mod_cast hm
      push_cast; linarith
    · rw [hm]
      have : (n * D : ℝ) = 2 * m + 1 := by exact_mod_cast hm
      exact posn_eq 1 m (by push_cast; linarith) (by push_cast; linarith)

lemma posn_one_eq (m : ℤ) (s : ℝ) : posn 1 s = 2 * m ↔ s = m := by
  rw [posn_eq_iff, Nat.cast_one, one_mul]

lemma posn_one_mem (m n : ℤ) (s : ℝ) : (2 * m ≤ posn 1 s ∧ posn 1 s ≤ 2 * n) ↔
    s ∈ Set.Icc (m : ℝ) n := by
  rw [le_posn_iff, posn_le_iff, Nat.cast_one, one_mul, Set.mem_Icc]

/-- Table 1, row `(3/2, 2)`: no change with `N`. -/
theorem table_row_one (hN : N ∈ ({4, 6, 8, 9, 10} : Finset ℕ)) :
    locus (3 / 2) 1 N = {0} ∪ Set.Icc 1 2 := by
  ext s
  have h := locus_half (N := N) (D := 1) (k := 2) (n := 3) (t₀ := 3)
    (S := fun t => t = 2 * 0 ∨ 2 * 1 ≤ t ∧ t ≤ 2 * 2)
    (by norm_num) (by norm_num) (by decide) rfl
    (by simp only [Finset.mem_insert, Finset.mem_singleton] at hN; omega) (by norm_num)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hN
      rcases hN with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
    (fun t ht => by rw [Finset.mem_Icc]; push_cast; omega) s
  simp only [posn_one_eq, posn_one_mem] at h
  push_cast at h
  exact h

/-- Table 1, row `(3/2, 4)`: no change with `N`. -/
theorem table_row_two (hN : N ∈ ({4, 6, 8, 9, 10} : Finset ℕ)) :
    locus (3 / 2) 2 N = {0} ∪ Set.Icc 2 4 := by
  ext s
  have h := locus_half (N := N) (D := 2) (k := 2) (n := 3) (t₀ := 6)
    (S := fun t => t = 2 * 0 ∨ 2 * 2 ≤ t ∧ t ≤ 2 * 4)
    (by norm_num) (by norm_num) (by decide) rfl
    (by simp only [Finset.mem_insert, Finset.mem_singleton] at hN; omega) (by norm_num)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hN
      rcases hN with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
    (fun t ht => by rw [Finset.mem_Icc]; push_cast; omega) s
  simp only [posn_one_eq, posn_one_mem] at h
  push_cast at h
  exact h

/-- Table 1, row `(3/2, 6)`, `N = 4`. -/
theorem table_row_three_a :
    locus (3 / 2) 3 4 = {0} ∪ Set.Icc 3 6 := by
  ext s
  have h := locus_half (N := 4) (D := 3) (k := 2) (n := 3) (t₀ := 9)
    (S := fun t => t = 2 * 0 ∨ 2 * 3 ≤ t ∧ t ≤ 2 * 6)
    (by norm_num) (by norm_num) (by decide) rfl
    (by norm_num) (by norm_num)
    (by decide +kernel)
    (fun t ht => by rw [Finset.mem_Icc]; push_cast; omega) s
  simp only [posn_one_eq, posn_one_mem] at h
  push_cast at h
  exact h

/-- Table 1, row `(3/2, 6)`, `N = 6` and `8`. -/
theorem table_row_three_b (hN : N ∈ ({6, 8} : Finset ℕ)) :
    locus (3 / 2) 3 N = {0} ∪ Set.Icc 3 5 ∪ {6} := by
  ext s
  have h := locus_half (N := N) (D := 3) (k := 2) (n := 3) (t₀ := 9)
    (S := fun t => (t = 2 * 0 ∨ 2 * 3 ≤ t ∧ t ≤ 2 * 5) ∨ t = 2 * 6)
    (by norm_num) (by norm_num) (by decide) rfl
    (by simp only [Finset.mem_insert, Finset.mem_singleton] at hN; omega) (by norm_num)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hN
      rcases hN with rfl | rfl <;> decide +kernel)
    (fun t ht => by rw [Finset.mem_Icc]; push_cast; omega) s
  simp only [posn_one_eq, posn_one_mem] at h
  push_cast at h
  exact h

/-- Table 1, row `(3/2, 6)`, `N = 9` and `10`. -/
theorem table_row_three_c (hN : N ∈ ({9, 10} : Finset ℕ)) :
    locus (3 / 2) 3 N = {0} ∪ {3} ∪ Set.Icc 4 5 ∪ {6} := by
  ext s
  have h := locus_half (N := N) (D := 3) (k := 2) (n := 3) (t₀ := 9)
    (S := fun t => ((t = 2 * 0 ∨ t = 2 * 3) ∨ 2 * 4 ≤ t ∧ t ≤ 2 * 5) ∨ t = 2 * 6)
    (by norm_num) (by norm_num) (by decide) rfl
    (by simp only [Finset.mem_insert, Finset.mem_singleton] at hN; omega) (by norm_num)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hN
      rcases hN with rfl | rfl <;> decide +kernel)
    (fun t ht => by rw [Finset.mem_Icc]; push_cast; omega) s
  simp only [posn_one_eq, posn_one_mem] at h
  push_cast at h
  exact h

/-- Table 1, row `(3/2, 8)`, `N = 4`. -/
theorem table_row_four_a :
    locus (3 / 2) 4 4 = {0} ∪ Set.Icc 4 8 := by
  ext s
  have h := locus_half (N := 4) (D := 4) (k := 2) (n := 3) (t₀ := 12)
    (S := fun t => t = 2 * 0 ∨ 2 * 4 ≤ t ∧ t ≤ 2 * 8)
    (by norm_num) (by norm_num) (by decide) rfl
    (by norm_num) (by norm_num)
    (by decide +kernel)
    (fun t ht => by rw [Finset.mem_Icc]; push_cast; omega) s
  simp only [posn_one_eq, posn_one_mem] at h
  push_cast at h
  exact h

/-- Table 1, row `(3/2, 8)`, `N = 6` to `10`. -/
theorem table_row_four_b (hN : N ∈ ({6, 8, 9, 10} : Finset ℕ)) :
    locus (3 / 2) 4 N = {0} ∪ Set.Icc 4 7 ∪ {8} := by
  ext s
  have h := locus_half (N := N) (D := 4) (k := 2) (n := 3) (t₀ := 12)
    (S := fun t => (t = 2 * 0 ∨ 2 * 4 ≤ t ∧ t ≤ 2 * 7) ∨ t = 2 * 8)
    (by norm_num) (by norm_num) (by decide) rfl
    (by simp only [Finset.mem_insert, Finset.mem_singleton] at hN; omega) (by norm_num)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hN
      rcases hN with rfl | rfl | rfl | rfl <;> decide +kernel)
    (fun t ht => by rw [Finset.mem_Icc]; push_cast; omega) s
  simp only [posn_one_eq, posn_one_mem] at h
  push_cast at h
  exact h

/-- Table 1, row `(5/2, 8)`, `N = 4` and `6`. -/
theorem table_row_five_a (hN : N ∈ ({4, 6} : Finset ℕ)) :
    locus (5 / 2) 4 N = {0} ∪ {4} ∪ Set.Icc 8 12 := by
  ext s
  have h := locus_half (N := N) (D := 4) (k := 3) (n := 5) (t₀ := 20)
    (S := fun t => (t = 2 * 0 ∨ t = 2 * 4) ∨ 2 * 8 ≤ t ∧ t ≤ 2 * 12)
    (by norm_num) (by norm_num) (by decide) rfl
    (by simp only [Finset.mem_insert, Finset.mem_singleton] at hN; omega) (by norm_num)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hN
      rcases hN with rfl | rfl <;> decide +kernel)
    (fun t ht => by rw [Finset.mem_Icc]; push_cast; omega) s
  simp only [posn_one_eq, posn_one_mem] at h
  push_cast at h
  exact h

/-- Table 1, row `(5/2, 8)`, `N = 8` to `10`. -/
theorem table_row_five_b (hN : N ∈ ({8, 9, 10} : Finset ℕ)) :
    locus (5 / 2) 4 N = {0} ∪ {4} ∪ Set.Icc 8 11 ∪ {12} := by
  ext s
  have h := locus_half (N := N) (D := 4) (k := 3) (n := 5) (t₀ := 20)
    (S := fun t => ((t = 2 * 0 ∨ t = 2 * 4) ∨ 2 * 8 ≤ t ∧ t ≤ 2 * 11) ∨ t = 2 * 12)
    (by norm_num) (by norm_num) (by decide) rfl
    (by simp only [Finset.mem_insert, Finset.mem_singleton] at hN; omega) (by norm_num)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hN
      rcases hN with rfl | rfl | rfl <;> decide +kernel)
    (fun t ht => by rw [Finset.mem_Icc]; push_cast; omega) s
  simp only [posn_one_eq, posn_one_mem] at h
  push_cast at h
  exact h

/-! ### The pair `(3/2, 3)` -/

lemma posn_two_eq (m : ℤ) (s : ℝ) : posn 2 s = 2 * m ↔ s = m / 2 := by
  rw [posn_eq_iff, eq_div_iff two_ne_zero, mul_comm s, Nat.cast_ofNat]

lemma posn_two_mem (m n : ℤ) (s : ℝ) : (2 * m ≤ posn 2 s ∧ posn 2 s ≤ 2 * n) ↔
    s ∈ Set.Icc (m / 2 : ℝ) (n / 2) := by
  rw [le_posn_iff, posn_le_iff, Nat.cast_ofNat, Set.mem_Icc, div_le_iff₀' two_pos,
    le_div_iff₀' two_pos]

lemma locus_three (hN : 3 ≤ N) {S : ℤ → Prop}
    (hS : ∀ t ∈ Finset.Icc (0 : ℤ) (2 * ((3 : ℕ) * (2 : ℕ))), Check 3 2 N 9 t ↔ S t)
    (hS' : ∀ t, S t → t ∈ Finset.Icc (0 : ℤ) (2 * ((3 : ℕ) * (2 : ℕ)))) (s : ℝ) :
    s ∈ locus (3 / 2) (3 / 2) N ↔ S (posn 2 s) := by
  have h1 : ((3 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 3 / 2 := by norm_num
  have h2 := locus_of_check (a := 3) (u := 2) (N := N) (r := 3 / 2) (k := 2) (t₀ := 9) (S := S)
    (by norm_num) (by norm_num) (by norm_num) (fun m => by simpa using not_int_half 3 (by decide) m)
    (by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num) hN
    (by rw [h1]; exact posn_eq 2 4 (by norm_num) (by norm_num)) hS hS' s
  rwa [h1] at h2

/-- After eq. (98): at `(3/2, 3)` the locus for `N = 5` is `{0} ∪ [3/2, 3]`. -/
theorem locus_three_half_three_five : locus (3 / 2) (3 / 2) 5 = {0} ∪ Set.Icc (3 / 2) 3 := by
  ext s
  have h := locus_three (N := 5) (S := fun t => t = 2 * 0 ∨ 2 * 3 ≤ t ∧ t ≤ 2 * 6) (by norm_num)
    (by decide +kernel) (fun t ht => by rw [Finset.mem_Icc]; push_cast; omega) s
  simp only [posn_two_eq, posn_two_mem] at h
  norm_num at h
  exact h

/-- Remark 9.1 and eq. (98): at `(3/2, 3)` the locus is `{0, 3/2} ∪ [2, 3]` for `6 ≤ N ≤ 11`. -/
theorem locus_three_half_three_six (hN : N ∈ Finset.Icc 6 11) :
    locus (3 / 2) (3 / 2) N = {0} ∪ {3 / 2} ∪ Set.Icc 2 3 := by
  ext s
  have h := locus_three (N := N) (S := fun t => (t = 2 * 0 ∨ t = 2 * 3) ∨ 2 * 4 ≤ t ∧ t ≤ 2 * 6)
    (by rw [Finset.mem_Icc] at hN; omega)
    (by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hN
      interval_cases N <;> decide +kernel)
    (fun t ht => by rw [Finset.mem_Icc]; push_cast; omega) s
  simp only [posn_two_eq, posn_two_mem] at h
  norm_num at h
  exact h

/-- Remark 9.1: at `(3/2, 3)` the upper edge erodes at degree `12`, where the locus is
`{0, 3/2} ∪ [2, 5/2] ∪ {3}`. -/
theorem locus_three_half_three_twelve :
    locus (3 / 2) (3 / 2) 12 = {0} ∪ {3 / 2} ∪ Set.Icc 2 (5 / 2) ∪ {3} := by
  ext s
  have h := locus_three (N := 12)
    (S := fun t => ((t = 2 * 0 ∨ t = 2 * 3) ∨ 2 * 4 ≤ t ∧ t ≤ 2 * 5) ∨ t = 2 * 6) (by norm_num)
    (by decide +kernel) (fun t ht => by rw [Finset.mem_Icc]; push_cast; omega) s
  simp only [posn_two_eq, posn_two_mem] at h
  norm_num at h
  exact h

end GindikinRank
