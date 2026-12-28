/-
"The Barnes--Gindikin Symbol at Fractional Rank", the explicit loci of Sections 9 to 11: the table
of all-degree loci and least stabilizing cutoffs in Section 10, the loci (108) at the step `D = 4`,
the loci at negative rank (115) and (116), the partitions with a negative pivot that the paper
names, (98), (99), (117) and the rectangle of Remark 9.1, the pair `(4/3, 3)` after
Proposition 9.10, and `N_er = ∞` after Corollary 10.2.

A pair `(r, d)` of the paper is `(r, D)` here, with `D = d/2`. The partition `(j^i)` is
`rect (i - 1, j - 1)`.
-/
import GindikinRank.IntegralStep
import GindikinRank.Staircase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace GindikinRank

open Finset

variable {r D : ℝ}

/-! ### Integral steps outside the exact regimes -/

/-- Corollary 10.14 with the values of the ceiling and floor functions as hypotheses. -/
lemma integral_step_values {D k f n : ℕ} (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hν : ∀ m : ℤ, (D : ℝ) * (k - r) ≠ m) (hk : ⌈r⌉₊ = k) (hf : ⌊r * D⌋ = f)
    (hn : ⌈(D : ℝ) * (k - r)⌉₊ = n) :
    (∀ s, s ∈ locusInf r D ↔ (∃ j < k, s = (j : ℝ) * D) ∨ ((f : ℝ) ≤ s ∧ s ≤ f + 1) ∨
        ∃ m : ℕ, f + 1 < m ∧ m ≤ k * D ∧ s = m) ∧
      IsLeast {N | Stab r D N} ((k + 1) * min (n + 1) D) := by
  subst hk
  have h1 := locusInf_integral_step hD hr hr' hν
  have h2 := leastCutoff_integral_step hD hr hr' hν
  rw [defect, hn] at h2
  refine ⟨fun s => ?_, h2⟩
  rw [h1, hf]
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc, Int.cast_natCast, or_assoc]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨m, h3, h4, rfl⟩
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
    exact ⟨m, by exact_mod_cast h3, by exact_mod_cast h4, by simp⟩
  · rintro ⟨m, h3, h4, rfl⟩
    exact ⟨m, by exact_mod_cast h3, by exact_mod_cast h4, by simp⟩

lemma ne_int_of_mul {x : ℝ} (b a : ℤ) (h : (b : ℝ) * x = a) (h' : ¬ b ∣ a) (m : ℤ) : x ≠ m := by
  rintro rfl
  exact h' ⟨m, by exact_mod_cast h.symm⟩

/-- The pair `(3/2, 6)`: `W_∞ = {0} ∪ {3} ∪ [4, 5] ∪ {6}`, with the least stabilizing cutoff
`9`. -/
theorem locus_three_half_six :
    locusInf (3 / 2) 3 = {0} ∪ {3} ∪ Set.Icc 4 5 ∪ {6} ∧ IsLeast {N | Stab (3 / 2) 3 N} 9 := by
  obtain ⟨h1, h2⟩ := integral_step_values (r := 3 / 2) (D := 3) (k := 2) (f := 4) (n := 2)
    (by norm_num) (by norm_num) (ne_int_of_mul 2 3 (by norm_num) (by norm_num))
    (ne_int_of_mul 2 3 (by norm_num) (by norm_num))
    (by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num) (by rw [Int.floor_eq_iff]; norm_num)
    (by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num)
  push_cast at h1 h2
  refine ⟨Set.ext fun s => (h1 s).trans ?_, by simpa using h2⟩
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc]
  constructor
  · rintro (⟨j, hj, rfl⟩ | h | ⟨m, h3, h4, rfl⟩)
    · interval_cases j <;> norm_num
    · norm_num at h ⊢; tauto
    · interval_cases m; norm_num
  · rintro (((rfl | rfl) | h) | rfl)
    · exact .inl ⟨0, by norm_num, by norm_num⟩
    · exact .inl ⟨1, by norm_num, by norm_num⟩
    · exact .inr (.inl (by norm_num; exact h))
    · exact .inr (.inr ⟨6, by norm_num, by norm_num, by norm_num⟩)

/-- The pair `(3/2, 10)`: `W_∞ = {0} ∪ {5} ∪ [7, 8] ∪ {9} ∪ {10}`, with the least stabilizing
cutoff `12`. -/
theorem locus_three_half_ten :
    locusInf (3 / 2) 5 = {0} ∪ {5} ∪ Set.Icc 7 8 ∪ {9} ∪ {10} ∧
      IsLeast {N | Stab (3 / 2) 5 N} 12 := by
  obtain ⟨h1, h2⟩ := integral_step_values (r := 3 / 2) (D := 5) (k := 2) (f := 7) (n := 3)
    (by norm_num) (by norm_num) (ne_int_of_mul 2 3 (by norm_num) (by norm_num))
    (ne_int_of_mul 2 5 (by norm_num) (by norm_num))
    (by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num) (by rw [Int.floor_eq_iff]; norm_num)
    (by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num)
  push_cast at h1 h2
  refine ⟨Set.ext fun s => (h1 s).trans ?_, by simpa using h2⟩
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc]
  constructor
  · rintro (⟨j, hj, rfl⟩ | h | ⟨m, h3, h4, rfl⟩)
    · interval_cases j <;> norm_num
    · norm_num at h ⊢; tauto
    · interval_cases m <;> norm_num
  · rintro ((((rfl | rfl) | h) | rfl) | rfl)
    · exact .inl ⟨0, by norm_num, by norm_num⟩
    · exact .inl ⟨1, by norm_num, by norm_num⟩
    · exact .inr (.inl (by norm_num; exact h))
    · exact .inr (.inr ⟨9, by norm_num, by norm_num, by norm_num⟩)
    · exact .inr (.inr ⟨10, by norm_num, by norm_num, by norm_num⟩)

/-- At `d = 8` all ranks with `0 < rD < 1`, among them `1/6`, `1/8`, `1/12` and `1/16`, have the
locus `W_∞ = [0, 1] ∪ {2} ∪ {3} ∪ {4}`, with the least stabilizing cutoff `8`. -/
theorem locus_first_chamber_eight (hr : 0 < r) (hr1 : r * 4 < 1) :
    locusInf r 4 = Set.Icc 0 1 ∪ {2} ∪ {3} ∪ {4} ∧ IsLeast {N | Stab r 4 N} 8 := by
  have g1 : ∀ m : ℤ, r ≠ m := by
    rintro m rfl
    have h1 : 0 < m := by exact_mod_cast hr
    have h2 : m * 4 < 1 := by exact_mod_cast hr1
    omega
  have g2 : ∀ m : ℤ, (4 : ℝ) * (1 - r) ≠ m := by
    intro m hm
    have h1 : (3 : ℝ) < m := by linarith
    have h2 : (m : ℝ) < 4 := by linarith
    have h3 : 3 < m := by exact_mod_cast h1
    have h4 : m < 4 := by exact_mod_cast h2
    omega
  obtain ⟨h1, h2⟩ := integral_step_values (r := r) (D := 4) (k := 1) (f := 0) (n := 4)
    (by norm_num) hr g1 (by simpa using g2)
    (by rw [Nat.ceil_eq_iff (by norm_num)]; constructor <;> norm_num <;> linarith)
    (by rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith)
    (by rw [Nat.ceil_eq_iff (by norm_num)]; constructor <;> norm_num <;> linarith)
  push_cast at h1 h2
  refine ⟨Set.ext fun s => (h1 s).trans ?_, by simpa using h2⟩
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc]
  constructor
  · rintro (⟨j, hj, rfl⟩ | h | ⟨m, h3, h4, rfl⟩)
    · interval_cases j; norm_num
    · norm_num at h ⊢; tauto
    · interval_cases m <;> norm_num
  · rintro (((h | rfl) | rfl) | rfl)
    · exact .inr (.inl (by norm_num; exact h))
    · exact .inr (.inr ⟨2, by norm_num, by norm_num, by norm_num⟩)
    · exact .inr (.inr ⟨3, by norm_num, by norm_num, by norm_num⟩)
    · exact .inr (.inr ⟨4, by norm_num, by norm_num, by norm_num⟩)

/-- The pair `(1/6, 8)`: `W_∞ = [0, 1] ∪ {2} ∪ {3} ∪ {4}`, with the least stabilizing cutoff
`8`. -/
theorem locus_sixth_eight :
    locusInf (1 / 6) 4 = Set.Icc 0 1 ∪ {2} ∪ {3} ∪ {4} ∧ IsLeast {N | Stab (1 / 6) 4 N} 8 :=
  locus_first_chamber_eight (by norm_num) (by norm_num)

/-- The pair `(3/4, 4)`: `W_∞ = {0} ∪ [1, 2]`, with the least stabilizing cutoff `4`. -/
theorem locus_three_quarter_four :
    locusInf (3 / 4) 2 = {0} ∪ Set.Icc 1 2 ∧ IsLeast {N | Stab (3 / 4) 2 N} 4 := by
  obtain ⟨h1, h2⟩ := integral_step_values (r := 3 / 4) (D := 2) (k := 1) (f := 1) (n := 1)
    (by norm_num) (by norm_num) (ne_int_of_mul 4 3 (by norm_num) (by norm_num))
    (ne_int_of_mul 2 1 (by norm_num) (by norm_num))
    (by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num) (by rw [Int.floor_eq_iff]; norm_num)
    (by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num)
  push_cast at h1 h2
  refine ⟨Set.ext fun s => (h1 s).trans ?_, by simpa using h2⟩
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc]
  constructor
  · rintro (⟨j, hj, rfl⟩ | h | ⟨m, h3, h4, rfl⟩)
    · interval_cases j; norm_num
    · norm_num at h ⊢; tauto
    · omega
  · rintro (rfl | h)
    · exact .inl ⟨0, by norm_num, by norm_num⟩
    · exact .inr (.inl (by norm_num; exact h))

/-- The pair `(-3/2, 1)`, dual to `(3/4, 4)`: `W_∞ = [-1, -1/2] ∪ {0}`, with the least stabilizing
cutoff `4`. -/
theorem locus_neg_three_half_one :
    locusInf (-3 / 2) (1 / 2) = Set.Icc (-1) (-1 / 2) ∪ {0} ∧
      IsLeast {N | Stab (-3 / 2) (1 / 2) N} 4 := by
  have h0 : (0 : ℝ) < 2 := by norm_num
  have h1 := locusInf_transpose h0 (3 / 4)
  have h2 := (leastCutoff_transpose (r := 3 / 4) (N := 4) h0).2 locus_three_quarter_four.2
  have h3 : -(3 / 4 * 2 : ℝ) = -3 / 2 := by norm_num
  rw [h3] at h1 h2
  refine ⟨?_, h2⟩
  rw [h1, locus_three_quarter_four.1]
  ext s
  simp only [Set.mem_image, Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc]
  constructor
  · rintro ⟨t, rfl | ⟨h4, h5⟩, rfl⟩
    · right; norm_num
    · left; constructor <;> linarith
  · rintro (⟨h4, h5⟩ | rfl)
    · exact ⟨-2 * s, .inr ⟨by linarith, by linarith⟩, by ring⟩
    · exact ⟨0, .inl rfl, by norm_num⟩

/-! ### The half-integral step `D = 3/2` -/

lemma root_three_half (c : ℕ × ℕ) : root (3 / 2) c = ((3 * c.1 - 2 * c.2 : ℤ) : ℝ) / 2 := by
  rw [root]; push_cast; ring

lemma notMem_three_half : (3 / 2 * (3 / 2) : ℝ) ∉ contentSet (3 / 2) := by
  rintro ⟨c, hc⟩
  rw [root_three_half] at hc
  have h1 : ((2 * (3 * c.1 - 2 * c.2) : ℤ) : ℝ) = ((9 : ℤ) : ℝ) := by push_cast at hc ⊢; linarith
  have h2 : (2 * (3 * c.1 - 2 * c.2) : ℤ) = 9 := by exact_mod_cast h1
  omega

lemma mem_cellsA_three_half {c : ℕ × ℕ} :
    c ∈ cellsA (3 / 2) (3 / 2) ↔ 5 ≤ (3 * c.1 - 2 * c.2 : ℤ) := by
  rw [mem_cellsA_iff_of_notMem notMem_three_half, root_three_half]
  constructor
  · intro h
    have h1 : ((9 : ℤ) : ℝ) < ((2 * (3 * c.1 - 2 * c.2) : ℤ) : ℝ) := by push_cast at h ⊢; linarith
    have h2 : (9 : ℤ) < 2 * (3 * c.1 - 2 * c.2) := by exact_mod_cast h1
    omega
  · intro h
    have h1 : ((5 : ℤ) : ℝ) ≤ ((3 * c.1 - 2 * c.2 : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at h1 ⊢; linarith

lemma mem_cellsB_three_half {c : ℕ × ℕ} :
    c ∈ cellsB (3 / 2) (3 / 2) ↔ (3 * c.1 - 2 * c.2 : ℤ) ≤ 4 := by
  rw [mem_cellsB_iff_of_notMem notMem_three_half, root_three_half]
  constructor
  · intro h
    have h1 : ((2 * (3 * c.1 - 2 * c.2) : ℤ) : ℝ) < ((9 : ℤ) : ℝ) := by push_cast at h ⊢; linarith
    have h2 : 2 * (3 * c.1 - 2 * c.2) < (9 : ℤ) := by exact_mod_cast h1
    omega
  · intro h
    have h1 : ((3 * c.1 - 2 * c.2 : ℤ) : ℝ) ≤ ((4 : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at h1 ⊢; linarith

lemma root_three_half_lt {c c' : ℕ × ℕ} : root (3 / 2) c < root (3 / 2) c' ↔
    (3 * c.1 - 2 * c.2 : ℤ) < 3 * c'.1 - 2 * c'.2 := by
  rw [root_three_half, root_three_half, div_lt_div_iff_of_pos_right two_pos, Int.cast_lt]

lemma root_three_half_eq {c : ℕ × ℕ} {m : ℤ} {x : ℝ} (hx : x = m / 2) : root (3 / 2) c = x ↔
    (3 * c.1 - 2 * c.2 : ℤ) = m := by
  rw [root_three_half, hx, div_left_inj' two_ne_zero, Int.cast_inj]

lemma recPlus_three_half : recPlus (3 / 2) (3 / 2) = {5 / 2, 3} := by
  ext s
  simp only [recPlus, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    mem_cellsA_three_half, root_three_half_lt]
  constructor
  · rintro ⟨c, h1, rfl, h2⟩
    rw [root_three_half_eq (m := 5) (by norm_num), root_three_half_eq (m := 6) (by norm_num)]
    have h3 := h2 (2, 0) (by norm_num)
    simp only at h3
    omega
  · rintro (rfl | rfl)
    · exact ⟨(3, 2), by norm_num, by norm_num [root], fun c' h1 h2 => by simp only at h2 ⊢; omega⟩
    · exact ⟨(2, 0), by norm_num, by norm_num [root], fun c' h1 h2 => by simp only at h2 ⊢; omega⟩

lemma recMinus_three_half : recMinus (3 / 2) (3 / 2) = {0, 3 / 2, 2} := by
  ext s
  simp only [recMinus, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    mem_cellsB_three_half, root_three_half_lt]
  constructor
  · rintro ⟨c, h1, rfl, h2⟩
    rw [root_three_half_eq (m := 0) (by norm_num), root_three_half_eq (m := 3) (by norm_num),
      root_three_half_eq (m := 4) (by norm_num)]
    have h3 := h2 (1, 0) (by norm_num)
    simp only at h3
    omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨(0, 0), by norm_num, by norm_num [root], fun c' h1 h2 => by simp only at h2 ⊢; omega⟩
    · exact ⟨(1, 0), by norm_num, by norm_num [root], fun c' h1 h2 => by simp only at h2 ⊢; omega⟩
    · exact ⟨(2, 1), by norm_num, by norm_num [root], fun c' h1 h2 => by simp only at h2 ⊢; omega⟩

lemma ends_three_half : ePlus (3 / 2) (3 / 2) = ((5 / 2 : ℝ) : EReal) ∧
    eMinus (3 / 2) (3 / 2) = ((2 : ℝ) : EReal) := by
  have h1 : ¬ ∃ m : ℤ, ((3 : ℕ) : ℝ) * (3 / 2) = m := by
    rintro ⟨m, hm⟩
    exact ne_int_of_mul (x := ((3 : ℕ) : ℝ) * (3 / 2)) 2 9 (by norm_num) (by norm_num) m hm
  have h2 := ePlus_rat (a := 3) (b := 2) (by norm_num) (by norm_num) (by decide) h1
  have h3 := eMinus_rat (a := 3) (b := 2) (by norm_num) (by norm_num) (by decide) h1
  have h4 : ⌈((3 : ℕ) : ℝ) * (3 / 2)⌉ = 5 := by rw [Int.ceil_eq_iff]; norm_num
  have h5 : ⌊((3 : ℕ) : ℝ) * (3 / 2)⌋ = 4 := by rw [Int.floor_eq_iff]; norm_num
  rw [h4] at h2
  rw [h5] at h3
  push_cast at h2 h3
  norm_num at h2 h3
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- The pair `(3/2, 3)`: `W_∞ = {0} ∪ {3/2} ∪ [2, 5/2] ∪ {3}`, with the least stabilizing cutoff
`12`. Here `D = 3/2` is not an integer. -/
theorem locus_three_half_three :
    locusInf (3 / 2) (3 / 2) = {0} ∪ {3 / 2} ∪ Set.Icc 2 (5 / 2) ∪ {3} ∧
      IsLeast {N | Stab (3 / 2) (3 / 2) N} 12 := by
  have hD : (0 : ℝ) < 3 / 2 := by norm_num
  obtain ⟨h1, h2⟩ := ends_three_half
  constructor
  · rw [locusInf_eq hD, recPlus_three_half, recMinus_three_half, h1, h2]
    ext s
    simp only [EReal.coe_le_coe_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_Icc]
    constructor
    · rintro ((h | h) | h)
      · rcases h with rfl | rfl | rfl <;> norm_num
      · exact .inl (.inr h)
      · rcases h with rfl | rfl <;> norm_num
    · rintro (((rfl | rfl) | h) | rfl)
      · exact .inl (.inl (.inl rfl))
      · exact .inl (.inl (.inr (.inl rfl)))
      · exact .inl (.inr h)
      · exact .inr (.inr rfl)
  · have h3 : IsLeast (cellsEPlus (3 / 2) (3 / 2)) (3, 2) := by
      have h4 : cellsEPlus (3 / 2) (3 / 2) = {c | root (3 / 2) c = root (3 / 2) (3, 2)} := by
        ext c
        rw [cellsEPlus, h1]
        simp only [Set.mem_ofPred_eq, EReal.coe_eq_coe_iff]
        norm_num [root]
      rw [h4]
      refine ⟨rfl, fun c hc => ?_⟩
      rw [Set.mem_ofPred_eq, root_three_half_eq (m := 5) (by norm_num [root])] at hc
      exact Prod.mk_le_mk.2 ⟨by omega, by omega⟩
    have h5 : IsLeast (cellsEMinus (3 / 2) (3 / 2)) (2, 1) := by
      have h4 : cellsEMinus (3 / 2) (3 / 2) = {c | root (3 / 2) c = root (3 / 2) (2, 1)} := by
        ext c
        rw [cellsEMinus, h2]
        simp only [Set.mem_ofPred_eq, EReal.coe_eq_coe_iff]
        norm_num [root]
      rw [h4]
      refine ⟨rfl, fun c hc => ?_⟩
      rw [Set.mem_ofPred_eq, root_three_half_eq (m := 4) (by norm_num [root])] at hc
      exact Prod.mk_le_mk.2 ⟨by omega, by omega⟩
    exact leastCutoff_eq_max hD (.inl ⟨3 / 2, by norm_num⟩) h3 h5

/-! ### Negative pivots -/

lemma mul_neg_iff_of_pos {x y : ℝ} (hx : 0 < x) : x * y < 0 ↔ y < 0 := by
  rw [← not_le, ← not_le, mul_nonneg_iff_of_pos_left hx]

lemma cells_rect (c : ℕ × ℕ) : (rect c).cells = range (c.1 + 1) ×ˢ range (c.2 + 1) := by
  ext c'
  rw [rect, mem_Iic, mem_product, mem_range, mem_range, Nat.lt_succ_iff, Nat.lt_succ_iff]
  rfl

/-- Eq. (98): at `r = 3/2`, `d = 3` the pivot of `λ = (2, 2, 2)` is negative at `s = 13/8`, a point
of the band `[3/2, 3]` near its lower end. Here `F_λ(rD) < 0` and `F_λ(s) > 0`. -/
theorem below_witness : cellPoly (3 / 2) (rect (2, 1)) (3 / 2 * (3 / 2)) < 0 ∧
    0 < cellPoly (3 / 2) (rect (2, 1)) (13 / 8) ∧
      pivot (3 / 2) (3 / 2) (rect (2, 1)) (13 / 8) < 0 := by
  have h1 : cellPoly (3 / 2) (rect (2, 1)) (3 / 2 * (3 / 2)) < 0 := by
    norm_num [cellPoly, cells_rect, prod_product, prod_range_succ, root]
  have h2 : 0 < cellPoly (3 / 2) (rect (2, 1)) (13 / 8) := by
    norm_num [cellPoly, cells_rect, prod_product, prod_range_succ, root]
  exact ⟨h1, h2, div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 h2)
    (pivot_den_pos (by norm_num) _)⟩

/-- Remark 9.1: at `r = 3/2`, `d = 3` the pivot of `λ = (3, 3, 3, 3)` is negative for
`5/2 < s < 3`, that is, up to the upper end of the band. Here `F_λ(rD) > 0` and `F_λ(s) < 0`. -/
theorem above_witness : 0 < cellPoly (3 / 2) (rect (3, 2)) (3 / 2 * (3 / 2)) ∧
    ∀ s ∈ Set.Ioo (5 / 2 : ℝ) 3, cellPoly (3 / 2) (rect (3, 2)) s < 0 ∧
      pivot (3 / 2) (3 / 2) (rect (3, 2)) s < 0 := by
  have h1 : 0 < cellPoly (3 / 2) (rect (3, 2)) (3 / 2 * (3 / 2)) := by
    norm_num [cellPoly, cells_rect, prod_product, prod_range_succ, root]
  refine ⟨h1, fun s ⟨h2, h3⟩ => ?_⟩
  have h4 : cellPoly (3 / 2) (rect (3, 2)) s =
      s * (s + 1) * (s + 2) * (s - 3 / 2) * (s - 1 / 2) * (s + 1 / 2) * (s - 2) * (s - 1) *
        (s - 5 / 2) * ((s - 7 / 2) * (s - 9 / 2)) * (s - 3) := by
    simp only [cellPoly, cells_rect, prod_product, prod_range_succ, prod_range_zero, root]
    push_cast; ring
  have h5 : cellPoly (3 / 2) (rect (3, 2)) s < 0 := by
    have a1 : 0 < s - 3 / 2 := by linarith
    have a2 : 0 < s - 1 / 2 := by linarith
    have a3 : 0 < s - 2 := by linarith
    have a4 : 0 < s - 1 := by linarith
    have a5 : 0 < s - 5 / 2 := by linarith
    have a6 : 0 < (s - 7 / 2) * (s - 9 / 2) :=
      mul_pos_of_neg_of_neg (by linarith) (by linarith)
    rw [h4]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  exact ⟨h5, div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h5) (pivot_den_pos (by norm_num) _)⟩

/-- Eq. (117): at `r = -3/2`, `d = 1` the pivot of `λ = (2, 2)` is negative at `s = -3/8`. -/
theorem neg_witness : cellPoly (1 / 2) (rect (1, 1)) (-3 / 2 * (1 / 2)) < 0 ∧
    0 < cellPoly (1 / 2) (rect (1, 1)) (-3 / 8) ∧
      pivot (-3 / 2) (1 / 2) (rect (1, 1)) (-3 / 8) < 0 := by
  have h1 : cellPoly (1 / 2) (rect (1, 1)) (-3 / 2 * (1 / 2)) < 0 := by
    norm_num [cellPoly, cells_rect, prod_product, prod_range_succ, root]
  have h2 : 0 < cellPoly (1 / 2) (rect (1, 1)) (-3 / 8) := by
    norm_num [cellPoly, cells_rect, prod_product, prod_range_succ, root]
  exact ⟨h1, h2, div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 h2)
    (pivot_den_pos (by norm_num) _)⟩

/-- Eq. (99): `F_λ(s) = s(s + 1)(s - 3)(s - 4)(s - 7)(s - 8)` for `λ = (2, 2, 2)` and `D = 4`, and
at `(3/2, 8)` the pivot of `λ` is negative in the band `[4, 8]` exactly on the open cell
`(7, 8)`. -/
theorem pivot_222 (s : ℝ) : cellPoly 4 (rect (2, 1)) s =
      s * (s + 1) * (s - 3) * (s - 4) * (s - 7) * (s - 8) ∧
    (s ∈ Set.Icc 4 8 → (pivot (3 / 2) 4 (rect (2, 1)) s < 0 ↔ s ∈ Set.Ioo 7 8)) := by
  have h1 : ∀ s : ℝ, cellPoly 4 (rect (2, 1)) s =
      s * (s + 1) * (s - 3) * (s - 4) * (s - 7) * (s - 8) := fun s => by
    simp only [cellPoly, cells_rect, prod_product, prod_range_succ, prod_range_zero, root]
    push_cast; ring
  refine ⟨h1 s, fun hs => ?_⟩
  have h2 : 0 < cellPoly 4 (rect (2, 1)) (3 / 2 * 4) := by rw [h1]; norm_num
  have h3 : pivot (3 / 2) 4 (rect (2, 1)) s < 0 ↔ cellPoly 4 (rect (2, 1)) s < 0 := by
    rw [pivot, div_lt_iff₀ (pivot_den_pos (by norm_num) _), zero_mul]
    exact mul_neg_iff_of_pos h2
  obtain ⟨h4, h5⟩ := hs
  have h6 : 0 < s * (s + 1) * (s - 3) := by
    have h7 : 0 < s - 3 := by linarith
    positivity
  have h7 : s * (s + 1) * (s - 3) * (s - 4) * (s - 7) * (s - 8) =
      s * (s + 1) * (s - 3) * ((s - 4) * ((s - 7) * (s - 8))) := by ring
  rw [h3, h1, h7, mul_neg_iff_of_pos h6, Set.mem_Ioo]
  constructor
  · intro h8
    constructor
    · by_contra h9
      exact absurd h8 (not_lt.2 (mul_nonneg (by linarith)
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))))
    · refine lt_of_le_of_ne h5 fun h9 => ?_
      rw [h9] at h8; norm_num at h8
  · rintro ⟨h8, h9⟩
    exact mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg (by linarith) (by linarith))

/-- After eq. (99): the polynomial `F_λ`, `λ = (2, 2, 2)`, `D = 4`, is negative exactly on
`(-1, 0) ∪ (3, 4) ∪ (7, 8)`. -/
theorem cellPoly_222_neg_iff (s : ℝ) : cellPoly 4 (rect (2, 1)) s < 0 ↔
    s ∈ Set.Ioo (-1) 0 ∪ Set.Ioo 3 4 ∪ Set.Ioo 7 8 := by
  have h0 : cellPoly 4 (rect (2, 1)) s =
      ((s + 1) * s) * (((s - 3) * (s - 4)) * ((s - 7) * (s - 8))) := by
    rw [(pivot_222 s).1]; ring
  have key : ∀ a b : ℝ, a < b → ((s - a) * (s - b) < 0 ↔ a < s ∧ s < b) := fun a b hab => by
    rw [mul_neg_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨by linarith, by linarith⟩
      · exact absurd hab (by linarith)
    · rintro ⟨h1, h2⟩
      exact .inl ⟨by linarith, by linarith⟩
  have k1 := key (-1) 0 (by norm_num)
  have k2 := key 3 4 (by norm_num)
  have k3 := key 7 8 (by norm_num)
  rw [sub_neg_eq_add, sub_zero] at k1
  rw [h0]
  simp only [Set.mem_union, Set.mem_Ioo]
  constructor
  · intro h
    by_contra h1
    rw [not_or, not_or, ← k1, ← k2, ← k3, not_lt, not_lt, not_lt] at h1
    exact absurd h (not_lt.2 (mul_nonneg h1.1.1 (mul_nonneg h1.1.2 h1.2)))
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact mul_neg_of_neg_of_pos (k1.2 ⟨h1, h2⟩) (mul_pos
        (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        (mul_pos_of_neg_of_neg (by linarith) (by linarith)))
    · exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (mul_neg_of_neg_of_pos
        (k2.2 ⟨h1, h2⟩) (mul_pos_of_neg_of_neg (by linarith) (by linarith)))
    · exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (mul_neg_of_pos_of_neg
        (mul_pos (by linarith) (by linarith)) (k3.2 ⟨h1, h2⟩))

/-- After eq. (99): at `(3/2, 8)` and the cutoff `N = 6`, `λ = (2, 2, 2)` is the only partition with
a negative pivot for `7 < s < 8`, and the only one with pivot zero at `s = 7`. -/
theorem inertia_222 {μ : YoungDiagram} (hμ : μ.card ≤ 6) :
    (∀ s ∈ Set.Ioo (7 : ℝ) 8, (pivot (3 / 2) 4 μ s < 0 ↔ μ = rect (2, 1)) ∧
      pivot (3 / 2) 4 μ s ≠ 0) ∧ (pivot (3 / 2) 4 μ 7 = 0 ↔ μ = rect (2, 1)) := by
  have h1 : μ ≠ rect (2, 1) → ∀ s ∈ Set.Ico (7 : ℝ) 8, 0 < pivot (3 / 2) 4 μ s := by
    intro h s ⟨h2, h3⟩
    have h4 : (2, 1) ∉ μ := fun h4 => h (YoungDiagram.ext (eq_of_subset_of_card_le
      (YoungDiagram.cells_subset_iff.2 (rect_le_iff.2 h4)) (by
        change μ.card ≤ (rect (2, 1)).card
        rw [card_rect]; exact hμ)).symm)
    rw [pivot_pos_iff (by norm_num)]
    refine prod_pos fun c hc => ?_
    rcases Nat.lt_or_ge c.1 2 with h5 | h5
    · have h6 : root 4 c ≤ 4 := by
        have h7 : (c.1 : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 h5
        rw [root]; linarith [c.2.cast_nonneg (α := ℝ)]
      exact mul_pos (by linarith) (by linarith)
    · have h6 : c.2 = 0 := by
        by_contra h7
        exact h4 (mem_of_le ((YoungDiagram.mem_cells _).1 hc) ⟨h5, Nat.one_le_iff_ne_zero.2 h7⟩)
      have h7 : 8 ≤ root 4 c := by
        have h8 : (2 : ℝ) ≤ c.1 := by exact_mod_cast h5
        rw [root, h6]; push_cast; linarith
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  refine ⟨fun s hs => ⟨⟨fun h2 => ?_, fun h2 => ?_⟩, fun h2 => ?_⟩, fun h2 => ?_, fun h2 => ?_⟩
  · by_contra h3
    exact (h1 h3 s ⟨hs.1.le, hs.2⟩).not_gt h2
  · rw [h2]
    exact ((pivot_222 s).2 ⟨by linarith [hs.1], hs.2.le⟩).2 hs
  · by_cases h3 : μ = rect (2, 1)
    · rw [h3] at h2
      exact (((pivot_222 s).2 ⟨by linarith [hs.1], hs.2.le⟩).2 hs).ne h2
    · exact (h1 h3 s ⟨hs.1.le, hs.2⟩).ne' h2
  · by_contra h3
    exact (h1 h3 7 ⟨le_rfl, by norm_num⟩).ne' h2
  · rw [h2, pivot, (pivot_222 7).1]
    norm_num

/-- The example after Proposition 9.10: at `r = 4/3`, `d = 3` one has `ν = 1`, the set `M` is not
empty and condition (92) fails, but no diagram erodes the upper edge. -/
theorem no_erosion_four_thirds : defect (4 / 3) (3 / 2) = 1 ∧ (upperM (4 / 3) (3 / 2)).Nonempty ∧
    ¬ NoLattice (3 / 2) (defect (4 / 3) (3 / 2)) ∧
      ¬ ∃ μ, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        pivot (4 / 3) (3 / 2) μ (⌈(4 / 3 : ℝ)⌉₊ * (3 / 2) - ε) < 0 := by
  have h1 : ⌈(4 / 3 : ℝ)⌉₊ = 2 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  have h2 : defect (4 / 3) (3 / 2) = 1 := by rw [defect, h1]; norm_num
  have h3 : ((3, 2) : ℕ × ℕ) ∈ upperM (4 / 3) (3 / 2) := ⟨1, by rw [h1], by norm_num, by
    rw [h2]; norm_num⟩
  refine ⟨h2, ⟨_, h3⟩, fun h => ?_, ?_⟩
  · rw [noLattice_iff_upperM_eq_empty (by norm_num)] at h
    exact (h ▸ h3 : ((3, 2) : ℕ × ℕ) ∈ (∅ : Set (ℕ × ℕ)))
  rw [upper_edge_erodes_iff (by norm_num) (by norm_num) (ne_int_of_mul 3 4 (by norm_num)
    (by norm_num))]
  rintro ⟨μ, h4, h5⟩
  -- a cell of `M` lies in row 4 or below and in column 3 or beyond, and `(3, 2)` is in `Z`
  have h6 : countM (4 / 3) (3 / 2) μ = 0 := by
    classical
    rw [countM, card_eq_zero, filter_eq_empty_iff]
    rintro c hc ⟨t, h7, h8, h9⟩
    refine h4 (2, 1) (mem_of_le ((YoungDiagram.mem_cells _).1 hc) ?_) ⟨0, by rw [h1], by
      rw [h2]; norm_num⟩
    rw [h1] at h7
    refine ⟨by change 2 ≤ c.1; omega, ?_⟩
    have h10 : (0 : ℝ) < c.2 := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ t * (3 / 2))
      (by linarith)
    exact_mod_cast h10
  rw [h6] at h5
  exact absurd h5 (by decide)

/-- After Corollary 10.2: `N_er(r, 2/b) = ∞` for nonintegral `r > 0`. -/
theorem Ner_unit_numerator {b : ℕ} (hb : 0 < b) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    Ner r (1 / b) = ⊤ := by
  have h : IsEmpty {μ : YoungDiagram // ∃ s ∈ Set.Icc (⌊r⌋₊ * (1 / b : ℝ)) (⌈r⌉₊ * (1 / b : ℝ)),
      pivot r (1 / b) μ s < 0} := ⟨fun ⟨μ, s, hs, h1⟩ => by
    rw [mul_one_div, mul_one_div] at hs
    have h2 : s ∈ locusInf r (1 / b) := by
      rw [locusInf_unit_numerator hb hr hr']; exact .inr hs
    exact h1.not_ge (h2 μ)⟩
  rw [Ner, iInf_of_empty]

/-! ### The Albert step and negative rank -/

/-- Eq. (108): `W_∞(1/2, 8) = [0, 3] ∪ {4}` and `W_∞(1/4, 8) = [0, 2] ∪ {3, 4}`. -/
theorem locus_albert : locusInf (1 / 2) 4 = Set.Icc 0 3 ∪ {4} ∧
    locusInf (1 / 4) 4 = Set.Icc 0 2 ∪ {3, 4} := by
  have hc : ∀ r : ℝ, 0 < r → r ≤ 1 → ⌈r⌉₊ = 1 := fun r h1 h2 => by
    rw [Nat.ceil_eq_iff (by norm_num)]; exact ⟨by simpa using h1, by simpa using h2⟩
  have hf : ∀ r : ℝ, 0 ≤ r → r < 1 → ⌊r⌋₊ = 0 := fun r _ h2 => Nat.floor_eq_zero.2 h2
  have h1 := locusInf_integral_defect (r := 1 / 2) (D := 4) (n := 2) (by norm_num) (by norm_num)
    (ne_int_of_mul 2 1 (by norm_num) (by norm_num))
    (by rw [defect, hc _ (by norm_num) (by norm_num)]; norm_num)
  have h2 := locusInf_integral_defect (r := 1 / 4) (D := 4) (n := 3) (by norm_num) (by norm_num)
    (ne_int_of_mul 4 1 (by norm_num) (by norm_num))
    (by rw [defect, hc _ (by norm_num) (by norm_num)]; norm_num)
  rw [hf _ (by norm_num) (by norm_num)] at h1 h2
  rw [h1, h2]
  constructor
  · ext s
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
    norm_num
    constructor
    · rintro (h | ⟨l, h3, h4, rfl⟩)
      · exact .inl h
      · obtain rfl : l = 2 := by omega
        right; norm_num
    · rintro (h | rfl)
      · exact .inl h
      · exact .inr ⟨2, le_rfl, le_rfl, by norm_num⟩
  · ext s
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff,
      Set.mem_insert_iff]
    norm_num
    constructor
    · rintro (h | ⟨l, h3, h4, rfl⟩)
      · exact .inl h
      · interval_cases l <;> norm_num
    · rintro (h | rfl | rfl)
      · exact .inl h
      · exact .inr ⟨2, by norm_num, by norm_num, by norm_num⟩
      · exact .inr ⟨3, by norm_num, by norm_num, by norm_num⟩

/-- Eq. (115): for nonintegral `r > 0` with integral defect `ν = n`,
`W_∞(-rD, 4/d) = {-j : 0 ≤ j < ⌊r⌋} ∪ [-r - 1/D, -⌊r⌋] ∪ {-r - ℓ/D : 2 ≤ ℓ ≤ ν}`. -/
theorem locusInf_negative_rank {n : ℕ} (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hn : defect r D = n) : locusInf (-(r * D)) (1 / D) =
      {s : ℝ | ∃ j : ℕ, j < ⌊r⌋₊ ∧ s = -j} ∪ Set.Icc (-r - 1 / D) (-⌊r⌋₊) ∪
      {s : ℝ | ∃ l : ℕ, 2 ≤ l ∧ l ≤ n ∧ s = -r - l / D} := by
  rw [locusInf_transpose hD, locusInf_integral_defect hD hr hr' hn]
  ext s
  have key : ∀ t : ℝ, -t / D = s ↔ t = -(s * D) := fun t => by
    rw [div_eq_iff hD.ne']; constructor <;> intro h <;> linarith
  simp only [Set.mem_image, key, exists_eq_right, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc]
  refine or_congr (or_congr ?_ ?_) ?_
  · refine exists_congr fun j => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · exact mul_right_cancel₀ hD.ne' (by linarith)
    · rw [h]; ring
  · have h1 : -r - 1 / D = -(r * D + 1) / D := by field_simp; ring
    rw [h1, div_le_iff₀ hD, and_comm]
    refine and_congr ⟨fun h => by linarith, fun h => by linarith⟩ ⟨fun h => ?_, fun h => ?_⟩
    · exact le_of_mul_le_mul_right (by linarith) hD
    · have := mul_le_mul_of_nonneg_right h hD.le
      linarith
  · refine exists_congr fun l => and_congr_right fun _ => and_congr_right fun _ => ?_
    have h1 : -r - l / D = -(r * D + l) / D := by field_simp; ring
    rw [h1, eq_div_iff hD.ne']
    constructor <;> intro h <;> linarith

/-- Eq. (116): for real `ρ < 0` the points `-j`, `0 ≤ j ≤ ⌈-ρD⌉`, lie in `W_∞(ρ, d)`. The proof does
not use the sign of `ρ`; for `ρ ≥ 0` the natural number `⌈-ρD⌉₊` is `0`. -/
theorem negative_grid (hD : 0 < D) (ρ : ℝ) {j : ℕ} (hj : j ≤ ⌈-(ρ * D)⌉₊) :
    -(j : ℝ) ∈ locusInf ρ D := by
  rw [← mem_locusInf_transpose hD, neg_neg]
  have h1 := grid_mem (one_div_pos.2 hD) hj
  rwa [mul_one_div] at h1

end GindikinRank
