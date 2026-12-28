/-
"The Barnes--Gindikin Symbol at Fractional Rank", Corollary 10.14: the all-degree locus and the
least cutoff at an integral step `D = d/2` when the defect `ν = D(⌈r⌉ - r)` is not an integer.

Here the cell roots are the integers and `rD` is not one of them. The records of Theorem 10.12
are listed, and the cells `c₊`, `c₋` are computed.
-/
import GindikinRank.RationalStep
import GindikinRank.UpperEdge

namespace GindikinRank

variable {r s : ℝ} {D : ℕ} {c : ℕ × ℕ}

/-- The data used below: `rD` is not an integer, and `(k-1)D ≤ ⌊rD⌋ < rD < ⌊rD⌋ + 1 ≤ kD`. -/
lemma intStep_spec (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) (hν : ∀ m : ℤ, defect r D ≠ m) :
    (∀ m : ℤ, r * D ≠ m) ∧ ((⌈r⌉₊ : ℤ) - 1) * D ≤ ⌊r * D⌋ ∧ (⌊r * D⌋ : ℝ) < r * D ∧
      ⌊r * D⌋ + 1 ≤ (⌈r⌉₊ : ℤ) * D := by
  obtain ⟨h1, h2, h3⟩ := ceil_spec hr hr'
  have h0 : ∀ m : ℤ, r * D ≠ m := by
    intro m hm
    refine hν (⌈r⌉₊ * D - m) ?_
    have := rD_eq r (D : ℝ)
    push_cast; linarith
  have h4 : ((⌈r⌉₊ : ℕ) : ℝ) = ⌊r⌋₊ + 1 := by rw [h1]; push_cast; rfl
  refine ⟨h0, Int.le_floor.2 ?_, lt_of_le_of_ne (Int.floor_le _) (h0 _).symm, ?_⟩
  · push_cast; rw [h4]
    have : (0 : ℝ) ≤ D := by positivity
    nlinarith
  · refine Int.add_one_le_iff.2 (Int.floor_lt.2 (lt_of_le_of_ne ?_ (h0 _)))
    push_cast
    gcongr
    exact Nat.le_ceil r

lemma root_ceil (k : ℕ) (m : ℤ) (hm : m ≤ (k : ℤ) * D) :
    root (D : ℝ) (k, ((k : ℤ) * D - m).toNat) = m := by
  have h : ((((k : ℤ) * D - m).toNat : ℕ) : ℝ) = (k : ℝ) * D - m := by
    have : ((((k : ℤ) * D - m).toNat : ℕ) : ℤ) = (k : ℤ) * D - m := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  rw [root, h]; ring

lemma int_of_root (h : root (D : ℝ) c = s) : ∃ m : ℤ, s = m :=
  ⟨c.1 * D - c.2, by rw [← h, root]; push_cast; rfl⟩

/-- Corollary 10.14, the locus: for `D ∈ ℤ_{>0}`, nonintegral `r > 0`, nonintegral defect
`ν = D(⌈r⌉ - r)` and `k = ⌈r⌉`,
`W_∞(r, d) = {jD : 0 ≤ j < k} ∪ [⌊rD⌋, ⌊rD⌋ + 1] ∪ {m ∈ ℤ : ⌊rD⌋ + 1 < m ≤ kD}`. -/
theorem locusInf_integral_step (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hν : ∀ m : ℤ, defect r D ≠ m) : locusInf r D =
      {s : ℝ | ∃ j : ℕ, j < ⌈r⌉₊ ∧ s = j * D} ∪ Set.Icc (⌊r * D⌋ : ℝ) (⌊r * D⌋ + 1) ∪
      {s : ℝ | ∃ m : ℤ, ⌊r * D⌋ + 1 < m ∧ m ≤ ⌈r⌉₊ * D ∧ s = m} := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨h0, h1, h2, h3⟩ := intStep_spec hr hr' hν
  obtain ⟨h4, h5, h6⟩ := ceil_spec hr hr'
  have hroot : ∀ c, root (D : ℝ) c ≠ r * D := by
    intro c hc
    obtain ⟨m, hm⟩ := int_of_root hc
    exact h0 m hm
  have h1' : ((⌈r⌉₊ : ℝ) - 1) * D ≤ ⌊r * D⌋ := by exact_mod_cast h1
  have h3' : (⌊r * D⌋ : ℝ) + 1 ≤ ⌈r⌉₊ * D := by exact_mod_cast h3
  have h7 := Int.lt_floor_add_one (r * D)
  ext s
  constructor
  · intro hs
    have hcap := locusInf_subset_cap hD' hr hr' hs
    have hc := (mem_locusInf_iff hD').1 hs
    simp only [hroot, false_or] at hc
    rcases lt_or_ge s ⌊r * D⌋ with h | h
    · refine .inl (.inl ?_)
      rcases lt_trichotomy s (((⌈r⌉₊ : ℝ) - 1) * D) with h8 | h8 | h8
      · have h9 : root (D : ℝ) (⌊r⌋₊, 0) = (⌈r⌉₊ - 1) * D := by
          rw [root_col, h4]; push_cast; ring
        obtain ⟨c₁, h10, h11⟩ := hc (⌊r⌋₊, 0) (by
          rw [h9, Set.uIoo_of_ge (h.trans h2).le]; exact ⟨h8, by linarith⟩)
        have h12 : c₁.2 = 0 := Nat.le_zero.1 h10.2
        have h13 : c₁.1 ≤ ⌊r⌋₊ := h10.1
        refine ⟨c₁.1, by omega, ?_⟩
        rw [← h11, root, h12]; simp
      · exact ⟨⌊r⌋₊, by omega, by rw [h8, h4]; push_cast; ring⟩
      · exfalso
        -- `s` is an integer, and the cell of row `k + 1` with root `s + 1` excludes it
        obtain ⟨c₁, -, h11⟩ := hc (⌈r⌉₊, ((⌈r⌉₊ : ℤ) * D - ⌊r * D⌋).toNat) (by
          rw [root_ceil _ _ (by omega), Set.uIoo_of_ge (h.trans h2).le]; exact ⟨h, h2⟩)
        obtain ⟨m, rfl⟩ := int_of_root h11
        have h12 : m + 1 ≤ ⌊r * D⌋ := by exact_mod_cast h
        have h12' : (m : ℝ) + 1 ≤ ⌊r * D⌋ := by exact_mod_cast h
        have h13 := root_ceil (D := D) ⌈r⌉₊ (m + 1) (by omega)
        obtain ⟨c₂, h14, h15⟩ := hc (⌈r⌉₊, ((⌈r⌉₊ : ℤ) * D - (m + 1)).toNat) (by
          rw [h13, Set.uIoo_of_ge (h.trans h2).le]
          push_cast; exact ⟨by linarith, by linarith⟩)
        rcases Nat.lt_or_ge c₂.1 ⌈r⌉₊ with h16 | h16
        · have h17 : (c₂.1 : ℝ) + 1 ≤ ⌈r⌉₊ := by exact_mod_cast h16
          have h18 := root_le_row (D : ℝ) c₂
          rw [h15] at h18
          nlinarith
        · have h17 : c₂.1 = ⌈r⌉₊ := le_antisymm h14.1 h16
          have h18 : (c₂.2 : ℝ) ≤ (((⌈r⌉₊ : ℤ) * D - (m + 1)).toNat : ℕ) := by
            exact_mod_cast h14.2
          rw [root] at h13 h15
          rw [h17] at h15
          push_cast at h13
          linarith
    · rcases le_or_gt s (⌊r * D⌋ + 1) with h8 | h8
      · exact .inl (.inr ⟨h, h8⟩)
      · refine .inr ?_
        obtain ⟨c₁, -, h11⟩ := hc (⌈r⌉₊, ((⌈r⌉₊ : ℤ) * D - (⌊r * D⌋ + 1)).toNat) (by
          rw [root_ceil _ _ h3, Set.uIoo_of_le (h7.trans h8).le]
          push_cast; exact ⟨h7, h8⟩)
        obtain ⟨m, rfl⟩ := int_of_root h11
        refine ⟨m, by exact_mod_cast h8, ?_, rfl⟩
        have h9 := hcap.2
        rw [mul_comm] at h9
        exact_mod_cast h9
  · rintro ((⟨j, hj, rfl⟩ | h) | ⟨m, h8, h9, rfl⟩)
    · exact grid_mem hD' hj.le
    · have h8 := chamber_rat (a := D) (b := 1) hD one_pos (Nat.coprime_one_right D) r
      simp only [Nat.cast_one, div_one] at h8
      refine h8 ?_
      rw [mul_comm (D : ℝ) r]
      exact h
    · have h10 : r * D < m := h7.trans (by exact_mod_cast h8)
      refine (mem_locusInf_iff hD').2 fun c hc => ?_
      rw [Set.uIoo_of_le h10.le] at hc
      have h11 : ⌈r⌉₊ ≤ c.1 := Nat.ceil_le.2 (lt_fst_of_lt_root hD' hc.1).le
      have h12 := root_ceil (D := D) ⌈r⌉₊ m h9
      refine ⟨(⌈r⌉₊, ((⌈r⌉₊ : ℤ) * D - m).toNat), ?_, .inr h12⟩
      exact (le_iff_fst hD' (by rw [h12]; exact hc.2.le)).2 h11

/-- Corollary 10.14, the least cutoff: `N₀(r, d) = (k + 1) min(⌈ν⌉ + 1, D)`. -/
theorem leastCutoff_integral_step (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hν : ∀ m : ℤ, defect r D ≠ m) : IsLeast {N | Stab r D N}
      ((⌈r⌉₊ + 1) * min (⌈defect r D⌉₊ + 1) D) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨h0, h1, h2, h3⟩ := intStep_spec hr hr' hν
  obtain ⟨h4, h5, h6⟩ := ceil_spec hr hr'
  have h3' : (⌊r * D⌋ : ℝ) + 1 ≤ ⌈r⌉₊ * D := by exact_mod_cast h3
  have h7 := Int.lt_floor_add_one (r * D)
  have har : ¬ ∃ m : ℤ, (D : ℝ) * r = m := by
    rintro ⟨m, hm⟩; exact h0 m (by rw [mul_comm]; exact hm)
  -- `⌈ν⌉ = kD - ⌊rD⌋`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = (⌈r⌉₊ : ℤ) * D - ⌊r * D⌋ :=
    ⟨((⌈r⌉₊ : ℤ) * D - ⌊r * D⌋).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hn' : (n : ℝ) = ⌈r⌉₊ * D - ⌊r * D⌋ := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  have hnD : n ≤ D := by
    have : (n : ℤ) ≤ D := by rw [hn]; linarith
    exact_mod_cast this
  have hceil : ⌈defect r D⌉₊ = n := by
    rw [Nat.ceil_eq_iff (by omega), Nat.cast_sub hn1]
    have := rD_eq r (D : ℝ)
    push_cast
    exact ⟨by linarith, by linarith⟩
  have hrat : (∃ q : ℚ, (D : ℝ) = q) ∨ r * D ∈ contentSet (D : ℝ) := .inl ⟨D, by simp⟩
  have heP : ePlus r D = ((⌊r * D⌋ + 1 : ℝ) : EReal) := by
    have h8 := ePlus_rat (a := D) (b := 1) hD one_pos (Nat.coprime_one_right D) har
    simp only [Nat.cast_one, div_one] at h8
    rw [h8, EReal.coe_eq_coe_iff, mul_comm]
    have : ⌈r * D⌉ = ⌊r * D⌋ + 1 := Int.ceil_eq_iff.2 (by push_cast; exact ⟨by linarith, h7.le⟩)
    exact_mod_cast this
  have heM : eMinus r D = ((⌊r * D⌋ : ℝ) : EReal) := by
    have h8 := eMinus_rat (a := D) (b := 1) hD one_pos (Nat.coprime_one_right D) har
    simp only [Nat.cast_one, div_one] at h8
    rw [h8, EReal.coe_eq_coe_iff, mul_comm]
  -- the cell `c₊`
  have hcp : IsLeast (cellsEPlus r D) (⌈r⌉₊, n - 1) := by
    have h8 : root (D : ℝ) (⌈r⌉₊, n - 1) = ⌊r * D⌋ + 1 := by
      rw [root, Nat.cast_sub hn1, hn']; push_cast; ring
    refine ⟨by rw [cellsEPlus, Set.mem_ofPred_eq, heP, h8], fun c hc => ?_⟩
    rw [cellsEPlus, Set.mem_ofPred_eq, heP, EReal.coe_eq_coe_iff] at hc
    refine (le_iff_fst hD' (by rw [h8, hc])).2 ?_
    exact Nat.ceil_le.2 (lt_fst_of_lt_root hD' (by rw [hc]; exact h7)).le
  rcases hnD.lt_or_eq with h8 | h8
  · -- `⌈ν⌉ < D`: `c₋ = (k + 1, ⌈ν⌉ + 1)`
    have hcm : IsLeast (cellsEMinus r D) (⌈r⌉₊, n) := by
      have h9 : root (D : ℝ) (⌈r⌉₊, n) = ⌊r * D⌋ := by rw [root, hn']; ring
      refine ⟨by rw [cellsEMinus, Set.mem_ofPred_eq, heM, h9], fun c hc => ?_⟩
      rw [cellsEMinus, Set.mem_ofPred_eq, heM, EReal.coe_eq_coe_iff] at hc
      refine (le_iff_fst hD' (by rw [h9, hc])).2 ?_
      by_contra! h10
      have h11 : (c.1 : ℝ) + 1 ≤ ⌈r⌉₊ := by exact_mod_cast h10
      have h12 := root_le_row (D : ℝ) c
      have h13 : (n : ℝ) < D := by exact_mod_cast h8
      rw [hc] at h12
      nlinarith
    have h9 := leastCutoff_eq_max hD' hrat hcp hcm
    have h10 : max (area (⌈r⌉₊, n - 1)) (area (⌈r⌉₊, n)) =
        (⌈r⌉₊ + 1) * min (⌈defect r D⌉₊ + 1) D := by
      rw [hceil, min_eq_left (by omega)]
      exact max_eq_right (Nat.mul_le_mul_left _ (by simp only; omega))
    rwa [h10] at h9
  · -- `⌈ν⌉ = D`: `c₋ = (k, 1)`
    have hcm : IsLeast (cellsEMinus r D) (⌊r⌋₊, 0) := by
      have h9 : root (D : ℝ) (⌊r⌋₊, 0) = ⌊r * D⌋ := by
        have h10 : (⌊r * D⌋ : ℝ) = ⌈r⌉₊ * D - D := by rw [← h8, h8] at hn'; linarith
        rw [root_col, h10, h4]; push_cast; ring
      refine ⟨by rw [cellsEMinus, Set.mem_ofPred_eq, heM, h9], fun c hc => ?_⟩
      rw [cellsEMinus, Set.mem_ofPred_eq, heM, EReal.coe_eq_coe_iff] at hc
      refine col_le_iff.2 ?_
      have h12 := root_le_row (D : ℝ) c
      rw [hc, ← h9, root_col] at h12
      exact_mod_cast le_of_mul_le_mul_right h12 hD'
    have h9 := leastCutoff_eq_max hD' hrat hcp hcm
    have h10 : max (area (⌈r⌉₊, n - 1)) (area (⌊r⌋₊, 0)) =
        (⌈r⌉₊ + 1) * min (⌈defect r D⌉₊ + 1) D := by
      rw [hceil, min_eq_right (by omega)]
      change max ((⌈r⌉₊ + 1) * (n - 1 + 1)) ((⌊r⌋₊ + 1) * (0 + 1)) = _
      rw [Nat.sub_add_cancel hn1, h8, zero_add, mul_one]
      refine max_eq_left ?_
      have : (⌈r⌉₊ + 1) * 1 ≤ (⌈r⌉₊ + 1) * D := Nat.mul_le_mul_left _ hD
      omega
    rwa [h10] at h9

end GindikinRank
