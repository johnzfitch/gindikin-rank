/-
"The Barnes--Gindikin Symbol at Fractional Rank", Theorem 10.12 (ii) and the second part of
Theorem 10.8: a rational step `D = a/b` in lowest terms and a nonintegral rank `r > 0`. The
interval `[e₋, e₊]` lies in `[0, kD]`, `k = ⌈r⌉`, the cutoff `a(k + b)` is stabilizing, and
`W_∞(r, d)` consists of this interval and finitely many points, with endpoints in `b⁻¹ℤ`.
-/
import GindikinRank.Stabilize
import GindikinRank.Ladder

namespace GindikinRank

open Finset

variable {r D s : ℝ} {N a b : ℕ} {c c' c₀ c₁ : ℕ × ℕ}

/-- For `r > 0` the cell `(1, 1)` belongs to `B`. -/
lemma zero_mem_cellsB (hD : 0 < D) (hr : 0 < r) : (0, 0) ∈ cellsB r D := by
  have h0 : 0 < r * D := by positivity
  refine ⟨by rwa [root_zero], fun c₀ h => ?_⟩
  have h1 := (h0.trans_le h.ge).trans_le (root_le_row D c₀)
  have h2 : (0 : ℝ) < c₀.1 := pos_of_mul_pos_left h1 hD.le
  exact_mod_cast h2

/-- For nonintegral `r > 0` the cell `(k + 1, 1)`, `k = ⌈r⌉`, belongs to `A`. -/
lemma ceil_mem_cellsA (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    (⌈r⌉₊, 0) ∈ cellsA r D := by
  have h3 : r < ⌈r⌉₊ := by
    obtain ⟨h1, -, h2⟩ := ceil_spec hr hr'
    rw [h1]; push_cast; exact h2
  refine ⟨by rw [root_col]; gcongr, fun c₀ h => Nat.pos_of_ne_zero fun h1 => ?_⟩
  rw [root, h1, Nat.cast_zero, sub_zero] at h
  exact hr' c₀.1 (by exact_mod_cast (mul_right_cancel₀ hD.ne' h).symm)

/-- Theorem 10.12 (ii): `0 ≤ e₋`. -/
theorem zero_le_eMinus (hD : 0 < D) (hr : 0 < r) : 0 ≤ eMinus r D := by
  have := le_iSup₂ (f := fun c (_ : c ∈ cellsB r D) => (root D c : EReal)) _
    (zero_mem_cellsB hD hr)
  rw [root_zero] at this
  exact this

/-- Theorem 10.12 (ii): `e₊ ≤ kD`. -/
theorem ePlus_le_cap (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    ePlus r D ≤ ((⌈r⌉₊ * D : ℝ) : EReal) := by
  have := iInf₂_le (f := fun c (_ : c ∈ cellsA r D) => (root D c : EReal)) _
    (ceil_mem_cellsA hD hr hr')
  rwa [root_col] at this

/-- The least cell with a given root in `[0, kD]` has `ij ≤ a(k + b)`. -/
lemma area_le_of_isLeast (ha : 0 < a) (hb : 0 < b) {k : ℕ}
    (hc : ∀ c', root ((a : ℝ) / b) c' = root ((a : ℝ) / b) c → c ≤ c')
    (h0 : 0 ≤ root ((a : ℝ) / b) c) (h1 : root ((a : ℝ) / b) c ≤ k * ((a : ℝ) / b)) :
    area c ≤ a * (k + b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  -- the root condition in integers
  have h2 : c.2 * b ≤ c.1 * a := by
    have h0 := mul_nonneg h0 hb'.le
    rw [root_rat hb, div_mul_cancel₀ _ hb'.ne'] at h0
    have : (0 : ℤ) ≤ c.1 * a - c.2 * b := by exact_mod_cast h0
    zify; linarith
  have h3 : c.1 * a ≤ k * a + c.2 * b := by
    rw [root_rat hb, ← mul_div_assoc, div_le_div_iff_of_pos_right hb'] at h1
    have : (c.1 * a - c.2 * b : ℤ) ≤ k * a := by exact_mod_cast h1
    zify; linarith
  have h4 : c.2 < a := by
    by_contra! h4
    have h5 : b ≤ c.1 := by
      by_contra! h5
      have h6 := Nat.mul_lt_mul_of_pos_right h5 ha
      have h7 := Nat.mul_le_mul_right b h4
      rw [mul_comm a b] at h7
      omega
    have h6 := hc (c.1 - b, c.2 - a) (by
      rw [← root_add_mul hb (c.1 - b, c.2 - a) 1]
      simp only [one_mul, Nat.sub_add_cancel h5, Nat.sub_add_cancel h4])
    have := h6.1
    simp only at this
    omega
  have h5 : c.1 < k + b := by
    have h6 := Nat.mul_lt_mul_of_pos_right h4 hb
    refine lt_of_mul_lt_mul_right (a := a) ?_ (Nat.zero_le a)
    rw [add_mul, mul_comm b a]
    omega
  rw [area, mul_comm]
  exact Nat.mul_le_mul h4 h5

/-- Theorem 10.12 (ii): for `D = a/b` and nonintegral `r > 0` the cutoff `a(k + b)`, `k = ⌈r⌉`, is
stabilizing, so `N₀(r, d) ≤ a(k + b)`. The fraction need not be in lowest terms. -/
theorem stab_rat (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    Stab r ((a : ℝ) / b) (a * (⌈r⌉₊ + b)) := by
  have hD : (0 : ℝ) < (a : ℝ) / b := by positivity
  have h1 := ePlus_le_cap hD hr hr'
  have h2 := zero_le_eMinus hD hr
  have h3 := le_ePlus r ((a : ℝ) / b)
  have h4 := eMinus_le r ((a : ℝ) / b)
  refine (stab_iff hD (.inl ⟨a / b, by push_cast; rfl⟩)).2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · refine area_le_of_isLeast ha hb (fun c' h => hc.2 ((congrArg _ h).trans hc.1)) ?_ ?_
    · have := h2.trans (h4.trans h3)
      rw [← hc.1] at this
      exact_mod_cast this
    · rw [← hc.1] at h1; exact_mod_cast h1
  · refine area_le_of_isLeast ha hb (fun c' h => hc.2 ((congrArg _ h).trans hc.1)) ?_ ?_
    · rw [← hc.1] at h2; exact_mod_cast h2
    · have := h4.trans (h3.trans h1)
      rw [← hc.1] at this
      exact_mod_cast this

/-- Theorem 10.12 (ii): if `ar ∉ ℤ`, then `e₊ = ⌈ar⌉/b`. -/
theorem ePlus_rat (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (har : ¬ ∃ m : ℤ, a * r = m) :
    ePlus r ((a : ℝ) / b) = (((⌈a * r⌉ : ℝ) / b : ℝ) : EReal) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hx : r * ((a : ℝ) / b) = a * r / b := by ring
  have hA : ∀ c, c ∈ cellsA r ((a : ℝ) / b) ↔ r * ((a : ℝ) / b) < root ((a : ℝ) / b) c :=
    fun c => mem_cellsA_iff_of_notMem (by rwa [mem_contentSet_rat ha hb hab])
  rw [eq_comm, coe_eq_ePlus_iff]
  constructor
  · intro c hc
    rw [hA, hx, root_rat hb, div_lt_div_iff_of_pos_right hb'] at hc
    rw [root_rat hb]
    gcongr
    exact_mod_cast Int.ceil_le.2 hc.le
  · intro z hz
    obtain ⟨c, hc⟩ : ((⌈a * r⌉ : ℝ) / b) ∈ contentSet ((a : ℝ) / b) := by
      rw [contentSet_rat ha hb hab]; exact ⟨_, rfl⟩
    rw [← hc]
    refine hz c ((hA c).2 ?_)
    rw [hc, hx]
    gcongr
    exact lt_of_le_of_ne (Int.le_ceil _) fun h => har ⟨_, h⟩

/-- Theorem 10.12 (ii): if `ar ∉ ℤ`, then `e₋ = ⌊ar⌋/b`. -/
theorem eMinus_rat (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (har : ¬ ∃ m : ℤ, a * r = m) :
    eMinus r ((a : ℝ) / b) = (((⌊a * r⌋ : ℝ) / b : ℝ) : EReal) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hx : r * ((a : ℝ) / b) = a * r / b := by ring
  have hB : ∀ c, c ∈ cellsB r ((a : ℝ) / b) ↔ root ((a : ℝ) / b) c < r * ((a : ℝ) / b) :=
    fun c => mem_cellsB_iff_of_notMem (by rwa [mem_contentSet_rat ha hb hab])
  rw [eq_comm, coe_eq_eMinus_iff]
  constructor
  · intro c hc
    rw [hB, hx, root_rat hb, div_lt_div_iff_of_pos_right hb'] at hc
    rw [root_rat hb]
    gcongr
    exact_mod_cast Int.le_floor.2 hc.le
  · intro z hz
    obtain ⟨c, hc⟩ : ((⌊a * r⌋ : ℝ) / b) ∈ contentSet ((a : ℝ) / b) := by
      rw [contentSet_rat ha hb hab]; exact ⟨_, rfl⟩
    rw [← hc]
    refine hz c ((hB c).2 ?_)
    rw [hc, hx]
    gcongr
    exact lt_of_le_of_ne (Int.floor_le _) fun h => har ⟨_, h.symm⟩

/-- Theorem 10.8, second part: for `D = a/b` and nonintegral `r > 0`, the locus `W_∞(r, d)` is a
closed interval together with finitely many points, all endpoints and points in `b⁻¹ℤ`, and it
lies in `[0, D⌈r⌉]`. The paper takes `a/b` in lowest terms, which gives the strongest form. -/
theorem locusInf_rat_structure (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    ∃ (m n : ℤ) (F : Finset ℝ), m ≤ n ∧ (∀ y ∈ F, ∃ l : ℤ, y = l / b) ∧
      locusInf r ((a : ℝ) / b) = Set.Icc ((m : ℝ) / b) ((n : ℝ) / b) ∪ F ∧
      locusInf r ((a : ℝ) / b) ⊆ Set.Icc 0 ((a : ℝ) / b * ⌈r⌉₊) := by
  have hD : (0 : ℝ) < (a : ℝ) / b := by positivity
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hq : ∃ q : ℚ, (a : ℝ) / b = q := ⟨a / b, by push_cast; rfl⟩
  have hcap := locusInf_subset_cap hD hr hr'
  have h1 := ePlus_le_cap hD hr hr'
  have h2 := zero_le_eMinus hD hr
  obtain ⟨c, -, hc⟩ := ePlus_attained hD (.inl hq) (h1.trans_lt (EReal.coe_lt_top _)).ne
  obtain ⟨c', -, hc'⟩ := eMinus_attained hD (.inl hq)
    ((EReal.bot_lt_coe 0).trans_le (by exact_mod_cast h2)).ne'
  have h3 : root ((a : ℝ) / b) c' ≤ root ((a : ℝ) / b) c := by
    have := (eMinus_le r ((a : ℝ) / b)).trans (le_ePlus r ((a : ℝ) / b))
    rw [← hc, ← hc'] at this; exact_mod_cast this
  have hset : {s : ℝ | eMinus r ((a : ℝ) / b) ≤ s ∧ (s : EReal) ≤ ePlus r ((a : ℝ) / b)} =
      Set.Icc (root ((a : ℝ) / b) c') (root ((a : ℝ) / b) c) := by
    ext s
    rw [Set.mem_ofPred_eq, ← hc, ← hc', EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, Set.mem_Icc]
  have heq := locusInf_eq hD r
  rw [hset, Set.union_right_comm, Set.union_comm] at heq
  have hgrid : ∀ y ∈ recMinus r ((a : ℝ) / b) ∪ recPlus r ((a : ℝ) / b), ∃ l : ℤ, y = l / b := by
    rintro y (⟨c, -, rfl, -⟩ | ⟨c, -, rfl, -⟩) <;> exact ⟨_, root_rat hb c⟩
  have hfin : (recMinus r ((a : ℝ) / b) ∪ recPlus r ((a : ℝ) / b)).Finite := by
    refine ((Set.finite_Icc (0 : ℤ) ⌈(a : ℝ) / b * ⌈r⌉₊ * b⌉).image
      fun l : ℤ => (l : ℝ) / b).subset fun y hy => ?_
    obtain ⟨l, rfl⟩ := hgrid y hy
    have h4 := hcap (heq ▸ Or.inr hy : (l : ℝ) / b ∈ _)
    refine ⟨l, ⟨?_, ?_⟩, rfl⟩
    · have := mul_nonneg h4.1 hb'.le
      rw [div_mul_cancel₀ _ hb'.ne'] at this
      exact_mod_cast this
    · exact Int.le_ceil_iff.2 ((sub_one_lt _).trans_le ((div_le_iff₀ hb').1 h4.2))
  rw [root_rat hb, root_rat hb] at heq h3
  refine ⟨c'.1 * a - c'.2 * b, c.1 * a - c.2 * b, hfin.toFinset, ?_,
    fun y hy => hgrid y (hfin.mem_toFinset.1 hy), ?_, hcap⟩
  · rw [div_le_div_iff_of_pos_right hb'] at h3
    exact_mod_cast h3
  · rw [hfin.coe_toFinset]; exact heq

end GindikinRank
