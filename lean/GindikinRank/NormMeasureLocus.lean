/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.4, the first question, continued: is
the norm of Theorem 12.2 the `L²` norm of a positive measure on `ℂⁿ`, or on a space mapped to `ℂⁿ`?

What this file proves.
* `n = 1`, every real `r` and every `s` in the all-degree locus: such a measure exists if and only
  if `rs = 0`, or `r > 0` and (`r ≤ 1` or `s ≤ D`), or `r < 0` and (`rD = -1` or `s = -1`)
  (`exists_normMeasure_one_iff_locus`). For nonintegral `r > 0` the condition is `s ≤ D`
  (`exists_normMeasure_one_iff_nonintegral`).
* Every `n ≥ 1`: there is no such measure if `rD` and `s` are both at least `(3n - 1)D + 1`
  (`no_normMeasure`), in particular at `s = rD` for `r ≥ 3n - 1 + 1/D` (`no_normMeasure_balanced`).
For `n ≥ 2` and the other values of `r` and `s` the question stays open.

The idea for all `n`: the polynomial of `(m^n)` is `(x₁ ⋯ x_n)^m`, and the Cauchy--Schwarz
inequality for `|x₁ ⋯ x_n|²` gives `π_{(1^n)}(s)² ≤ π_{(2^n)}(s)`, which fails for large `rD`, `s`.
-/
import GindikinRank.Ladder
import GindikinRank.NormMeasure

namespace GindikinRank

open Finset MeasureTheory

universe u

variable {r D s : ℝ} {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]

/-- The Cauchy--Schwarz inequality for the first moments of a nonnegative function on a space of
total mass `1`. -/
lemma sq_integral_le {ν : Measure Ω} {T : Ω → ℝ} (h0 : ∫ _ω, (1 : ℝ) ∂ν = 1)
    (h1 : Integrable T ν) (h2 : Integrable (fun ω => T ω ^ 2) ν) :
    (∫ ω, T ω ∂ν) ^ 2 ≤ ∫ ω, T ω ^ 2 ∂ν := by
  set a := ∫ ω, T ω ∂ν with ha
  have h3 : Integrable (fun _ : Ω => (1 : ℝ)) ν := by
    by_contra h
    rw [integral_undef h] at h0
    exact zero_ne_one h0
  have h4 : 0 ≤ ∫ ω, (T ω - a) ^ 2 ∂ν := integral_nonneg fun ω => sq_nonneg _
  have h5 : ∀ ω, (T ω - a) ^ 2 = T ω ^ 2 - 2 * a * T ω + a ^ 2 * 1 := fun ω => by ring
  simp only [h5] at h4
  have h6 : ∫ ω, (T ω ^ 2 - 2 * a * T ω + a ^ 2 * 1) ∂ν =
      ∫ ω, T ω ^ 2 ∂ν - 2 * a * a + a ^ 2 * 1 := by
    have e1 : ∫ ω, (T ω ^ 2 - 2 * a * T ω + a ^ 2 * 1) ∂ν =
        ∫ ω, (T ω ^ 2 - 2 * a * T ω) ∂ν + ∫ _ω, a ^ 2 * 1 ∂ν :=
      integral_add (h2.sub (h1.const_mul (2 * a))) (h3.const_mul (a ^ 2))
    have e2 : ∫ ω, (T ω ^ 2 - 2 * a * T ω) ∂ν = ∫ ω, T ω ^ 2 ∂ν - ∫ ω, 2 * a * T ω ∂ν :=
      integral_sub h2 (h1.const_mul (2 * a))
    rw [e1, e2, integral_const_mul, integral_const_mul, h0]
  rw [h6] at h4
  linarith

/-! ### All `n`, for large `rD` and `s` -/

/-- The inequality `π_{(2^n)}(s) < π_{(1^n)}(s)²` for `rD, s ≥ (3n - 1)D + 1`. -/
theorem pivot_block_two_lt (hD : 0 < D) (hn : 1 ≤ n) (hr : (3 * n - 1) * D + 1 ≤ r * D)
    (hs : (3 * n - 1) * D + 1 ≤ s) :
    pivot r D (block n 2) s < pivot r D (block n 1) s ^ 2 := by
  rw [pivot_block hD, pivot_block hD, ← prod_pow]
  have h1 : ∀ i ∈ range n, ∀ x : ℝ, (3 * n - 1) * D + 1 ≤ x → 2 * (n * D) + 1 ≤ x - i * D :=
    fun i hi x hx => by
      have h2 : (i : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hi
      have h3 : (i : ℝ) * D ≤ (n - 1) * D := by gcongr; linarith
      nlinarith
  have hnD : 0 < (n : ℝ) * D := mul_pos (by exact_mod_cast hn) hD
  have hr1 : ∀ x : ℝ, rising x 1 = x := fun x => by simp [rising_eq_prod]
  have hr2 : ∀ x : ℝ, rising x 2 = x * (x + 1) := fun x => by
    simp [rising_eq_prod, prod_range_succ]
  refine prod_lt_prod_of_nonempty₀ (fun i hi => ?_) (fun i hi => ?_)
    ⟨0, mem_range.2 hn⟩
  · have hx := h1 i hi _ hr
    have hy := h1 i hi _ hs
    exact div_pos (mul_pos (rising_pos (by linarith) _) (rising_pos (by linarith) _))
      (rising_pos (by positivity) _)
  · have hx := h1 i hi _ hr
    have hy := h1 i hi _ hs
    have hc : ((i : ℝ) + 1) * D ≤ n * D := by
      have h2 : (i : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hi
      gcongr
    have hc0 : 0 < ((i : ℝ) + 1) * D := by positivity
    simp only [hr1, hr2]
    set x := r * D - i * D
    set y := s - i * D
    set c := ((i : ℝ) + 1) * D
    set C := (n : ℝ) * D
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    have h3 : c * (x + y + 1) < x * y := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (by linarith)) ?_
      nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy)]
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h4 : (x * y) ^ 2 * (c * (c + 1)) - x * (x + 1) * (y * (y + 1)) * c ^ 2 =
        x * y * c * (x * y - c * (x + y + 1)) := by ring
    have h5 : 0 < x * y * c * (x * y - c * (x + y + 1)) :=
      mul_pos (by positivity) (sub_pos.2 h3)
    linarith

/-- For `rD, s ≥ (3n - 1)D + 1` no positive measure on any space `Ω` with a map `p : Ω → ℂⁿ` gives
`|P_λ(p)|²` the integral `π_λ(s)` for the three diagrams `λ = ∅, (1^n), (2^n)`. -/
theorem no_block_moments (hD : 0 < D) (hn : 1 ≤ n) (hr : (3 * n - 1) * D + 1 ≤ r * D)
    (hs : (3 * n - 1) * D + 1 ≤ s) (ν : Measure Ω) (p : Ω → Fin n → ℂ) :
    ¬ ∀ m ≤ 2, Integrable (fun ω => ‖jack D n (block n m) (p ω)‖ ^ 2) ν ∧
      ∫ ω, ‖jack D n (block n m) (p ω)‖ ^ 2 ∂ν = pivot r D (block n m) s := fun h => by
  have h1 : ∀ (m : ℕ) ω, ‖jack D n (block n m) (p ω)‖ ^ 2 = (‖∏ i, p ω i‖ ^ 2) ^ m := fun m ω => by
    rw [jack_block hD, norm_pow, ← pow_mul, ← pow_mul, mul_comm]
  simp only [h1] at h
  have h2 := h 0 (by norm_num)
  have h3 := h 1 (by norm_num)
  have h4 := h 2 le_rfl
  simp only [pow_one] at h3
  have h5 : pivot r D (block n 0) s = 1 := by simp [pivot_block hD, rising_eq_prod]
  simp only [pow_zero] at h2
  have h6 := sq_integral_le (h2.2.trans h5) h3.1 h4.1
  rw [h3.2, h4.2] at h6
  exact absurd (pivot_block_two_lt hD hn hr hs) (not_lt.2 h6)

/-- The first question of Section 12.4 for every `n ≥ 1`, in the region where `rD` and `s` are both
at least `(3n - 1)D + 1`: there is no positive measure, on `ℂⁿ` or on any space mapped to `ℂⁿ`, for
which the norm of Theorem 12.2 is an `L²` norm. This holds for integral and nonintegral `r`. For
`n = 1` the exact region is known (`exists_normMeasure_one_iff_locus`). For `n ≥ 2` and other values
of `r` and `s` the question is not answered here. -/
theorem no_normMeasure [hD : Fact (0 < D)] (hn : 1 ≤ n) (hr : (3 * n - 1) * D + 1 ≤ r * D)
    (hs : (3 * n - 1) * D + 1 ≤ s) (ν : Measure Ω) (p : Ω → Fin n → ℂ) :
    ¬ IsNormMeasure r D s n ν p := fun h => by
  have hD' := hD.out
  refine no_block_moments hD' hn hr hs ν p fun m _ =>
    h.integral_jack ⟨block n m, colLen_block_le n m, ?_⟩
  rw [pivot_block hD']
  refine prod_pos fun i hi => ?_
  have h1 : ∀ x : ℝ, (3 * n - 1) * D + 1 ≤ x → 0 < x - i * D := fun x hx => by
    have h2 : (i : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hi
    have h3 : (i : ℝ) * D ≤ (n - 1) * D := by gcongr; linarith
    have h4 : 0 ≤ (n : ℝ) * D := by positivity
    linarith
  exact div_pos (mul_pos (rising_pos (h1 _ hr) _) (rising_pos (h1 _ hs) _))
    (rising_pos (by positivity) _)

/-- The balanced point `s = rD` belongs to the all-degree locus for every `r`, eq. (72). For
`r ≥ 3n - 1 + 1/D` there is no positive measure at this point for which the norm of Theorem 12.2 is
an `L²` norm. -/
theorem no_normMeasure_balanced [hD : Fact (0 < D)] (hn : 1 ≤ n) (hr : 3 * n - 1 + 1 / D ≤ r) :
    r * D ∈ locusInf r D ∧ ∀ (ν : Measure Ω) (p : Ω → Fin n → ℂ),
      ¬ IsNormMeasure r D (r * D) n ν p := by
  have hD' := hD.out
  have h1 : (3 * n - 1) * D + 1 ≤ r * D := by
    have h2 := mul_le_mul_of_nonneg_right hr hD'.le
    have h3 : (3 * (n : ℝ) - 1 + 1 / D) * D = (3 * n - 1) * D + 1 := by field_simp
    linarith
  exact ⟨balanced_mem hD' r, fun ν p => no_normMeasure hn h1 h1 ν p⟩

/-! ### `n = 1`, all `r` -/

/-- For `rs = 0` the space of Theorem 12.2 consists of the constants, and the point mass at `0`
gives the norm. -/
lemma exists_normMeasure_zero [hD : Fact (0 < D)] (h : r * s = 0) :
    IsNormMeasure r D s 1 (circleMeasure (Measure.dirac 0)) id := by
  have hD' := hD.out
  refine isNormMeasure_circleMeasure (by simp) fun m hm => ?_
  rw [pivot_row hD'] at hm ⊢
  rcases m with _ | m
  · simp [rising_eq_prod, integrable_dirac]
  · refine absurd hm (not_lt.2 (le_of_eq ?_))
    rcases mul_eq_zero.1 h with h | h <;> simp [rising_eq_prod, prod_range_succ', h]

/-- For `rD = -1` or `s = -1` with `rs > 0` the space of Theorem 12.2 for `n = 1` has dimension `2`,
and a circle gives the norm. -/
lemma exists_normMeasure_two [hD : Fact (0 < D)] (h0 : 0 < r * s) (h : r * D = -1 ∨ s = -1) :
    IsNormMeasure r D s 1 (circleMeasure (Measure.dirac (r * s))) id := by
  have hD' := hD.out
  refine isNormMeasure_circleMeasure (by simp [ae_dirac_eq, h0.le]) fun m hm => ?_
  rw [pivot_row hD'] at hm ⊢
  rcases m with _ | _ | m
  · simp [rising_eq_prod, integrable_dirac]
  · refine ⟨integrable_dirac enorm_lt_top, ?_⟩
    simp [rising_eq_prod]
    field_simp
  · refine absurd hm (not_lt.2 (le_of_eq ?_))
    rcases h with h | h <;> simp [rising_eq_prod, prod_range_succ', h]

/-- For `r < 0`, `s < 0` in the all-degree locus and `rD ≠ -1`, `s ≠ -1` there is no measure. -/
theorem no_normMeasure_one_neg [hD : Fact (0 < D)] (hr : r < 0) (hs : s < 0)
    (h : 0 < (r * D + 1) * (s + 1)) (ν : Measure Ω) (p : Ω → Fin 1 → ℂ) :
    ¬ IsNormMeasure r D s 1 ν p := fun h1 => by
  have hD' := hD.out
  have hA : r * D < 0 := mul_neg_of_neg_of_pos hr hD'
  have hAs : 0 < r * D * s := mul_pos_of_neg_of_neg hA hs
  have h2 : ∀ (m : ℕ) ω, ‖jack D 1 (block 1 m) (p ω)‖ ^ 2 = (‖p ω 0‖ ^ 2) ^ m := fun m ω => by
    rw [jack_block hD', norm_pow, ← pow_mul, ← pow_mul, mul_comm]; simp
  have h3 : ∀ m : ℕ, 0 < pivot r D (block 1 m) s → Integrable (fun ω => (‖p ω 0‖ ^ 2) ^ m) ν ∧
      ∫ ω, (‖p ω 0‖ ^ 2) ^ m ∂ν = pivot r D (block 1 m) s := fun m hm => by
    have := h1.integral_jack ⟨block 1 m, colLen_block_le 1 m, hm⟩
    simpa only [h2] using this
  simp only [pivot_row hD'] at h3
  rcases lt_or_ge (r * D) (-1) with h4 | h4
  · -- both numbers are below `-1`: the Cauchy--Schwarz inequality fails
    have h5 : s + 1 < 0 := by
      by_contra! h6
      nlinarith [mul_nonneg h6 (by linarith : 0 ≤ -(r * D + 1))]
    have e0 : rising (r * D) 0 * rising s 0 / rising D 0 = 1 := by simp [rising_eq_prod]
    have e1 : rising (r * D) 1 * rising s 1 / rising D 1 = r * D * s / D := by
      simp [rising_eq_prod]
    have e2 : rising (r * D) 2 * rising s 2 / rising D 2 =
        r * D * s * ((r * D + 1) * (s + 1)) / (D * (D + 1)) := by
      simp [rising_eq_prod, prod_range_succ]; ring
    have h6 := h3 0 (by rw [e0]; exact one_pos)
    have h7 := h3 1 (by rw [e1]; positivity)
    have h8 := h3 2 (by rw [e2]; positivity)
    rw [e0] at h6
    rw [e1] at h7
    rw [e2] at h8
    simp only [pow_zero] at h6
    simp only [pow_one] at h7
    have h9 := sq_integral_le h6.2 h7.1 h8.1
    rw [h7.2, h8.2, div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at h9
    have h10 : r * D * s * ((r * D + 1) * (s + 1)) * D ^ 2 - (r * D * s) ^ 2 * (D * (D + 1)) =
        r * D * s * D * (D * (r * D + s + 1) - r * D * s) := by ring
    have h11 : 0 < r * D * s * D * (r * D * s - D * (r * D + s + 1)) := by
      refine mul_pos (by positivity) (sub_pos.2 (lt_trans ?_ hAs))
      exact mul_neg_of_pos_of_neg hD' (by linarith)
    linarith
  · -- both numbers are between `-1` and `0`
    have h5 : 0 < r * D + 1 := by
      rcases h4.lt_or_eq with h6 | h6
      · linarith
      · rw [← h6] at h; simp at h
    have h6 : 0 < s + 1 := (mul_pos_iff_of_pos_left h5).1 h
    have h7 : ∀ m : ℕ, 0 < rising (r * D) m * rising s m := fun m => by
      rcases m with _ | m
      · simp [rising_eq_prod]
      · rw [rising_eq_prod, rising_eq_prod, prod_range_succ', prod_range_succ',
          mul_mul_mul_comm]
        refine mul_pos (mul_pos (prod_pos fun a _ => ?_) (prod_pos fun a _ => ?_)) (by simpa)
        · push_cast; have : (0 : ℝ) ≤ a := a.cast_nonneg
          linarith
        · push_cast; have : (0 : ℝ) ≤ a := a.cast_nonneg
          linarith
    have h8 : ∀ m : ℕ, 0 < rising (r * D) m * rising s m / rising D m := fun m =>
      div_pos (h7 m) (rising_pos hD' m)
    refine HasHyperMoments.false_of_neg (ν := ν) (T := fun ω => ‖p ω 0‖ ^ 2) (a := r * D) (b := s)
      (c := D) ⟨fun ω => sq_nonneg _, fun k => (h3 k (h8 k)).1, fun k => ?_, fun k => ?_⟩ hD' hAs
      (by linarith)
    · rw [(h3 k (h8 k)).2]; exact h8 k
    · rw [(h3 k (h8 k)).2, (h3 (k + 1) (h8 (k + 1))).2]
      have h9 := rising_pos hD' k
      have h10 : D + k ≠ 0 := by positivity
      simp only [rising_eq_prod, prod_range_succ] at h9 ⊢
      field_simp

/-- The first question of Section 12.4 for `n = 1`, every real `r` and every `s` in the all-degree
locus. The following are equivalent: there is a positive measure on `ℂ` for which the norm of
Theorem 12.2 is an `L²` norm; there is one on some space mapped to `ℂ`; `rs = 0`, or `r > 0` and
(`r ≤ 1` or `s ≤ D`), or `r < 0` and (`rD = -1` or `s = -1`). In the first case the space consists
of the constants, in the third it has dimension `2` if `s ≠ 0`. In particular there is no such
measure at `s = rD` for `r > 1`, integral or not. For `n ≥ 2` see `no_normMeasure`; there the
question stays open for the other values of `r` and `s`. -/
theorem exists_normMeasure_one_iff_locus [hD : Fact (0 < D)] (hs : s ∈ locusInf r D) :
    List.TFAE [∃ ν : Measure (Fin 1 → ℂ), IsNormMeasure r D s 1 ν id,
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (ν : Measure Ω) (p : Ω → Fin 1 → ℂ),
        IsNormMeasure r D s 1 ν p,
      r * s = 0 ∨ (0 < r ∧ (r ≤ 1 ∨ s ≤ D)) ∨ (r < 0 ∧ (r * D = -1 ∨ s = -1))] := by
  have hD' := hD.out
  have h0 : r * s ≠ 0 → 0 < r * s := fun h =>
    mul_pos_of_mem_locusInf hD' (left_ne_zero_of_mul h) hs (right_ne_zero_of_mul h)
  have h1 : 0 < r → r * s ≠ 0 → ((r ≤ 1 ∨ s ≤ D) ↔ min (r * D) s ≤ D) := fun hr h => by
    rw [min_le_iff]
    exact or_congr_left ⟨fun h2 => by nlinarith, fun h2 => by by_contra! h3; nlinarith⟩
  tfae_have 3 → 1 := by
    rintro h
    by_cases h2 : r * s = 0
    · exact ⟨_, exists_normMeasure_zero h2⟩
    rcases h with h | ⟨hr, h⟩ | ⟨hr, h⟩
    · exact absurd h h2
    · obtain ⟨ν, -, h3⟩ := exists_normMeasure_one hr ((mul_pos_iff_of_pos_left hr).1 (h0 h2))
        ((h1 hr h2).1 h)
      exact ⟨_, h3⟩
    · exact ⟨_, exists_normMeasure_two (h0 h2) h⟩
  tfae_have 1 → 2 := fun ⟨ν, h⟩ => exists_lift h
  tfae_have 2 → 3 := fun h => by
    by_cases h2 : r * s = 0
    · exact .inl h2
    rcases lt_trichotomy r 0 with hr | hr | hr
    · refine .inr (.inr ⟨hr, ?_⟩)
      by_contra! h3
      have hs0 : s < 0 := by
        by_contra! h4
        linarith [h0 h2, mul_nonneg (neg_nonneg.2 hr.le) h4]
      obtain ⟨Ω, _, ν, p, h⟩ := h
      refine no_normMeasure_one_neg hr hs0 (lt_of_le_of_ne ?_ ?_) ν p h
      · have h4 := hs (block 1 2)
        rw [pivot_row hD'] at h4
        have h5 := rising_pos hD' 2
        have h6 : rising (r * D) 2 * rising s 2 = r * s * D * ((r * D + 1) * (s + 1)) := by
          simp [rising_eq_prod, prod_range_succ]; ring
        have h7 : 0 ≤ r * s * D * ((r * D + 1) * (s + 1)) := by
          rw [← h6]
          by_contra! h8
          exact absurd h4 (not_le.2 (div_neg_of_neg_of_pos h8 h5))
        exact nonneg_of_mul_nonneg_right h7 (mul_pos (h0 h2) hD')
      · refine (mul_ne_zero (fun h4 => h3.1 (by linarith)) fun h4 => h3.2 (by linarith)).symm
    · exact absurd (by rw [hr, zero_mul]) h2
    · refine .inr (.inl ⟨hr, (h1 hr h2).2 ?_⟩)
      have hs0 : 0 < s := (mul_pos_iff_of_pos_left hr).1 (h0 h2)
      exact ((exists_normMeasure_one_iff (D := D) hr hs0).out 2 3).1 h
  tfae_finish

/-- The first question of Section 12.4 for `n = 1` at nonintegral `r > 0`: for `s` in the all-degree
locus, which lies in `[0, D⌈r⌉]` by Proposition 9.2, there is a positive measure on `ℂ` for which
the norm of Theorem 12.2 is an `L²` norm if and only if `s ≤ D`. For `r < 1` this is the whole
locus. For `r > 1` the retained points `jD` with `2 ≤ j ≤ ⌈r⌉` and the balanced point `rD` have no
such measure. -/
theorem exists_normMeasure_one_iff_nonintegral [hD : Fact (0 < D)] (hr : 0 < r)
    (hr' : ∀ m : ℤ, r ≠ m) (hs : s ∈ locusInf r D) :
    (∃ ν : Measure (Fin 1 → ℂ), IsNormMeasure r D s 1 ν id) ↔ s ≤ D := by
  have hD' := hD.out
  have h1 := locusInf_subset_cap hD' hr hr' hs
  have h0 : (∃ ν : Measure (Fin 1 → ℂ), IsNormMeasure r D s 1 ν id) ↔
      r * s = 0 ∨ (0 < r ∧ (r ≤ 1 ∨ s ≤ D)) ∨ (r < 0 ∧ (r * D = -1 ∨ s = -1)) :=
    (exists_normMeasure_one_iff_locus.{0} hs).out 1 3
  rw [h0]
  constructor
  · rintro (h | ⟨-, h | h⟩ | ⟨h, -⟩)
    · rw [(mul_eq_zero.1 h).resolve_left hr.ne']; exact hD'.le
    · have h2 : ⌈r⌉₊ ≤ 1 := Nat.ceil_le.2 (by simpa using h)
      have h3 : (⌈r⌉₊ : ℝ) ≤ 1 := by exact_mod_cast h2
      exact h1.2.trans (by nlinarith)
    · exact h
    · exact absurd h hr.not_gt
  · exact fun h => .inr (.inl ⟨hr, .inr h⟩)

end GindikinRank
