/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 8.2: the parameters `z`, `z'` for which
all weights `M^{(n)}_{z,z',θ}(λ)` of the Jack `z`-measures, eq. (64), are strictly positive. The
paper cites this classification from Borodin and Olshanski (Proposition 1.2 of their paper): it
consists of the principal series, where `z' = z̄` and `z` is not in the content set
`ℤ_{≤0} + ℤ_{≥0}θ`, and, for rational `θ`, of the complementary series, where `z` and `z'` are real
and lie between the same two consecutive points of `ℤ + ℤθ`.

Here it is proved for all `θ > 0` and all complex `z`, `z'` for which the weights are defined, that
is, for which `t = zz'/θ` is not in `{0, -1, -2, …}`. The last theorem is the statement for the
slice `z = rD`, `z' = s`, `θ = D` of the paper: all pivots are positive if and only if no point of
the content set lies between `rD` and `s`, end points included, so that `s` is in the interior of
the cell chamber of `rD` (Theorem 8.4).

The idea. A weight is a positive number times `∏ (z - ξ_c)(z' - ξ_c) / (t)_n`, a product over the
cells `c`, with the content `ξ_c = (i-1)θ - (j-1)`. If one cell `c` is added to a diagram with `n`
cells, this changes by the factor `(z - ξ_c)(z' - ξ_c) / (t + n)`. A cell `c` other than the first
can be added to diagrams with arbitrarily large `n`. So `(z - ξ_c)(z' - ξ_c)` is a positive number.
The contents `-1` and `-2` show that `z + z'` and `zz'` are real.
-/
import GindikinRank.ComplexParameters
import GindikinRank.Ladder

namespace GindikinRank

open Finset

variable {θ : ℝ} {z z' : ℂ}

/-! ### Positive real numbers in `ℂ` -/

/-- A complex number that is real and positive. -/
def IsPos (w : ℂ) : Prop := ∃ x : ℝ, 0 < x ∧ w = x

namespace IsPos

lemma mul {v w : ℂ} (hv : IsPos v) (hw : IsPos w) : IsPos (v * w) := by
  obtain ⟨x, hx, rfl⟩ := hv
  obtain ⟨y, hy, rfl⟩ := hw
  exact ⟨x * y, mul_pos hx hy, by push_cast; rfl⟩

lemma div {v w : ℂ} (hv : IsPos v) (hw : IsPos w) : IsPos (v / w) := by
  obtain ⟨x, hx, rfl⟩ := hv
  obtain ⟨y, hy, rfl⟩ := hw
  exact ⟨x / y, div_pos hx hy, by push_cast; rfl⟩

lemma ne_zero {v : ℂ} (hv : IsPos v) : v ≠ 0 := by
  obtain ⟨x, hx, rfl⟩ := hv
  exact Complex.ofReal_ne_zero.2 hx.ne'

lemma prod {ι : Type*} (S : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ S, IsPos (f i)) :
    IsPos (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert i S hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma mul_iff {v w : ℂ} (hv : IsPos v) : IsPos (v * w) ↔ IsPos w :=
  ⟨fun h => by simpa [hv.ne_zero] using h.div hv, hv.mul⟩

/-- If `f/(t + n)` is positive for arbitrarily large `n`, then `f` is positive. -/
lemma of_div {f t : ℂ} (ht : ∀ n : ℕ, t + n ≠ 0) (h : ∀ N : ℕ, ∃ n ≥ N, IsPos (f / (t + n))) :
    IsPos f := by
  have h1 : ∀ N : ℕ, ∃ n ≥ N, ∃ p : ℝ, 0 < p ∧ f.re = p * (t.re + n) ∧
      f.im = p * t.im := fun N => by
    obtain ⟨n, hn, p, hp, h2⟩ := h N
    rw [div_eq_iff (ht n)] at h2
    exact ⟨n, hn, p, hp, by rw [h2]; simp, by rw [h2]; simp⟩
  obtain ⟨n₁, -, p₁, hp₁, h2, h3⟩ := h1 0
  obtain ⟨n₂, hn, p₂, hp₂, h4, h5⟩ := h1 (n₁ + 1)
  have h6 : t.im = 0 := by
    by_contra h6
    have h7 : p₁ = p₂ := mul_right_cancel₀ h6 (h3.symm.trans h5)
    rw [h2, h7] at h4
    have h8 := mul_left_cancel₀ hp₂.ne' h4
    have h9 : (n₁ : ℝ) = n₂ := by linarith
    have : n₁ = n₂ := by exact_mod_cast h9
    omega
  obtain ⟨n, hn, p, hp, h7, -⟩ := h1 (⌈-t.re⌉₊ + 1)
  refine ⟨f.re, ?_, Complex.ext rfl (by rw [h3, h6, mul_zero]; rfl)⟩
  rw [h7]
  refine mul_pos hp ?_
  have h8 : ((⌈-t.re⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at h8
  linarith [Nat.le_ceil (-t.re)]

end IsPos

/-! ### The weights as products over the cells -/

/-- The factor `(z - ξ_c)(z' - ξ_c)` of the cell `c`. -/
noncomputable def zFactor (θ : ℝ) (z z' : ℂ) (c : ℕ × ℕ) : ℂ := (z - root θ c) * (z' - root θ c)

/-- The part `∏ (z - ξ_c)(z' - ξ_c) / (t)_n` of the weight. -/
noncomputable def zPart (θ : ℝ) (z z' : ℂ) (μ : YoungDiagram) : ℂ :=
  (∏ c ∈ μ.cells, zFactor θ z z' c) / (ascPochhammer ℂ μ.card).eval (z * z' / θ)

lemma isPos_zWeightC_iff (hθ : 0 < θ) (μ : YoungDiagram) :
    IsPos (zWeightC z z' θ μ) ↔ IsPos (zPart θ z z' μ) := by
  obtain ⟨h1, h2⟩ := hookBO_pos hθ μ
  have h3 : IsPos ((μ.card.factorial / (hookBO θ μ * hookBO' θ μ) : ℝ) : ℂ) :=
    ⟨_, by positivity, rfl⟩
  have h4 : genPochC θ μ z * genPochC θ μ z' = ∏ c ∈ μ.cells, zFactor θ z z' c := by
    rw [genPochC, genPochC, ← prod_mul_distrib]
    exact prod_congr rfl fun c _ => by rw [zFactor, root]; push_cast; ring
  have h5 : zWeightC z z' θ μ =
      ((μ.card.factorial / (hookBO θ μ * hookBO' θ μ) : ℝ) : ℂ) * zPart θ z z' μ := by
    rw [zWeightC, zPart, mul_assoc, h4]; push_cast; ring
  rw [h5, h3.mul_iff]

/-- If every cell has a positive factor, then all weights are positive. -/
lemma isPos_zPart (hθ : 0 < θ) (h : ∀ c, IsPos (zFactor θ z z' c)) (μ : YoungDiagram) :
    IsPos (zPart θ z z' μ) := by
  have h1 : IsPos (z * z' / θ) := by
    have h2 := (h (0, 0)).div ⟨θ, hθ, rfl⟩
    simpa [zFactor] using h2
  refine (IsPos.prod _ fun c _ => h c).div ?_
  generalize μ.card = n
  obtain ⟨t, ht, h1⟩ := h1
  rw [h1]
  induction n with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact ih.mul ⟨t + n, by positivity, by push_cast; rfl⟩

/-- Every cell but the first can be added to arbitrarily large diagrams. -/
lemma exists_add_cell {c : ℕ × ℕ} (hc : c ≠ (0, 0)) (N : ℕ) :
    ∃ μ₀ μ : YoungDiagram, c ∉ μ₀.cells ∧ μ.cells = insert c μ₀.cells ∧ N ≤ μ₀.card := by
  classical
  obtain ⟨c', h1, h2⟩ : ∃ c' : ℕ × ℕ, ¬ c ≤ c' ∧ N + 1 ≤ area c' := by
    obtain ⟨i, j⟩ := c
    rcases i with _ | i
    · rcases j with _ | j
      · exact absurd rfl hc
      · refine ⟨(N, j), fun h => absurd h.2 (by simp), ?_⟩
        rw [area]; exact Nat.le_mul_of_pos_right _ j.succ_pos
    · refine ⟨(i, N), fun h => absurd h.1 (by simp), ?_⟩
      rw [area]; exact Nat.le_mul_of_pos_left _ i.succ_pos
  set μ : YoungDiagram := rect c ⊔ rect c' with hμ
  have h3 : c ∈ μ := YoungDiagram.mem_sup.2 (.inl (mem_rect.2 le_rfl))
  have h4 : ∀ y ∈ μ, c ≤ y → y = c := fun y hy h => by
    rcases YoungDiagram.mem_sup.1 hy with h5 | h5
    · exact le_antisymm (mem_rect.1 h5) h
    · exact absurd (h.trans (mem_rect.1 h5)) h1
  have h5 : N + 1 ≤ μ.card :=
    h2.trans (area_le_card (YoungDiagram.mem_sup.2 (.inr (mem_rect.2 le_rfl))))
  let μ₀ : YoungDiagram :=
    { cells := μ.cells.erase c
      isLowerSet := fun x y hyx hx => by
        rw [mem_coe, mem_erase] at hx ⊢
        refine ⟨fun h => hx.1 (h4 x hx.2 (h ▸ hyx)), μ.isLowerSet hyx hx.2⟩ }
  refine ⟨μ₀, μ, notMem_erase _ _, (insert_erase h3).symm, ?_⟩
  have h6 : μ₀.card = μ.card - 1 := card_erase_of_mem h3
  omega

/-- If all weights are positive, then every cell but the first has a positive factor. -/
lemma isPos_zFactor (ht : ∀ n : ℕ, z * z' / θ ≠ -n) (h : ∀ μ, IsPos (zPart θ z z' μ))
    {c : ℕ × ℕ} (hc : c ≠ (0, 0)) : IsPos (zFactor θ z z' c) := by
  classical
  have ht' : ∀ n : ℕ, z * z' / θ + n ≠ 0 := fun n h => ht n (eq_neg_of_add_eq_zero_left h)
  refine IsPos.of_div ht' fun N => ?_
  obtain ⟨μ₀, μ, h1, h2, h3⟩ := exists_add_cell hc N
  refine ⟨μ₀.card, h3, ?_⟩
  have h4 : μ.card = μ₀.card + 1 := by
    rw [YoungDiagram.card, h2, card_insert_of_notMem h1]
  have h5 : zPart θ z z' μ =
      zPart θ z z' μ₀ * (zFactor θ z z' c / (z * z' / θ + μ₀.card)) := by
    rw [zPart, zPart, h2, prod_insert h1, h4, ascPochhammer_succ_eval, div_mul_div_comm,
      mul_comm (zFactor θ z z' c)]
  have h6 := h μ
  rwa [h5, (h μ₀).mul_iff] at h6

/-! ### The classification -/

/-- The two numbers are conjugate, or both are real. -/
lemma conj_or_real (h1 : IsPos (zFactor θ z z' (0, 1))) (h2 : IsPos (zFactor θ z z' (0, 2))) :
    z' = starRingEnd ℂ z ∨ ∃ x y : ℝ, z = x ∧ z' = y := by
  obtain ⟨p, -, h1⟩ := h1
  obtain ⟨q, -, h2⟩ := h2
  have f1 : zFactor θ z z' (0, 1) = z * z' + (z + z') + (1 : ℝ) := by
    rw [zFactor, root]; push_cast; ring
  have f2 : zFactor θ z z' (0, 2) = z * z' + (z + z') + (z + z') + (4 : ℝ) := by
    rw [zFactor, root]; push_cast; ring
  have e1 := congrArg Complex.im (f1.symm.trans h1)
  have e2 := congrArg Complex.im (f2.symm.trans h2)
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im] at e1 e2
  have e3 : z.im + z'.im = 0 := by linarith
  have e4 : z.im * (z'.re - z.re) = 0 := by
    have e5 : z'.im = -z.im := by linarith
    rw [e5] at e1
    linarith
  rcases mul_eq_zero.1 e4 with h | h
  · exact .inr ⟨z.re, z'.re, Complex.ext rfl (by simpa using h),
      Complex.ext rfl (by simp; linarith)⟩
  · exact .inl (Complex.ext (by simp; linarith) (by simp; linarith))

/-- Section 8.2, the classification of Borodin and Olshanski, for every `θ > 0`: let `t = zz'/θ` be
none of the numbers `0, -1, -2, …`, so that all weights `M^{(n)}_{z,z',θ}(λ)` are defined. They are
all real and positive if and only if either `z' = z̄` and `z` is not in the content set
`{(i-1)θ - (j-1)}`, or `z` and `z'` are real and no point of the content set lies between them, end
points included. -/
theorem zWeightC_pos_iff (hθ : 0 < θ) (ht : ∀ n : ℕ, z * z' / θ ≠ -n) :
    (∀ μ, IsPos (zWeightC z z' θ μ)) ↔
      (z' = starRingEnd ℂ z ∧ ∀ ξ ∈ contentSet θ, z ≠ ξ) ∨
        ∃ x y : ℝ, z = x ∧ z' = y ∧ ∀ ξ ∈ contentSet θ, ξ ∉ Set.uIcc x y := by
  simp only [isPos_zWeightC_iff hθ]
  constructor
  · intro h
    have h1 := fun c hc => isPos_zFactor ht h (c := c) hc
    have h0 : z ≠ 0 := fun h0 => ht 0 (by simp [h0])
    rcases conj_or_real (h1 (0, 1) (by simp)) (h1 (0, 2) (by simp)) with h2 | ⟨x, y, rfl, rfl⟩
    · refine .inl ⟨h2, ?_⟩
      rintro _ ⟨c, rfl⟩ h3
      by_cases hc : c = (0, 0)
      · exact h0 (by rw [h3, hc]; simp)
      · exact (h1 c hc).ne_zero (by rw [zFactor, h3]; simp)
    · refine .inr ⟨x, y, rfl, rfl, ?_⟩
      -- the factors of the cells in real numbers
      have h2 : ∀ c, c ≠ (0, 0) → 0 < (x - root θ c) * (y - root θ c) := fun c hc => by
        obtain ⟨p, hp, h2⟩ := h1 c hc
        have h3 : (x - root θ c) * (y - root θ c) = p := by
          have : (((x - root θ c) * (y - root θ c) : ℝ) : ℂ) = p := by
            rw [← h2, zFactor]; push_cast; rfl
          exact_mod_cast this
        rw [h3]; exact hp
      have hx : x ≠ 0 := fun hx => h0 (by rw [hx]; simp)
      have hy : y ≠ 0 := fun hy => ht 0 (by simp [hy])
      have h3 : ∀ c, 0 < (x - root θ c) * (y - root θ c) := fun c => by
        by_cases hc : c = (0, 0)
        swap
        · exact h2 c hc
        rw [hc, root_zero, sub_zero, sub_zero]
        by_cases hq : ∃ q : ℚ, θ = q
        · -- `0` is also the content of another cell
          obtain ⟨a, b, ha, hb, -, rfl⟩ := exists_coprime_of_rat hθ hq
          have h4 : root ((a : ℝ) / b) (b, a) = 0 := by
            have : (b : ℝ) ≠ 0 := by positivity
            rw [root]; field_simp; ring
          have h5 := h2 (b, a) (by simp [hb.ne'])
          rwa [h4, sub_zero, sub_zero] at h5
        · -- the contents are dense, so `x < 0 < y` and `y < 0 < x` are impossible
          have hirr : Irrational θ := fun ⟨q, hq'⟩ => hq ⟨q, hq'.symm⟩
          by_contra! h4
          have h5 : ∀ u v : ℝ, u < v → 0 < (u - v) * (u - v) := fun u v h =>
            mul_pos_of_neg_of_neg (sub_neg.2 h) (sub_neg.2 h)
          have h6 : ∀ u v : ℝ, u < v →
              (∀ c, c ≠ (0, 0) → 0 < (u - root θ c) * (v - root θ c)) → False := fun u v huv h => by
            obtain ⟨c, hc1, hc2, hc3⟩ := exists_root_near hθ hirr huv 1
            have h7 := h c (fun h => by rw [h] at hc1; simp at hc1)
            nlinarith [mul_pos (sub_pos.2 hc2) (sub_pos.2 hc3)]
          rcases lt_trichotomy x y with h7 | h7 | h7
          · exact h6 x y h7 h2
          · rw [h7] at h4
            exact absurd h4 (not_le.2 (mul_self_pos.2 hy))
          · exact h6 y x h7 fun c hc => by rw [mul_comm]; exact h2 c hc
      rintro _ ⟨c, rfl⟩ h4
      have h5 := h3 c
      rcases Set.mem_uIcc.1 h4 with ⟨h6, h7⟩ | ⟨h6, h7⟩
      · nlinarith [mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 h7)]
      · nlinarith [mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 h7)]
  · rintro (⟨rfl, h⟩ | ⟨x, y, rfl, rfl, h⟩)
    · refine isPos_zPart hθ fun c => ⟨Complex.normSq (z - root θ c),
        Complex.normSq_pos.2 (sub_ne_zero.2 (h _ ⟨c, rfl⟩)), ?_⟩
      rw [← Complex.mul_conj, zFactor, map_sub, Complex.conj_ofReal]
    · refine isPos_zPart hθ fun c => ⟨(x - root θ c) * (y - root θ c), ?_, by
        rw [zFactor]; push_cast; rfl⟩
      have h1 := h _ ⟨c, rfl⟩
      rw [Set.mem_uIcc] at h1
      push Not at h1
      rcases lt_or_ge (root θ c) x with h2 | h2
      · have h3 : root θ c < y := by
          by_contra! h3
          exact absurd (h1.2 h3) (not_lt.2 h2.le)
        exact mul_pos (sub_pos.2 h2) (sub_pos.2 h3)
      · rcases h2.eq_or_lt with h3 | h3
        · have h4 := h1.1 h3.le
          have h5 : ¬ y ≤ root θ c := fun h6 => absurd (h1.2 h6) (by rw [h3]; exact lt_irrefl _)
          exact absurd h4 (not_lt.2 (not_le.1 h5).le)
        · exact mul_pos_of_neg_of_neg (sub_neg.2 h3) (sub_neg.2 (h1.1 h3.le))

/-- Section 8.2 for rational `θ = a/b` in lowest terms: the principal series, or the complementary
series, where `z` and `z'` are real and lie strictly between the same two consecutive points of
`ℤ + ℤθ = ℤ/b`. -/
theorem zWeightC_pos_iff_rat {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (ht : ∀ n : ℕ, z * z' / ((a : ℝ) / b : ℝ) ≠ -n) :
    (∀ μ, IsPos (zWeightC z z' ((a : ℝ) / b) μ)) ↔
      (z' = starRingEnd ℂ z ∧ ∀ m : ℤ, z ≠ ((m : ℝ) / b : ℝ)) ∨
        ∃ (x y : ℝ) (m : ℤ), z = x ∧ z' = y ∧ x ∈ Set.Ioo ((m : ℝ) / b) ((m + 1 : ℝ) / b) ∧
          y ∈ Set.Ioo ((m : ℝ) / b) ((m + 1 : ℝ) / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [zWeightC_pos_iff (by positivity) ht, contentSet_rat ha hb hab]
  refine or_congr (and_congr_right fun _ => Set.forall_mem_range) ?_
  refine exists_congr fun x => exists_congr fun y => ?_
  simp only [Set.forall_mem_range, exists_and_left]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
  · refine ⟨⌊x * b⌋, ?_⟩
    have h1 : ∀ m : ℤ, ((m : ℝ) / b < x ∧ (m : ℝ) / b < y) ∨ (x < (m : ℝ) / b ∧ y < (m : ℝ) / b) :=
      fun m => by
        have h2 := h m
        rw [Set.mem_uIcc] at h2
        push Not at h2
        rcases lt_trichotomy ((m : ℝ) / b) x with h3 | h3 | h3
        · exact .inl ⟨h3, by by_contra! h4; exact absurd (h2.2 h4) (not_lt.2 h3.le)⟩
        · exact absurd ((h2.1 h3.ge)) (by
            by_contra! h4; exact absurd (h2.2 h4.le) (by rw [h3]; exact lt_irrefl _))
        · exact .inr ⟨h3, h2.1 h3.le⟩
    have h2 : (⌊x * b⌋ : ℝ) / b ≤ x := (div_le_iff₀ hb').2 (Int.floor_le _)
    have h3 : x < ((⌊x * b⌋ + 1 : ℤ) : ℝ) / b := (lt_div_iff₀ hb').2 (by
      push_cast; exact Int.lt_floor_add_one _)
    have h4 := (h1 ⌊x * b⌋).resolve_right fun h => absurd h.1 (not_lt.2 h2)
    have h5 := (h1 (⌊x * b⌋ + 1)).resolve_left fun h => absurd h.1 (not_lt.2 h3.le)
    push_cast at h5
    exact ⟨⟨h4.1, h5.1⟩, h4.2, h5.2⟩
  · rintro ⟨m, ⟨h1, h2⟩, h3, h4⟩ n h5
    have h6 : (m : ℝ) / b < (n : ℝ) / b ∧ (n : ℝ) / b < (m + 1 : ℝ) / b := by
      rcases Set.mem_uIcc.1 h5 with ⟨h6, h7⟩ | ⟨h6, h7⟩
      · exact ⟨h1.trans_le h6, h7.trans_lt h4⟩
      · exact ⟨h3.trans_le h6, h7.trans_lt h2⟩
    have h7 : (m : ℝ) < n := (div_lt_div_iff_of_pos_right hb').1 h6.1
    have h8 : (n : ℝ) < m + 1 := (div_lt_div_iff_of_pos_right hb').1 h6.2
    have h9 : m < n := by exact_mod_cast h7
    have h10 : n < m + 1 := by exact_mod_cast h8
    omega

/-- Section 8.2 for irrational `θ`: only the principal series. -/
theorem zWeightC_pos_iff_irrational (hθ : 0 < θ) (hirr : Irrational θ)
    (ht : ∀ n : ℕ, z * z' / θ ≠ -n) :
    (∀ μ, IsPos (zWeightC z z' θ μ)) ↔
      z' = starRingEnd ℂ z ∧ ∀ ξ ∈ contentSet θ, z ≠ ξ := by
  rw [zWeightC_pos_iff hθ ht]
  refine ⟨?_, .inl⟩
  rintro (h | ⟨x, y, rfl, rfl, h⟩)
  · exact h
  have h1 : x = y := by
    by_contra h1
    obtain ⟨c, -, h2⟩ := exists_root_near hθ hirr (min_lt_max.2 h1) 0
    exact h _ ⟨c, rfl⟩ (Set.Ioo_subset_Icc_self h2)
  refine ⟨by rw [h1, Complex.conj_ofReal], fun ξ hξ h2 => h ξ hξ ?_⟩
  have h3 : x = ξ := by exact_mod_cast h2
  rw [h3]; exact Set.left_mem_uIcc

/-- The slice `z = rD`, `z' = s`, `θ = D` of the paper: all pivots `π_λ(s)` are positive if and only
if no point of the content set `Λ_D` lies between `rD` and `s`, end points included. So the interior
of the cell chamber of Theorem 8.4 corresponds to the strictly positive real parameters. -/
theorem pivot_pos_iff_content {r D s : ℝ} (hD : 0 < D) :
    (∀ μ, 0 < pivot r D μ s) ↔ ∀ ξ ∈ contentSet D, ξ ∉ Set.uIcc (r * D) s := by
  have key : 0 < r * s → ((∀ μ, 0 < pivot r D μ s) ↔
      ∀ ξ ∈ contentSet D, ξ ∉ Set.uIcc (r * D) s) := fun h0 => by
    have e1 : ((r * D : ℝ) : ℂ) * (s : ℂ) / (D : ℂ) = (r * s : ℝ) := by
      have hD' : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD.ne'
      push_cast; field_simp
    have ht : ∀ n : ℕ, ((r * D : ℝ) : ℂ) * (s : ℂ) / (D : ℂ) ≠ -n := fun n h => by
      rw [e1] at h
      have h1 : r * s = -(n : ℝ) := by exact_mod_cast h
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    have h1 : ∀ μ, IsPos (zWeightC (r * D : ℝ) s D μ) ↔ 0 < pivot r D μ s := fun μ => by
      have h2 : IsPos ((ascPochhammer ℂ μ.card).eval ((r * s : ℝ) : ℂ)) := by
        generalize μ.card = n
        induction n with
        | zero => exact ⟨1, one_pos, by simp⟩
        | succ n ih =>
          rw [ascPochhammer_succ_eval]
          exact ih.mul ⟨r * s + n, by positivity, by push_cast; rfl⟩
      have h3 := pivotC_eq_zWeight hD r s μ (by exact_mod_cast h2.ne_zero)
      have h4 : IsPos ((hookBO D μ / μ.card.factorial : ℝ) : ℂ) :=
        ⟨_, div_pos (hookBO_pos hD μ).1 (by positivity), rfl⟩
      have h5 : ((pivot r D μ s : ℝ) : ℂ) = (ascPochhammer ℂ μ.card).eval ((r * s : ℝ) : ℂ) *
          ((hookBO D μ / μ.card.factorial : ℝ) : ℂ) * zWeightC (r * D : ℝ) s D μ := by
        rw [← pivotC_ofReal, h3]; push_cast; ring
      rw [← (h2.mul h4).mul_iff, ← h5]
      exact ⟨fun ⟨x, hx, h⟩ => by rw [Complex.ofReal_inj.1 h]; exact hx, fun h => ⟨_, h, rfl⟩⟩
    simp only [← h1]
    rw [zWeightC_pos_iff hD ht]
    constructor
    · rintro (⟨h2, h3⟩ | ⟨x, y, h2, h3, h4⟩)
      · rw [Complex.conj_ofReal, Complex.ofReal_inj] at h2
        intro ξ hξ h4
        rw [h2, Set.uIcc_self, Set.mem_singleton_iff] at h4
        exact h3 ξ hξ (by rw [h4])
      · rwa [Complex.ofReal_inj.1 h2, Complex.ofReal_inj.1 h3]
    · exact fun h => .inr ⟨_, _, rfl, rfl, h⟩
  constructor
  · intro h
    have h1 := h (rect (0, 0))
    rw [pivot_one_box hD] at h1
    exact (key h1).1 h
  · intro h
    refine (key ?_).2 h
    have h1 := h 0 ⟨(0, 0), root_zero D⟩
    rw [Set.mem_uIcc] at h1
    push Not at h1
    rcases lt_trichotomy 0 (r * D) with h2 | h2 | h2
    · have h3 : 0 < s := by by_contra! h3; exact absurd (h1.2 h3) (not_lt.2 h2.le)
      exact mul_pos ((mul_pos_iff_of_pos_right hD).1 h2) h3
    · have h3 := h1.1 h2.ge
      exact absurd (h1.2 h3.le) (by rw [← h2]; exact lt_irrefl _)
    · have h3 := h1.1 h2.le
      refine mul_pos_of_neg_of_neg ?_ h3
      by_contra! h4
      exact absurd (mul_nonneg h4 hD.le) (not_le.2 h2)

end GindikinRank
