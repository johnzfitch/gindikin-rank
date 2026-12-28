/-
"The Barnes--Gindikin Symbol at Fractional Rank", Theorem 12.2, first step: the lower bound
`1/π_λ(s) ≤ C (m + 1)^A / ∏ λ_i!` for the nonzero pivots of the partitions `λ` of `m` with at most
`n` rows.

The paper compares `(u)_q` with `q!` through the Gamma function. Here the quotient of the two is
written as a product of factors `1 + K/(a + 1)`, which is at most a power of `q + 1`.
-/
import GindikinRank.Pairing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Normed

namespace GindikinRank

open Finset Filter Topology

/-! ### Rising factorials -/

lemma rising_eq_prod (t : ℝ) (n : ℕ) : rising t n = ∏ a ∈ range n, (t + a) := by
  rw [rising]
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ← ih, ascPochhammer_succ_eval]

lemma factorial_eq_prod (n : ℕ) : (n.factorial : ℝ) = ∏ a ∈ range n, ((a : ℝ) + 1) := by
  rw [← prod_range_add_one_eq_factorial]; push_cast; rfl

/-- A product of factors `1 + K/(a + u)` is at most a power of the number of factors plus one. -/
lemma exists_prod_one_add_le {K u : ℝ} (hK : 0 ≤ K) (hu : 0 < u) :
    ∃ A : ℕ, ∀ q : ℕ, ∏ a ∈ range q, (1 + K / (a + u)) ≤ ((q : ℝ) + 1) ^ A := by
  have hv : 0 < min u 1 := lt_min hu one_pos
  refine ⟨⌈K / min u 1⌉₊, fun q => ?_⟩
  set A := ⌈K / min u 1⌉₊ with hA
  have hA' : K ≤ A * min u 1 := (div_le_iff₀ hv).1 (Nat.le_ceil _)
  induction q with
  | zero => simp
  | succ q ih =>
    have hq : (0 : ℝ) < q + 1 := by positivity
    have h1 : K / (q + u) ≤ A / (q + 1) := by
      rw [div_le_div_iff₀ (by positivity) hq]
      have h2 : min u 1 * (q + 1) ≤ q + u := by
        have h3 : min u 1 * q ≤ 1 * q := by gcongr; exact min_le_right _ _
        have h4 := min_le_left u 1
        linarith
      calc K * (q + 1) ≤ A * min u 1 * (q + 1) := by gcongr
        _ = A * (min u 1 * (q + 1)) := by ring
        _ ≤ A * (q + u) := by gcongr
    have h5 : 1 + (A : ℝ) * (1 / (q + 1)) ≤ (1 + 1 / ((q : ℝ) + 1)) ^ A :=
      one_add_mul_le_pow (by have : (0 : ℝ) ≤ 1 / (q + 1) := by positivity
                             linarith) A
    rw [prod_range_succ]
    calc (∏ a ∈ range q, (1 + K / (a + u))) * (1 + K / (q + u))
        ≤ ((q : ℝ) + 1) ^ A * (1 + 1 / ((q : ℝ) + 1)) ^ A := by
          refine mul_le_mul ih ?_ (by positivity) (by positivity)
          refine le_trans ?_ h5
          rw [mul_one_div]; linarith
      _ = (((q + 1 : ℕ) : ℝ) + 1) ^ A := by
          rw [← mul_pow]; congr 1; push_cast; field_simp

lemma exists_rising_le {v : ℝ} (hv : 0 < v) :
    ∃ A : ℕ, ∀ q : ℕ, rising v q ≤ q.factorial * ((q : ℝ) + 1) ^ A := by
  obtain ⟨A, hA⟩ := exists_prod_one_add_le hv.le one_pos
  refine ⟨A, fun q => ?_⟩
  rw [rising_eq_prod, factorial_eq_prod]
  calc ∏ a ∈ range q, (v + a) ≤ ∏ a ∈ range q, (((a : ℝ) + 1) * (1 + v / (a + 1))) := by
        refine prod_le_prod₀ (fun a _ => by positivity) fun a _ => ?_
        have : (0 : ℝ) < a + 1 := by positivity
        rw [mul_add, mul_div_cancel₀ v this.ne']; linarith
    _ ≤ _ := by
        rw [prod_mul_distrib]
        exact mul_le_mul_of_nonneg_left (hA q) (prod_nonneg fun a _ => by positivity)

/-- For every real `u` the nonzero values of `(u)_q` are at least `C⁻¹ (q + 1)^{-A} q!`. -/
lemma exists_factorial_le_rising (u : ℝ) : ∃ (C : ℝ) (A : ℕ), 0 < C ∧ ∀ q : ℕ, rising u q ≠ 0 →
    (q.factorial : ℝ) ≤ C * ((q : ℝ) + 1) ^ A * |rising u q| := by
  by_cases hu : ∃ p : ℕ, u + p = 0
  · obtain ⟨p, hp⟩ := hu
    refine ⟨p.factorial, 0, by positivity, fun q hq => ?_⟩
    rw [rising_eq_prod] at hq ⊢
    have h1 : q ≤ p := by
      by_contra! h
      exact hq (prod_eq_zero (mem_range.2 h) hp)
    have h2 : 1 ≤ |∏ a ∈ range q, (u + a)| := by
      rw [abs_prod]
      refine Finset.one_le_prod₀ fun a ha => ?_
      have h3 : a + 1 ≤ p := (mem_range.1 ha).trans_le h1
      have h4 : (a : ℝ) + 1 ≤ p := by exact_mod_cast h3
      rw [abs_of_nonpos (by linarith)]; linarith
    have h5 : (q.factorial : ℝ) ≤ p.factorial := by exact_mod_cast Nat.factorial_le h1
    rw [pow_zero, mul_one]
    exact h5.trans (le_mul_of_one_le_right (by positivity) h2)
  · push Not at hu
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ a : ℕ, |((1 : ℝ) + 1 * a) / (u + 1 * a)| ≤ B := by
      have h1 := (tendsto_add_mul_div_add_mul_atTop_nhds (1 : ℝ) u 1 one_ne_zero).abs
      obtain ⟨B, hB⟩ := h1.bddAbove_range
      exact ⟨B, fun a => hB ⟨a, rfl⟩⟩
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    obtain ⟨A, hA⟩ := exists_prod_one_add_le (K := |1 - u| * B) (by positivity) one_pos
    refine ⟨1, A, one_pos, fun q _ => ?_⟩
    rw [rising_eq_prod, abs_prod, factorial_eq_prod, one_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hA q) (prod_nonneg fun a _ => abs_nonneg _))
    rw [← prod_mul_distrib]
    refine prod_le_prod₀ (fun a _ => by positivity) fun a _ => ?_
    have h2 : 0 < |u + a| := abs_pos.2 (hu a)
    have h3 : (0 : ℝ) < a + 1 := by positivity
    have h4 : (a : ℝ) + 1 ≤ B * |u + a| := by
      have := hB a
      rw [one_mul, abs_div, div_le_iff₀ h2, abs_of_pos (by linarith)] at this
      linarith
    have h5 : (a : ℝ) + 1 ≤ |u + a| + |1 - u| := by
      have := abs_add_le (u + a) (1 - u)
      rw [show u + a + (1 - u) = a + 1 by ring, abs_of_pos h3] at this
      exact this
    have h6 : |1 - u| ≤ |1 - u| * B / (a + 1) * |u + a| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h3, mul_assoc]
      exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    linarith

/-! ### Products over the rows -/

variable {μ : YoungDiagram} {n : ℕ} {D r s : ℝ}

lemma prod_cells_rows {M : Type*} [CommMonoid M] (h : μ.colLen 0 ≤ n) (f : ℕ × ℕ → M) :
    ∏ c ∈ μ.cells, f c = ∏ i ∈ range n, ∏ j ∈ range (μ.rowLen i), f (i, j) := by
  have h1 : ∀ c ∈ μ.cells, c.1 ∈ range n := fun c hc => by
    have h2 : (c.1, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le c.2) ((μ.mem_cells c).1 hc)
    exact mem_range.2 ((YoungDiagram.mem_iff_lt_colLen.1 h2).trans_le h)
  rw [← prod_fiberwise_of_maps_to h1]
  refine prod_congr rfl fun i _ => ?_
  have h2 : μ.cells.filter (fun c => c.1 = i) = μ.row i := rfl
  rw [h2, YoungDiagram.row_eq_prod, prod_product, prod_singleton]

lemma sum_rowLen (h : μ.colLen 0 ≤ n) : ∑ i ∈ range n, μ.rowLen i = μ.card := by
  have h1 := prod_cells_rows (M := Multiplicative ℕ) h fun _ => Multiplicative.ofAdd 1
  simp only [prod_const, card_range] at h1
  rw [YoungDiagram.card]
  have h2 := congrArg Multiplicative.toAdd h1
  rw [toAdd_prod] at h2
  simpa using h2.symm

lemma rowLen_eq_zero (h : μ.colLen 0 ≤ n) {i : ℕ} (hi : n ≤ i) : μ.rowLen i = 0 := by
  by_contra h1
  have h2 : (i, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h1)
  have := YoungDiagram.mem_iff_lt_colLen.1 h2
  omega

lemma ext_rowLen {ν : YoungDiagram} (h1 : μ.colLen 0 ≤ n) (h2 : ν.colLen 0 ≤ n)
    (h : ∀ i < n, μ.rowLen i = ν.rowLen i) : μ = ν := by
  refine SetLike.ext fun c => ?_
  rw [← Prod.mk.eta (p := c), YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
  rcases lt_or_ge c.1 n with h3 | h3
  · rw [h _ h3]
  · rw [rowLen_eq_zero h1 h3, rowLen_eq_zero h2 h3]

/-- `F_{λ,D}(y) = ∏_i (y - (i - 1)D)_{λ_i}`. -/
lemma cellPoly_eq_rows (h : μ.colLen 0 ≤ n) (D y : ℝ) :
    cellPoly D μ y = ∏ i ∈ range n, rising (y - i * D) (μ.rowLen i) := by
  rw [cellPoly, prod_cells_rows h]
  refine prod_congr rfl fun i _ => ?_
  rw [rising_eq_prod]
  exact prod_congr rfl fun j _ => by rw [root]; ring

/-- `D^{|λ|} H_λ(D) ≤ ∏_i (nD)_{λ_i}` for a partition with at most `n` rows. -/
lemma hook_le_rows (hD : 0 < D) (h : μ.colLen 0 ≤ n) :
    D ^ μ.card * hook D μ ≤ ∏ i ∈ range n, rising (n * D) (μ.rowLen i) := by
  have h1 : D ^ μ.card * hook D μ = ∏ c ∈ μ.cells, ((arm μ c : ℝ) + D * (leg μ c + 1)) := by
    rw [hook, YoungDiagram.card, ← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun c _ => by field_simp; ring
  rw [h1, prod_cells_rows h]
  refine prod_le_prod₀ (fun i _ => prod_nonneg fun j _ => by positivity) fun i hi => ?_
  rw [rising_eq_prod, ← prod_range_reflect]
  refine prod_le_prod₀ (fun j _ => by positivity) fun j hj => ?_
  have hj' := mem_range.1 hj
  have hi' := mem_range.1 hi
  have h2 : arm μ (i, μ.rowLen i - 1 - j) = j := by
    simp only [arm]; omega
  have h3 : leg μ (i, μ.rowLen i - 1 - j) + 1 ≤ n := by
    have := μ.colLen_anti 0 (μ.rowLen i - 1 - j) (Nat.zero_le _)
    simp only [leg]; omega
  have h4 : (leg μ (i, μ.rowLen i - 1 - j) : ℝ) + 1 ≤ n := by exact_mod_cast h3
  rw [h2, add_comm, mul_comm (n : ℝ)]
  gcongr

/-- Proof of Theorem 12.2, first step: `1/π_λ(s) ≤ C (m + 1)^A / ∏ λ_i!` for all partitions `λ` of
any `m` with at most `n` rows and `π_λ(s) > 0`. -/
theorem inv_pivot_le (hD : 0 < D) (r s : ℝ) (n : ℕ) : ∃ (C : ℝ) (A : ℕ), 0 < C ∧
    ∀ μ : YoungDiagram, μ.colLen 0 ≤ n → 0 < pivot r D μ s →
      1 / pivot r D μ s ≤ C * ((μ.card : ℝ) + 1) ^ A / ∏ i ∈ range n, (μ.rowLen i).factorial := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, 0, one_pos, fun μ h _ => ?_⟩
    have h1 : μ = ⊥ := by
      refine le_bot_iff.1 fun c hc => ?_
      have := YoungDiagram.mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le c.2) hc)
      omega
    subst h1
    simp [pivot, cellPoly, hook, YoungDiagram.card]
  choose C₁ A₁ hC₁ h₁ using fun i : ℕ => exists_factorial_le_rising (r * D - i * D)
  choose C₂ A₂ hC₂ h₂ using fun i : ℕ => exists_factorial_le_rising (s - i * D)
  obtain ⟨A₃, h₃⟩ := exists_rising_le (v := n * D) (by positivity)
  refine ⟨∏ i ∈ range n, (C₁ i * C₂ i), ∑ i ∈ range n, (A₁ i + A₂ i + A₃),
    prod_pos fun i _ => mul_pos (hC₁ i) (hC₂ i), fun μ hμ hp => ?_⟩
  have e0 := pivot_den_pos hD μ
  have e1 : cellPoly D μ (r * D) * cellPoly D μ s ≠ 0 := fun h => by
    rw [pivot, h, zero_div] at hp; exact lt_irrefl _ hp
  have e2 : 0 < cellPoly D μ (r * D) * cellPoly D μ s := by
    rw [pivot, div_pos_iff_of_pos_right e0] at hp; exact hp
  have e3 := (mul_ne_zero_iff.1 e1).1
  have e4 := (mul_ne_zero_iff.1 e1).2
  have e5 : cellPoly D μ (r * D) * cellPoly D μ s =
      ∏ i ∈ range n, (|rising (r * D - i * D) (μ.rowLen i)| *
        |rising (s - i * D) (μ.rowLen i)|) := by
    rw [prod_mul_distrib, ← abs_prod, ← abs_prod, ← cellPoly_eq_rows hμ, ← cellPoly_eq_rows hμ,
      ← abs_mul, abs_of_pos e2]
  rw [cellPoly_eq_rows hμ, prod_ne_zero_iff] at e3 e4
  have hf : 0 < ∏ i ∈ range n, ((μ.rowLen i).factorial : ℝ) :=
    prod_pos fun i _ => by positivity
  have key : ∀ i ∈ range n, rising (n * D) (μ.rowLen i) * (μ.rowLen i).factorial ≤
      C₁ i * C₂ i * ((μ.card : ℝ) + 1) ^ (A₁ i + A₂ i + A₃) *
        (|rising (r * D - i * D) (μ.rowLen i)| * |rising (s - i * D) (μ.rowLen i)|) := by
    intro i hi
    have hq : ((μ.rowLen i : ℕ) : ℝ) + 1 ≤ μ.card + 1 := by
      have : μ.rowLen i ≤ μ.card := by
        rw [← sum_rowLen hμ]; exact single_le_sum (fun _ _ => Nat.zero_le _) hi
      have : (μ.rowLen i : ℝ) ≤ μ.card := by exact_mod_cast this
      linarith
    have k1 := h₁ i _ (e3 i hi)
    have k2 := h₂ i _ (e4 i hi)
    have k3 := h₃ (μ.rowLen i)
    have c1 := (hC₁ i).le
    have c2 := (hC₂ i).le
    have hf : (0 : ℝ) < (μ.rowLen i).factorial := by positivity
    have hx := abs_nonneg (rising (r * D - i * D) (μ.rowLen i))
    have hy := abs_nonneg (rising (s - i * D) (μ.rowLen i))
    generalize |rising (r * D - i * D) (μ.rowLen i)| = x at *
    generalize |rising (s - i * D) (μ.rowLen i)| = y at *
    generalize ((μ.rowLen i).factorial : ℝ) = f at *
    calc rising (n * D) (μ.rowLen i) * f ≤ f * ((μ.rowLen i : ℝ) + 1) ^ A₃ * f := by gcongr
      _ = f * f * ((μ.rowLen i : ℝ) + 1) ^ A₃ := by ring
      _ ≤ (C₁ i * ((μ.rowLen i : ℝ) + 1) ^ A₁ i * x) * (C₂ i * ((μ.rowLen i : ℝ) + 1) ^ A₂ i * y) *
          ((μ.rowLen i : ℝ) + 1) ^ A₃ := by gcongr
      _ = C₁ i * C₂ i * ((μ.rowLen i : ℝ) + 1) ^ (A₁ i + A₂ i + A₃) * (x * y) := by
          rw [pow_add, pow_add]; ring
      _ ≤ _ := by gcongr
  have h5 : (∏ i ∈ range n, rising (n * D) (μ.rowLen i)) *
      ∏ i ∈ range n, ((μ.rowLen i).factorial : ℝ) ≤
      (∏ i ∈ range n, (C₁ i * C₂ i)) * ((μ.card : ℝ) + 1) ^ (∑ i ∈ range n, (A₁ i + A₂ i + A₃)) *
        (cellPoly D μ (r * D) * cellPoly D μ s) := by
    rw [e5, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i hi => mul_nonneg ?_ (by positivity)) key
    rw [rising_eq_prod]
    exact prod_nonneg fun a _ => by positivity
  rw [pivot, one_div_div, Nat.cast_prod, div_le_div_iff₀ e2 hf]
  refine le_trans ?_ h5
  gcongr
  exact hook_le_rows hD hμ

end GindikinRank
