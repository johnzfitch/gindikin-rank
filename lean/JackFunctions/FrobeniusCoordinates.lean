/-
"The Barnes--Gindikin Symbol at Fractional Rank", proof of Theorem 12.3: the point of the Thoma
simplex of a Young diagram.

For a diagram `ν` with `n` cells let `a_i` be the number of cells of row `i` that lie on the
diagonal or to the right of it, and `b_j` the number of cells of column `j` below the diagonal. The
point is `u = a / n`, `v = b / n` (`frobPoint`), and the sum of these numbers is `1` if `n > 0`. The
value of `p_q` at this point is a sum over the cells of `ν` (`thomaPow_frobPoint`). With the result
of `TransitionMoments.lean` this gives `h_{q+1}(ν) / (α n)^q - p_q(u, v) → 0` for `n → ∞` and `q ≥
2` (`tendsto_trMoment_sub_thomaPow`). A cell `(i, j)` with `i ≤ j` has content `α j - i = α (j - i)
+ (α - 1) i`, and `(i + 1)² ≤ n`, so the error is of order `n^{-1/2}`.
-/
import JackFunctions.ThomaSimplex
import JackFunctions.RelativeDimension
import Mathlib.Algebra.Order.Ring.GeomSum

namespace JackFunctions

open Finset MvPolynomial GindikinRank Filter Topology

variable {α : ℝ} {μ ν : YoungDiagram} {n i k : ℕ}

/-- A sum over the cells of a diagram, column by column. -/
lemma sum_cells_cols {M : Type*} [AddCommMonoid M] (h : μ.rowLen 0 ≤ n) (f : ℕ × ℕ → M) :
    ∑ c ∈ μ.cells, f c = ∑ j ∈ range n, ∑ i ∈ range (μ.colLen j), f (i, j) := by
  have h1 : μ.transpose.colLen 0 ≤ n := by rwa [YoungDiagram.colLen_transpose]
  have h2 := sum_cells_rows h1 fun c => f c.swap
  simp only [YoungDiagram.rowLen_transpose, Prod.swap_prod_mk] at h2
  rw [← h2]
  refine (sum_nbij' Prod.swap Prod.swap (fun c hc => ?_) (fun c hc => ?_) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl).symm
  · rw [YoungDiagram.mem_cells, YoungDiagram.mem_transpose] at hc
    exact (μ.mem_cells _).2 hc
  · rw [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_swap]
    exact (μ.mem_cells _).1 hc

/-! ### Frobenius coordinates -/

/-- The number of cells `(i, j)` with `j ≥ i` in row `i`. -/
def frobRow (ν : YoungDiagram) (i : ℕ) : ℕ := ν.rowLen i - i

/-- The number of cells `(i, j)` with `i > j` in column `j`. -/
def frobCol (ν : YoungDiagram) (j : ℕ) : ℕ := ν.colLen j - (j + 1)

/-- A sum over the cells, by the parts of the rows to the right of the diagonal (with the diagonal)
and the parts of the columns below the diagonal. -/
lemma sum_cells_frob {M : Type*} [AddCommMonoid M] (h : ν.card ≤ n) (f g : ℕ → M) :
    ∑ c ∈ ν.cells, (if c.1 ≤ c.2 then f (c.2 - c.1) else g (c.1 - c.2 - 1)) =
      ∑ i ∈ range n, ∑ t ∈ range (frobRow ν i), f t +
        ∑ j ∈ range n, ∑ t ∈ range (frobCol ν j), g t := by
  have h1 : ν.colLen 0 ≤ n := (colLen_le_card ν).trans h
  have h2 : ν.rowLen 0 ≤ n := by
    refine le_trans ?_ h
    rw [YoungDiagram.rowLen_eq_card]
    exact card_le_card (filter_subset _ _)
  have h3 : ∀ c : ℕ × ℕ, (if c.1 ≤ c.2 then f (c.2 - c.1) else g (c.1 - c.2 - 1)) =
      (if c.1 ≤ c.2 then f (c.2 - c.1) else 0) + if c.2 < c.1 then g (c.1 - c.2 - 1) else 0 :=
    fun c => by
      by_cases h4 : c.1 ≤ c.2
      · rw [ite_eq_left h4, ite_eq_left h4, ite_eq_right h4.not_gt, add_zero]
      · rw [ite_eq_right h4, ite_eq_right h4, ite_eq_left (not_le.1 h4), zero_add]
  have h4 : ∀ (a r : ℕ) (u : ℕ → M), ∑ j ∈ range r, (if a ≤ j then u (j - a) else 0) =
      ∑ t ∈ range (r - a), u t := fun a r u => by
    rw [← sum_filter, show (range r).filter (fun j => a ≤ j) = Ico a r by
      ext j; simp [and_comm], sum_Ico_eq_sum_range]
    exact sum_congr rfl fun t _ => by rw [Nat.add_sub_cancel_left]
  simp only [h3, sum_add_distrib]
  rw [sum_cells_rows h1, sum_cells_cols h2]
  congr 1
  · exact sum_congr rfl fun i _ => h4 i _ f
  · exact sum_congr rfl fun j _ => h4 (j + 1) _ g

lemma sum_frob (h : ν.card ≤ n) :
    ∑ i ∈ range n, frobRow ν i + ∑ j ∈ range n, frobCol ν j = ν.card := by
  have h1 := sum_cells_frob h (fun _ => 1) fun _ => 1
  simp only [sum_const, card_range, smul_eq_mul, mul_one, ite_self] at h1
  exact h1.symm

lemma frobRow_eq_zero (h : ν.card ≤ i) : frobRow ν i = 0 := by
  have h1 : ν.rowLen i ≤ ν.card := by
    rw [YoungDiagram.rowLen_eq_card]; exact card_le_card (filter_subset _ _)
  rw [frobRow]; omega

lemma frobCol_eq_zero (h : ν.card ≤ i) : frobCol ν i = 0 := by
  have h1 : ν.colLen i ≤ ν.card := by
    rw [YoungDiagram.colLen_eq_card]; exact card_le_card (filter_subset _ _)
  rw [frobCol]; omega

/-- The point of the Thoma simplex of a diagram `ν` with `n` cells:
`u_i = (ν_i - i + 1) / n` and `v_i = (ν'_i - i) / n` with the rows and columns counted from `1`,
as long as these numbers are positive, and `0` otherwise. -/
noncomputable def frobPoint (ν : YoungDiagram) : Thoma :=
  ⟨(fun i => (frobRow ν i : ℝ) / ν.card, fun j => (frobCol ν j : ℝ) / ν.card),
    fun i j h => by
      have h1 := ν.rowLen_anti _ _ h
      have h2 : frobRow ν j ≤ frobRow ν i := by rw [frobRow, frobRow]; omega
      change (frobRow ν j : ℝ) / ν.card ≤ (frobRow ν i : ℝ) / ν.card
      gcongr,
    fun i j h => by
      have h1 := ν.colLen_anti _ _ h
      have h2 : frobCol ν j ≤ frobCol ν i := by rw [frobCol, frobCol]; omega
      change (frobCol ν j : ℝ) / ν.card ≤ (frobCol ν i : ℝ) / ν.card
      gcongr,
    fun i => by positivity, fun i => by positivity, fun N => by
      have h1 := sum_frob (le_max_right N ν.card)
      have h2 : ∑ i ∈ range N, frobRow ν i + ∑ i ∈ range N, frobCol ν i ≤ ν.card := by
        rw [← h1]
        exact add_le_add (sum_le_sum_of_subset (range_subset_range.2 (le_max_left _ _)))
          (sum_le_sum_of_subset (range_subset_range.2 (le_max_left _ _)))
      rw [sum_add_distrib, ← sum_div, ← sum_div, ← add_div]
      refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      exact_mod_cast h2⟩

/-- The value of `p_{k+2}` at the point of a diagram, as a sum over the cells. -/
lemma thomaPow_frobPoint (hα : 0 < α) (ν : YoungDiagram) (k : ℕ) :
    thomaPow (1 / α) (frobPoint ν).1 (k + 1) * (α * ν.card) ^ (k + 2) =
      ∑ c ∈ ν.cells, if c.1 ≤ c.2 then
        α ^ (k + 2) * (((c.2 - c.1 : ℕ) + 1 : ℝ) ^ (k + 2) - ((c.2 - c.1 : ℕ) : ℝ) ^ (k + 2)) else
        α * (-1) ^ (k + 1) * (((c.1 - c.2 - 1 : ℕ) + 1 : ℝ) ^ (k + 2) -
          ((c.1 - c.2 - 1 : ℕ) : ℝ) ^ (k + 2)) := by
  have h1 : ∀ m : ℕ, ∑ t ∈ range m, (((t : ℝ) + 1) ^ (k + 2) - (t : ℝ) ^ (k + 2)) =
      (m : ℝ) ^ (k + 2) := fun m => by
    have h2 := sum_range_sub (fun t : ℕ => (t : ℝ) ^ (k + 2)) m
    simpa using h2
  rw [sum_cells_frob le_rfl (fun t => α ^ (k + 2) * (((t : ℝ) + 1) ^ (k + 2) - (t : ℝ) ^ (k + 2)))
    fun t => α * (-1) ^ (k + 1) * (((t : ℝ) + 1) ^ (k + 2) - (t : ℝ) ^ (k + 2))]
  simp only [← mul_sum, h1]
  rw [thomaPow, ite_eq_right (Nat.succ_ne_zero k), tsum_eq_sum (s := range ν.card) fun i hi => by
      change ((frobRow ν i : ℝ) / ν.card) ^ (k + 1 + 1) = 0
      rw [frobRow_eq_zero (not_lt.1 fun h => hi (mem_range.2 h))]; simp,
    tsum_eq_sum (s := range ν.card) fun i hi => by
      change ((frobCol ν i : ℝ) / ν.card) ^ (k + 1 + 1) = 0
      rw [frobCol_eq_zero (not_lt.1 fun h => hi (mem_range.2 h))]; simp]
  rcases Nat.eq_zero_or_pos ν.card with h | h
  · rw [h]; simp
  have h2 : (ν.card : ℝ) ≠ 0 := by positivity
  have h3 : (-(1 / α)) ^ (k + 1) * α ^ (k + 2) = α * (-1) ^ (k + 1) := by
    rw [neg_pow, pow_succ α (k + 1), one_div, inv_pow]
    field_simp
  rw [add_mul, mul_right_comm]
  simp only [frobPoint, div_pow, ← sum_div, mul_pow]
  rw [← h3]
  field_simp

/-! ### Comparison with the contents -/

/-- `m t^{m-1} ≤ (t + 1)^m - t^m ≤ m (t + 1)^{m-1}` for `t ≥ 0`. -/
lemma pow_sub_pow_bounds {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    (m + 1) * t ^ m ≤ (t + 1) ^ (m + 1) - t ^ (m + 1) ∧
      (t + 1) ^ (m + 1) - t ^ (m + 1) ≤ (m + 1) * (t + 1) ^ m := by
  have h := geom_sum₂_mul (t + 1) t (m + 1)
  rw [add_sub_cancel_left, mul_one] at h
  rw [← h]
  have h1 : ∀ i ∈ range (m + 1), t ^ m ≤ (t + 1) ^ i * t ^ (m + 1 - 1 - i) ∧
      (t + 1) ^ i * t ^ (m + 1 - 1 - i) ≤ (t + 1) ^ m := fun i hi => by
    have h2 := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have h3 : ∀ x : ℝ, x ^ m = x ^ i * x ^ (m + 1 - 1 - i) := fun x => by
      rw [← pow_add]; congr 1; omega
    rw [h3 t, h3 (t + 1)]
    exact ⟨by gcongr; linarith, by gcongr; linarith⟩
  constructor
  · have h2 := card_nsmul_le_sum (range (m + 1)) _ _ fun i hi => (h1 i hi).1
    simpa using h2
  · have h2 := sum_le_card_nsmul (range (m + 1)) _ _ fun i hi => (h1 i hi).2
    simpa using h2

lemma abs_pow_sub_diff_le {t M : ℝ} (ht : 0 ≤ t) (hM : t + 1 ≤ M) (k : ℕ) :
    |(k + 2) * t ^ (k + 1) - ((t + 1) ^ (k + 2) - t ^ (k + 2))| ≤ (k + 2) * ((k + 1) * M ^ k) ∧
      |(k + 2) * (t + 1) ^ (k + 1) - ((t + 1) ^ (k + 2) - t ^ (k + 2))| ≤
        (k + 2) * ((k + 1) * M ^ k) := by
  obtain ⟨h1, h2⟩ := pow_sub_pow_bounds ht (k + 1)
  obtain ⟨-, h3⟩ := pow_sub_pow_bounds ht k
  have h4 : (t + 1) ^ k ≤ M ^ k := by gcongr
  have h5 : (t + 1) ^ (k + 1) - t ^ (k + 1) ≤ (k + 1) * M ^ k := h3.trans (by gcongr)
  have h6 : ((k : ℝ) + 2) * ((t + 1) ^ (k + 1) - t ^ (k + 1)) ≤
      (k + 2) * ((k + 1) * M ^ k) := by gcongr
  push_cast at h1 h2
  rw [show (k : ℝ) + 1 + 1 = k + 2 by ring] at h1 h2
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith

lemma abs_pow_sub_pow_le_of_le {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) (k : ℕ) :
    |x ^ (k + 1) - y ^ (k + 1)| ≤ |x - y| * ((k + 1) * M ^ k) := by
  have h1 := abs_pow_sub_pow_le x y (k + 1)
  rw [Nat.add_sub_cancel, mul_assoc] at h1
  refine h1.trans ?_
  push_cast
  have h2 : max |x| |y| ≤ M := max_le hx hy
  have h3 : 0 ≤ max |x| |y| := (abs_nonneg x).trans (le_max_left _ _)
  gcongr

/-- The largest square on the diagonal has at most `|ν|` cells. -/
lemma sq_min_le (h : (n, k) ∈ ν) : (min n k + 1) * (min n k + 1) ≤ ν.card := by
  have h1 : range (min n k + 1) ×ˢ range (min n k + 1) ⊆ ν.cells := fun c hc => by
    rw [mem_product, mem_range, mem_range] at hc
    exact (ν.mem_cells _).2 (ν.up_left_mem (by omega) (by omega) h)
  have h2 := card_le_card h1
  rwa [card_product, card_range] at h2

/-- The value of a cell in `exists_trMoment_sub_le` and in `thomaPow_frobPoint`. -/
lemma exists_cell_le (hα : 0 < α) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (ν : YoungDiagram) (c : ℕ × ℕ),
    c ∈ ν → |α * (k + 2) * (α * c.2 - c.1) ^ (k + 1) - (if c.1 ≤ c.2 then
        α ^ (k + 2) * (((c.2 - c.1 : ℕ) + 1 : ℝ) ^ (k + 2) - ((c.2 - c.1 : ℕ) : ℝ) ^ (k + 2)) else
        α * (-1) ^ (k + 1) * (((c.1 - c.2 - 1 : ℕ) + 1 : ℝ) ^ (k + 2) -
          ((c.1 - c.2 - 1 : ℕ) : ℝ) ^ (k + 2)))| ≤
      C * ((ν.card : ℝ) ^ k * √ν.card) := by
  set K := α + 1 with hK
  have hK0 : 0 < K := by positivity
  set A : ℝ := α * (k + 2) * (K * ((k + 1) * K ^ k)) with hA
  set B : ℝ := (α ^ (k + 2) + α) * ((k + 2) * (k + 1)) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨A + B, by positivity, fun ν c hc => ?_⟩
  obtain ⟨i, j⟩ := c
  dsimp only
  set N : ℝ := (ν.card : ℝ) with hN
  have hi : i + 1 ≤ ν.card := by
    have h1 := YoungDiagram.mem_iff_lt_colLen.1 (ν.up_left_mem le_rfl (Nat.zero_le j) hc)
    exact h1.trans_le (colLen_le_card ν)
  have hj : j + 1 ≤ ν.card := by
    have h1 := YoungDiagram.mem_iff_lt_rowLen.1 hc
    rw [YoungDiagram.rowLen_eq_card] at h1
    exact h1.trans_le (card_le_card (filter_subset _ _))
  have hi' : (i : ℝ) + 1 ≤ N := by rw [hN]; exact_mod_cast hi
  have hj' : (j : ℝ) + 1 ≤ N := by rw [hN]; exact_mod_cast hj
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hN1 : 1 ≤ N := by linarith
  have hsq : ((min i j : ℕ) : ℝ) + 1 ≤ √N := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := sq_min_le hc
    rw [hN, pow_two]
    exact_mod_cast h1
  have hβ : |α - 1| ≤ K := by rw [abs_le]; constructor <;> linarith
  have hx : |α * (j : ℝ) - i| ≤ K * N := by
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg hα.le hj0]
  have key : ∀ (y s : ℝ), |y| ≤ K * N → |α * j - i - y| ≤ K * √N →
      s ≤ B * N ^ k → α * (k + 2) * |(α * j - i) ^ (k + 1) - y ^ (k + 1)| + s ≤
        (A + B) * (N ^ k * √N) := fun y s hy h1 h2 => by
    have h3 := abs_pow_sub_pow_le_of_le hx hy k
    have h4 : 1 ≤ √N := by linarith [Nat.cast_nonneg (α := ℝ) (min i j)]
    have h5 : |(α * j - i) ^ (k + 1) - y ^ (k + 1)| ≤
        K * √N * ((k + 1) * (K * N) ^ k) := h3.trans (by gcongr)
    have h6 : N ^ k ≤ N ^ k * √N := le_mul_of_one_le_right (by positivity) h4
    calc _ ≤ α * (k + 2) * (K * √N * ((k + 1) * (K * N) ^ k)) + B * (N ^ k * √N) :=
          add_le_add (by gcongr) (h2.trans (by gcongr))
      _ = _ := by rw [hA, mul_pow]; ring
  by_cases h : i ≤ j
  · rw [ite_eq_left h]
    rw [min_eq_left h] at hsq
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    push_cast at hj' hx key ⊢
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    obtain ⟨h1, -⟩ := abs_pow_sub_diff_le ht0 (by linarith : (t : ℝ) + 1 ≤ N) k
    refine le_trans ?_ (key (α * t) (α ^ (k + 2) * ((k + 2) * ((k + 1) * N ^ k))) ?_ ?_ ?_)
    · rw [show α * (k + 2) * (α * ((i : ℝ) + t) - i) ^ (k + 1) -
        α ^ (k + 2) * (((t : ℝ) + 1) ^ (k + 2) - (t : ℝ) ^ (k + 2)) =
          α * (k + 2) * ((α * ((i : ℝ) + t) - i) ^ (k + 1) - (α * t) ^ (k + 1)) +
            α ^ (k + 2) * ((k + 2) * (t : ℝ) ^ (k + 1) -
              (((t : ℝ) + 1) ^ (k + 2) - (t : ℝ) ^ (k + 2))) by rw [mul_pow]; ring]
      refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
      · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ α * ((k : ℝ) + 2))]
      · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ α ^ (k + 2))]
        gcongr
    · rw [abs_of_nonneg (by positivity)]
      nlinarith
    · rw [show α * ((i : ℝ) + t) - i - α * t = (α - 1) * i by ring, abs_mul, abs_of_nonneg hi0]
      gcongr
      linarith
    · rw [hB]
      have : 0 ≤ α * ((k + 2) * ((k + 1) * N ^ k)) := by positivity
      linarith
  · rw [ite_eq_right h]
    have h := not_le.1 h
    rw [min_eq_right h.le] at hsq
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show j + t + 1 - j - 1 = t by omega]
    push_cast at hi' hx key ⊢
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    obtain ⟨-, h1⟩ := abs_pow_sub_diff_le ht0 (by linarith : (t : ℝ) + 1 ≤ N) k
    refine le_trans ?_ (key (-(t + 1)) (α * ((k + 2) * ((k + 1) * N ^ k))) ?_ ?_ ?_)
    · rw [show α * (k + 2) * (α * (j : ℝ) - (j + t + 1)) ^ (k + 1) -
        α * (-1) ^ (k + 1) * (((t : ℝ) + 1) ^ (k + 2) - (t : ℝ) ^ (k + 2)) =
          α * (k + 2) * ((α * (j : ℝ) - (j + t + 1)) ^ (k + 1) - (-((t : ℝ) + 1)) ^ (k + 1)) +
            (α * (-1) ^ (k + 1)) * ((k + 2) * ((t : ℝ) + 1) ^ (k + 1) -
              (((t : ℝ) + 1) ^ (k + 2) - (t : ℝ) ^ (k + 2))) by rw [neg_pow ((t : ℝ) + 1)]; ring]
      refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
      · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ α * ((k : ℝ) + 2))]
      · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos hα]
        gcongr
    · rw [abs_neg, abs_of_nonneg (by positivity)]
      nlinarith
    · rw [show α * (j : ℝ) - (j + t + 1) - -((t : ℝ) + 1) = (α - 1) * j by ring, abs_mul,
        abs_of_nonneg hj0]
      gcongr
      linarith
    · rw [hB]
      have : 0 ≤ α ^ (k + 2) * ((k + 2) * ((k + 1) * N ^ k)) := by positivity
      linarith

/-- The difference of `h_{k+3}(ν) / (α |ν|)^{k+2}` and the value of `p_{k+2}` at the point of `ν`
tends to `0` for `|ν| → ∞`. -/
theorem tendsto_trMoment_sub_thomaPow (hα : 0 < α) (k : ℕ) :
    Tendsto (fun ν : YoungDiagram => trMoment α ν (k + 3) / (α * ν.card) ^ (k + 2) -
      thomaPow (1 / α) (frobPoint ν).1 (k + 1)) cardTop (𝓝 0) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_trMoment_sub_le hα k
  obtain ⟨C₂, hC₂, h2⟩ := exists_cell_le hα k
  have h3 : Tendsto (fun ν : YoungDiagram => (C₁ + C₂) / α ^ (k + 2) * (1 / √(ν.card : ℝ)))
      cardTop (𝓝 ((C₁ + C₂) / α ^ (k + 2) * 0)) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_card)))
  rw [mul_zero] at h3
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [eventually_card_ge 1] with ν hν
  set N : ℝ := (ν.card : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast hν
  have hN0 : 0 < N := by linarith
  have hs1 : 1 ≤ √N := Real.one_le_sqrt.2 hN1
  have hs2 : √N * √N = N := Real.mul_self_sqrt hN0.le
  have h4 := h1 ν
  have h5 : |∑ c ∈ ν.cells, α * (k + 2) * (α * c.2 - c.1) ^ (k + 1) -
      thomaPow (1 / α) (frobPoint ν).1 (k + 1) * (α * N) ^ (k + 2)| ≤
        C₂ * (N ^ k * √N) * N := by
    rw [thomaPow_frobPoint hα, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c hc => h2 ν c
      ((ν.mem_cells c).1 hc)).trans (le_of_eq ?_))
    rw [sum_const, nsmul_eq_mul, mul_comm]
  have h6 : |trMoment α ν (k + 3) - thomaPow (1 / α) (frobPoint ν).1 (k + 1) * (α * N) ^ (k + 2)| ≤
      (C₁ + C₂) * (N ^ (k + 1) * √N) := by
    refine (abs_sub_le _ _ _).trans ((add_le_add h4 h5).trans ?_)
    have h7 : N ^ (k + 1) ≤ N ^ (k + 1) * √N := le_mul_of_one_le_right (by positivity) hs1
    calc _ ≤ C₁ * (N ^ (k + 1) * √N) + C₂ * (N ^ k * √N) * N := by gcongr
      _ = _ := by ring
  have h7 : (0 : ℝ) < (α * N) ^ (k + 2) := by positivity
  rw [Real.norm_eq_abs, div_sub' h7.ne', abs_div, abs_of_pos h7, div_le_iff₀ h7,
    mul_comm _ (thomaPow _ _ _)]
  refine h6.trans (le_of_eq ?_)
  have h8 : √N ≠ 0 := by positivity
  have h9 : N ^ (k + 1) * √N = 1 / √N * N ^ (k + 2) := by
    rw [one_div, inv_mul_eq_div, eq_div_iff h8, mul_assoc, hs2, ← pow_succ]
  rw [h9, mul_pow]
  field_simp

end JackFunctions
