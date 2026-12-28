/-
"The Barnes--Gindikin Symbol at Fractional Rank", proof of Theorem 12.3: the moments of the weights
of a diagram for large diagrams.

Let `y_i` be the contents of the cells that can be added to a diagram `μ`, and `c_i` the weights of
`Spectrum.lean`, so `h_k = ∑ c_i y_i^k` is the eigenvalue of `[w^0] L^k w^0` on `P_μ`. This file
proves that `h_{k+3}(μ)` is `α (k + 2) ∑_{(i,j) ∈ μ} (α j - i)^{k+1}` up to an error of at most
`C |μ|^{k+1}`, with `C` independent of `μ` (`exists_trMoment_sub_le`). Both sides have order at most
`|μ|^{k+2}`.

The proof adds one cell at a time. The product formula for `∑ c_i / (z - y_i)` gives a recursion in
`k` for the change of `h_k` (`trMoment_addCell`), and the error terms are estimated by induction on
`k` (`exists_cellErr_le`).
-/
import JackFunctions.Harmonicity

namespace JackFunctions

open Finset MvPolynomial GindikinRank

variable {α : ℝ} {μ ν : YoungDiagram} {i k : ℕ}

/-- The moment `∑_i c_i y_i^k` of the weights of `μ` at the contents `y_i`. -/
noncomputable def trMoment (α : ℝ) (μ : YoungDiagram) (k : ℕ) : ℝ :=
  ∑ i ∈ range (μ.colLen 0 + 1), weight α μ i * yc α μ i ^ k

/-! ### The moments of the weights and the addition of a cell -/

/-- The poles of a rational function with simple poles are determined by its values. -/
lemma eq_zero_of_sum_div {T : Finset ℝ} {A : ℝ → ℝ} (S : Finset ℝ)
    (h : ∀ z ∉ S, ∑ t ∈ T, A t / (z - t) = 0) : ∀ t ∈ T, A t = 0 := by
  classical
  intro t ht
  set p : Polynomial ℝ := ∑ t ∈ T, Polynomial.C (A t) *
    ∏ u ∈ T.erase t, (Polynomial.X - Polynomial.C u) with hp
  have h1 : p = 0 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      (((S ∪ T).finite_toSet.infinite_compl).mono fun z hz => ?_)
    have hz1 : z ∉ S := fun h1 => hz (mem_coe.2 (mem_union_left _ h1))
    have hz2 : ∀ u ∈ T, z - u ≠ 0 := fun u hu h1 =>
      hz (mem_coe.2 (mem_union_right _ (sub_eq_zero.1 h1 ▸ hu)))
    change p.eval z = Polynomial.eval z 0
    rw [Polynomial.eval_zero, ← zero_mul (∏ u ∈ T, (z - u)), ← h z hz1, sum_mul, hp,
      Polynomial.eval_finsetSum]
    refine sum_congr rfl fun u hu => ?_
    rw [← mul_prod_erase _ _ hu, ← mul_assoc, div_mul_cancel₀ _ (hz2 u hu)]
    simp [Polynomial.eval_prod]
  have h2 := congrArg (Polynomial.eval t) h1
  rw [hp, Polynomial.eval_finsetSum, sum_eq_single_of_mem t ht fun u _ hut => by
    rw [Polynomial.eval_mul, Polynomial.eval_prod, prod_eq_zero (mem_erase.2 ⟨hut.symm, ht⟩)
      (by simp), mul_zero], Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C,
    Polynomial.eval_zero] at h2
  refine (mul_eq_zero.1 h2).resolve_right (prod_ne_zero_iff.2 fun u hu => ?_)
  simpa using sub_ne_zero.2 (ne_of_mem_erase hu).symm

/-- A rational function with simple poles that is zero has zero moments. -/
lemma sum_mul_pow_eq_zero {ι : Type*} {I : Finset ι} {a x : ι → ℝ} (S : Finset ℝ)
    (h : ∀ z ∉ S, ∑ i ∈ I, a i / (z - x i) = 0) (k : ℕ) : ∑ i ∈ I, a i * x i ^ k = 0 := by
  classical
  have hm : ∀ i ∈ I, x i ∈ I.image x := fun i hi => mem_image_of_mem x hi
  have h1 := eq_zero_of_sum_div (T := I.image x)
    (A := fun t => ∑ i ∈ I.filter fun i => x i = t, a i) S fun z hz => by
      rw [← h z hz, ← sum_fiberwise_of_maps_to hm]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_div]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_eq_zero fun t ht => ?_
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], ← sum_mul, h1 t ht, zero_mul]

lemma trMoment_zero (hα : 0 < α) (μ : YoungDiagram) : trMoment α μ 0 = 1 := by
  simp [trMoment, sum_weight hα]

lemma trMoment_one (hα : 0 < α) (μ : YoungDiagram) : trMoment α μ 1 = 0 := by
  simp [trMoment, sum_weight_mul_yc hα]

lemma genG_mul (hα : 0 < α) (μ : YoungDiagram) (y b : ℝ) {z : ℝ}
    (hz : z ∉ poles α μ (μ.colLen 0)) : genG α μ z * ((z - y) * (z - b)) =
      ∑ i ∈ range (μ.colLen 0 + 1), weight α μ i * ((yc α μ i - y) * (yc α μ i - b)) /
        (z - yc α μ i) + (z - y - b) := by
  have h1 : z - y - b = ∑ i ∈ range (μ.colLen 0 + 1),
      ((z - y - b) * weight α μ i + weight α μ i * yc α μ i) := by
    rw [sum_add_distrib, ← mul_sum, sum_weight hα, sum_weight_mul_yc hα, mul_one, add_zero]
  rw [h1, genG, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h2 := ne_of_notMem_poles hz (Nat.lt_succ_iff.1 (mem_range.1 hi))
  field_simp
  ring

/-- The moments of `μ` and of `μ` with one more cell of content `y`:
`h_{k+2}(μ') - (y + b) h_{k+1}(μ') + y b h_k(μ') - α h_k(μ')` is the same expression for `μ`
without the last term, with `b = y + α - 1`. -/
lemma trMoment_addCell (hα : 0 < α) (h : Addable μ i) (k : ℕ) :
    trMoment α μ (k + 2) - (yc α μ i + (yc α μ i + α - 1)) * trMoment α μ (k + 1) +
      yc α μ i * (yc α μ i + α - 1) * trMoment α μ k =
    trMoment α (addCell μ i) (k + 2) -
      (yc α μ i + (yc α μ i + α - 1)) * trMoment α (addCell μ i) (k + 1) +
        yc α μ i * (yc α μ i + α - 1) * trMoment α (addCell μ i) k -
          α * trMoment α (addCell μ i) k := by
  classical
  obtain ⟨S, hS⟩ := genG_addCell hα h
  set ν := addCell μ i with hν
  set y := yc α μ i
  set b := y + α - 1
  set I := (range (μ.colLen 0 + 1)).disjSum (range (ν.colLen 0 + 1))
  have h1 := sum_mul_pow_eq_zero (I := I)
    (a := Sum.elim (fun j => weight α μ j * ((yc α μ j - y) * (yc α μ j - b)))
      fun j => -(weight α ν j * ((yc α ν j - y) * (yc α ν j - b) - α)))
    (x := Sum.elim (yc α μ) (yc α ν))
    (S ∪ (poles α μ (μ.colLen 0) ∪ poles α ν (ν.colLen 0))) (fun z hz => by
      simp only [notMem_union] at hz
      have h2 := hS z hz.1
      rw [mul_sub (genG α ν z), genG_mul hα μ y b hz.2.1, genG_mul hα ν y b hz.2.2] at h2
      rw [sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have h3 : ∑ j ∈ range (ν.colLen 0 + 1),
          -(weight α ν j * ((yc α ν j - y) * (yc α ν j - b) - α)) / (z - yc α ν j) =
          -(∑ j ∈ range (ν.colLen 0 + 1), weight α ν j * ((yc α ν j - y) * (yc α ν j - b)) /
            (z - yc α ν j) - genG α ν z * α) := by
        rw [genG, sum_mul, ← sum_sub_distrib, ← sum_neg_distrib]
        exact sum_congr rfl fun j _ => by ring
      rw [h3]
      linear_combination h2) k
  rw [sum_disjSum] at h1
  simp only [Sum.elim_inl, Sum.elim_inr] at h1
  simp only [trMoment, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  rw [← sub_eq_zero, sub_eq_add_neg, ← sum_neg_distrib, ← h1]
  congr 1 <;> exact sum_congr rfl fun j _ => by ring

/-! ### Bounds in terms of the number of cells -/

lemma abs_yc_le (hα : 0 < α) (h : Addable μ i) :
    |yc α μ i| ≤ (α + 1) * ((addCell μ i).card : ℝ) := by
  have h1 : (i : ℝ) ≤ μ.card := by
    exact_mod_cast (Nat.lt_succ_iff.1 (mem_range.1 h.mem_range)).trans (colLen_le_card μ)
  have h2 : (μ.rowLen i : ℝ) ≤ μ.card := by
    rw [YoungDiagram.rowLen_eq_card]
    exact_mod_cast card_le_card (filter_subset _ _)
  have h3 : (0 : ℝ) ≤ μ.rowLen i := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  rw [card_addCell h, yc, abs_le]
  push_cast
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h2 hα.le, mul_nonneg hα.le h3]

/-- The change of `h_{k+2}` when a cell of content `y` is added, minus `α (k + 1) y^k`. -/
noncomputable def cellErr (α : ℝ) (μ : YoungDiagram) (i k : ℕ) : ℝ :=
  trMoment α (addCell μ i) (k + 2) - trMoment α μ (k + 2) - α * (k + 1) * yc α μ i ^ k

lemma cellErr_zero (hα : 0 < α) (h : Addable μ i) : cellErr α μ i 0 = 0 := by
  have h1 := trMoment_addCell hα h 0
  simp only [zero_add, trMoment_zero hα, trMoment_one hα] at h1
  rw [cellErr, zero_add, pow_zero, Nat.cast_zero]
  linear_combination -h1

lemma cellErr_one (hα : 0 < α) (h : Addable μ i) : cellErr α μ i 1 = α * (α - 1) := by
  have h1 := trMoment_addCell hα h 1
  have h2 := cellErr_zero hα h
  rw [cellErr] at h2
  simp only [Nat.cast_zero, zero_add, pow_zero, trMoment_one hα, Nat.reduceAdd] at h1 h2
  rw [cellErr, pow_one, Nat.cast_one]
  linear_combination -h1 + (yc α μ i + (yc α μ i + α - 1)) * h2

lemma cellErr_add_two (hα : 0 < α) (h : Addable μ i) (k : ℕ) : cellErr α μ i (k + 2) =
    2 * yc α μ i * cellErr α μ i (k + 1) - yc α μ i ^ 2 * cellErr α μ i k +
      (α - 1) * (cellErr α μ i (k + 1) + α * ((k + 1 : ℕ) + 1) * yc α μ i ^ (k + 1)) -
        yc α μ i * (α - 1) * (cellErr α μ i k + α * (k + 1) * yc α μ i ^ k) +
          α * trMoment α (addCell μ i) (k + 2) := by
  have h1 := trMoment_addCell hα h (k + 2)
  simp only [cellErr]
  rw [show k + 1 + 2 = k + 2 + 1 by ring]
  push_cast
  linear_combination -h1

/-- If the errors `cellErr` have order `|μ|^{k-1}`, then `h_{k+2}` has order `|μ|^{k+1}`. -/
lemma trMoment_le_of_cellErr (hα : 0 < α) {k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ μ i, Addable μ i →
      |cellErr α μ i k| * ((addCell μ i).card : ℝ) ≤ C * ((addCell μ i).card : ℝ) ^ k)
    (μ : YoungDiagram) :
    |trMoment α μ (k + 2)| ≤ (C + α * (k + 1) * (α + 1) ^ k) * (μ.card : ℝ) ^ (k + 1) := by
  induction hn : μ.card generalizing μ with
  | zero =>
    obtain rfl : μ = ⊥ := YoungDiagram.ext (card_eq_zero.1 hn)
    simp [trMoment, yc, YoungDiagram.colLen_eq_card, YoungDiagram.col, YoungDiagram.rowLen_eq_card,
      YoungDiagram.row]
  | succ n ih =>
    have h1 : μ ≠ ⊥ := fun h1 => by subst h1; simp [YoungDiagram.card] at hn
    obtain ⟨ν, i, hi, rfl⟩ := exists_eq_addCell h1
    have h2 := hn
    rw [card_addCell hi, Nat.add_right_cancel_iff] at h2
    have h3 := h ν i hi
    have h4 := abs_yc_le hα hi
    have h5 := ih ν h2
    rw [hn] at h3 h4
    set N : ℝ := ((n + 1 : ℕ) : ℝ) with hN
    have hN1 : 1 ≤ N := by rw [hN]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hnN : (n : ℝ) + 1 = N := by rw [hN]; push_cast; ring
    have h6 : |cellErr α ν i k| ≤ C * N ^ k :=
      (le_mul_of_one_le_right (abs_nonneg _) hN1).trans h3
    have h7 : |α * (k + 1) * yc α ν i ^ k| ≤ α * (k + 1) * ((α + 1) * N) ^ k := by
      rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ α * ((k : ℝ) + 1))]
      gcongr
    have h8 : trMoment α (addCell ν i) (k + 2) = trMoment α ν (k + 2) + (cellErr α ν i k +
        α * (k + 1) * yc α ν i ^ k) := by rw [cellErr]; ring
    set B := C + α * (k + 1) * (α + 1) ^ k with hB
    have hB0 : 0 ≤ B := by positivity
    have h9 : (n : ℝ) ^ (k + 1) + N ^ k ≤ N ^ (k + 1) := by
      have h10 : (n : ℝ) ^ k ≤ N ^ k := by gcongr; linarith
      have h11 := mul_le_mul_of_nonneg_right h10 (Nat.cast_nonneg (α := ℝ) n)
      have h12 : N ^ k * N = N ^ k * n + N ^ k := by rw [← hnN]; ring
      rw [pow_succ, pow_succ]
      linarith
    rw [h8]
    calc |trMoment α ν (k + 2) + (cellErr α ν i k + α * (k + 1) * yc α ν i ^ k)|
        ≤ |trMoment α ν (k + 2)| + (|cellErr α ν i k| + |α * (k + 1) * yc α ν i ^ k|) :=
          (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
      _ ≤ B * (n : ℝ) ^ (k + 1) + (C * N ^ k + α * (k + 1) * ((α + 1) * N) ^ k) := by gcongr
      _ = B * ((n : ℝ) ^ (k + 1) + N ^ k) := by rw [hB, mul_pow]; ring
      _ ≤ B * N ^ (k + 1) := by gcongr

lemma exists_cellErr_le (hα : 0 < α) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ μ i, Addable μ i →
    |cellErr α μ i k| * ((addCell μ i).card : ℝ) ≤ C * ((addCell μ i).card : ℝ) ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨0, le_rfl, fun μ i h => by rw [cellErr_zero hα h]; simp⟩
  | one => exact ⟨|α * (α - 1)|, abs_nonneg _, fun μ i h => by rw [cellErr_one hα h, pow_one]⟩
  | more k ih1 ih2 =>
    obtain ⟨C₁, hC₁, h1⟩ := ih1
    obtain ⟨C₂, hC₂, h2⟩ := ih2
    have h3 := trMoment_le_of_cellErr hα hC₁ h1
    set K := α + 1 with hK
    have hK0 : 0 < K := by positivity
    set B := C₁ + α * (k + 1) * K ^ k with hB
    set B' := C₂ + α * ((k + 1 : ℕ) + 1) * K ^ (k + 1) with hB'
    have hB0 : 0 ≤ B := by positivity
    have hB'0 : 0 ≤ B' := by positivity
    refine ⟨2 * K * C₂ + K ^ 2 * C₁ + K * B' + K * K * B + α * B, by positivity,
      fun μ i hi => ?_⟩
    have h4 := h1 μ i hi
    have h5 := h2 μ i hi
    have h6 := h3 (addCell μ i)
    have h7 := abs_yc_le hα hi
    set N : ℝ := ((addCell μ i).card : ℝ) with hN
    have hN1 : 1 ≤ N := by
      rw [hN, card_addCell hi]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) μ.card]
    set y := yc α μ i with hy
    have hβ : |α - 1| ≤ K := by rw [abs_le]; constructor <;> linarith
    have h8 : |cellErr α μ i k + α * (k + 1) * y ^ k| ≤ B * N ^ k := by
      have h9 : |α * (k + 1) * y ^ k| ≤ α * (k + 1) * (K * N) ^ k := by
        rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ α * ((k : ℝ) + 1))]
        gcongr
      calc _ ≤ |cellErr α μ i k| + |α * (k + 1) * y ^ k| := abs_add_le _ _
        _ ≤ C₁ * N ^ k + α * (k + 1) * (K * N) ^ k :=
          add_le_add ((le_mul_of_one_le_right (abs_nonneg _) hN1).trans h4) h9
        _ = B * N ^ k := by rw [hB, mul_pow]; ring
    have h9 : |cellErr α μ i (k + 1) + α * ((k + 1 : ℕ) + 1) * y ^ (k + 1)| ≤
        B' * N ^ (k + 1) := by
      have h9 : |α * ((k + 1 : ℕ) + 1) * y ^ (k + 1)| ≤
          α * ((k + 1 : ℕ) + 1) * (K * N) ^ (k + 1) := by
        rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ α * (((k + 1 : ℕ) : ℝ) + 1))]
        gcongr
      calc _ ≤ |cellErr α μ i (k + 1)| + |α * ((k + 1 : ℕ) + 1) * y ^ (k + 1)| := abs_add_le _ _
        _ ≤ C₂ * N ^ (k + 1) + α * ((k + 1 : ℕ) + 1) * (K * N) ^ (k + 1) :=
          add_le_add ((le_mul_of_one_le_right (abs_nonneg _) hN1).trans h5) h9
        _ = B' * N ^ (k + 1) := by rw [hB', mul_pow]; ring
    have e1 : |2 * y * cellErr α μ i (k + 1)| * N ≤ 2 * K * C₂ * N ^ (k + 2) := by
      rw [abs_mul, abs_mul, abs_two, mul_assoc]
      calc 2 * |y| * (|cellErr α μ i (k + 1)| * N) ≤ 2 * (K * N) * (C₂ * N ^ (k + 1)) := by gcongr
        _ = _ := by ring
    have e2 : |y ^ 2 * cellErr α μ i k| * N ≤ K ^ 2 * C₁ * N ^ (k + 2) := by
      rw [abs_mul, abs_pow, mul_assoc]
      calc |y| ^ 2 * (|cellErr α μ i k| * N) ≤ (K * N) ^ 2 * (C₁ * N ^ k) := by gcongr
        _ = _ := by ring
    have e3 : |(α - 1) * (cellErr α μ i (k + 1) + α * ((k + 1 : ℕ) + 1) * y ^ (k + 1))| * N ≤
        K * B' * N ^ (k + 2) := by
      rw [abs_mul]
      calc _ ≤ K * (B' * N ^ (k + 1)) * N := by gcongr
        _ = _ := by ring
    have e4 : |y * (α - 1) * (cellErr α μ i k + α * (k + 1) * y ^ k)| * N ≤
        K * K * B * N ^ (k + 2) := by
      rw [abs_mul, abs_mul]
      calc _ ≤ K * N * K * (B * N ^ k) * N := by gcongr
        _ = _ := by ring
    have e5 : |α * trMoment α (addCell μ i) (k + 2)| * N ≤ α * B * N ^ (k + 2) := by
      rw [abs_mul, abs_of_pos hα]
      calc _ ≤ α * (B * N ^ (k + 1)) * N := by gcongr
        _ = _ := by ring
    rw [cellErr_add_two hα hi, ← hy]
    generalize 2 * y * cellErr α μ i (k + 1) = a₁ at e1 ⊢
    generalize y ^ 2 * cellErr α μ i k = a₂ at e2 ⊢
    generalize (α - 1) * (cellErr α μ i (k + 1) + α * ((k + 1 : ℕ) + 1) * y ^ (k + 1)) = a₃
      at e3 ⊢
    generalize y * (α - 1) * (cellErr α μ i k + α * (k + 1) * y ^ k) = a₄ at e4 ⊢
    generalize α * trMoment α (addCell μ i) (k + 2) = a₅ at e5 ⊢
    have e6 : |a₁ - a₂ + a₃ - a₄ + a₅| ≤ |a₁| + |a₂| + |a₃| + |a₄| + |a₅| := by
      refine (abs_add_le _ _).trans (add_le_add_left ((abs_sub _ _).trans
        (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)) _)) _)
    calc _ ≤ (|a₁| + |a₂| + |a₃| + |a₄| + |a₅|) * N := by gcongr
      _ ≤ _ := by linarith

/-- The moment `h_{k+3}` of the weights of `μ` is `α (k + 2)` times the power sum of the contents
of the cells of `μ`, up to an error of order `|μ|^{k+1}`. -/
theorem exists_trMoment_sub_le (hα : 0 < α) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ μ : YoungDiagram,
    |trMoment α μ (k + 3) - ∑ c ∈ μ.cells, α * (k + 2) * (α * c.2 - c.1) ^ (k + 1)| ≤
      C * (μ.card : ℝ) ^ (k + 1) := by
  obtain ⟨C, hC, h⟩ := exists_cellErr_le hα (k + 1)
  refine ⟨C, hC, fun μ => ?_⟩
  induction hn : μ.card generalizing μ with
  | zero =>
    obtain rfl : μ = ⊥ := YoungDiagram.ext (card_eq_zero.1 hn)
    simp [trMoment, yc, YoungDiagram.colLen_eq_card, YoungDiagram.col, YoungDiagram.rowLen_eq_card,
      YoungDiagram.row]
  | succ n ih =>
    have h1 : μ ≠ ⊥ := fun h1 => by subst h1; simp [YoungDiagram.card] at hn
    obtain ⟨ν, i, hi, rfl⟩ := exists_eq_addCell h1
    have h2 := hn
    rw [card_addCell hi, Nat.add_right_cancel_iff] at h2
    have h3 := h ν i hi
    have h5 := ih ν h2
    rw [hn] at h3
    set N : ℝ := ((n + 1 : ℕ) : ℝ) with hN
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnN : (n : ℝ) + 1 = N := by rw [hN]; push_cast; ring
    have hN1 : 1 ≤ N := by linarith
    have h6 : |cellErr α ν i (k + 1)| ≤ C * N ^ k := by
      rw [pow_succ, ← mul_assoc] at h3
      exact le_of_mul_le_mul_right h3 (by linarith)
    rw [cells_addCell hi, sum_insert (newCell_notMem ν i)]
    have h7 : trMoment α (addCell ν i) (k + 3) - (α * (k + 2) * (α * (ν.rowLen i : ℝ) - i) ^ (k + 1)
        + ∑ c ∈ ν.cells, α * (k + 2) * (α * c.2 - c.1) ^ (k + 1)) =
        (trMoment α ν (k + 3) - ∑ c ∈ ν.cells, α * (k + 2) * (α * c.2 - c.1) ^ (k + 1)) +
          cellErr α ν i (k + 1) := by
      rw [cellErr, yc, show k + 1 + 2 = k + 3 by ring]; push_cast; ring
    rw [h7]
    calc _ ≤ C * (n : ℝ) ^ (k + 1) + C * N ^ k := (abs_add_le _ _).trans (add_le_add h5 h6)
      _ = C * ((n : ℝ) ^ (k + 1) + N ^ k) := by ring
      _ ≤ C * N ^ (k + 1) := by
        have h10 : (n : ℝ) ^ k ≤ N ^ k := by gcongr; linarith
        gcongr
        rw [pow_succ, pow_succ, ← hnN] at *
        nlinarith

/-! ### Sums over the cells -/

/-- A sum over the cells of a diagram, row by row. -/
lemma sum_cells_rows {M : Type*} [AddCommMonoid M] {n : ℕ} (h : μ.colLen 0 ≤ n) (f : ℕ × ℕ → M) :
    ∑ c ∈ μ.cells, f c = ∑ i ∈ range n, ∑ j ∈ range (μ.rowLen i), f (i, j) := by
  have h1 : ∀ c ∈ μ.cells, c.1 ∈ range n := fun c hc => by
    have h2 : (c.1, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le c.2) ((μ.mem_cells c).1 hc)
    exact mem_range.2 ((YoungDiagram.mem_iff_lt_colLen.1 h2).trans_le h)
  rw [← sum_fiberwise_of_maps_to h1]
  refine sum_congr rfl fun i _ => ?_
  have h2 : μ.cells.filter (fun c => c.1 = i) = μ.row i := rfl
  rw [h2, YoungDiagram.row_eq_prod, sum_product, sum_singleton]

end JackFunctions
