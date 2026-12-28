/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3, for Corollary 12.4: the exponential
of the lowering operator.

`expLow D r s t f = ∑_n t^n Δ^n f / n!` for `Δ = lowOp D r s`. The sum is finite, because `Δ` lowers
the degree. The file proves `e^{tΔ} e^{uΔ} = e^{(t+u)Δ}` (`expLow_expLow`) and a formula for
`e^Δ T e^{-Δ}` when the iterated commutators of `Δ` with `T` end (`pivForm_expLow_chain`).
-/
import JackFunctions.PivotForm

namespace JackFunctions

open Finset MvPolynomial GindikinRank

variable {D r s : ℝ} {μ ν : YoungDiagram}

/-! ### Finite double sums -/

lemma sum_antidiagonal_mul_add {M : Type*} [AddCommGroup M] [Module ℝ M] (a : ℕ → ℕ → M) (n : ℕ) :
    ∑ p ∈ antidiagonal n, (((p.2 : ℝ) + 1) • a p.1 (p.2 + 1) + ((p.1 : ℝ) + 1) • a (p.1 + 1) p.2) =
      ((n : ℝ) + 1) • ∑ p ∈ antidiagonal (n + 1), a p.1 p.2 := by
  have h1 : ∑ p ∈ antidiagonal (n + 1), (p.2 : ℝ) • a p.1 p.2 =
      ∑ p ∈ antidiagonal n, ((p.2 : ℝ) + 1) • a p.1 (p.2 + 1) := by
    rw [Finset.Nat.sum_antidiagonal_succ']; simp
  have h2 : ∑ p ∈ antidiagonal (n + 1), (p.1 : ℝ) • a p.1 p.2 =
      ∑ p ∈ antidiagonal n, ((p.1 : ℝ) + 1) • a (p.1 + 1) p.2 := by
    rw [Finset.Nat.sum_antidiagonal_succ]; simp
  rw [sum_add_distrib, ← h1, ← h2, ← sum_add_distrib, smul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← add_smul]
  congr 1
  have := mem_antidiagonal.1 hp
  rw [add_comm]; exact_mod_cast this

lemma sum_range_antidiagonal {M : Type*} [AddCommMonoid M] (a : ℕ → ℕ → M) (K L : ℕ)
    (h1 : ∀ i j, K ≤ i → a i j = 0) (h2 : ∀ i j, L ≤ j → a i j = 0) :
    ∑ n ∈ range (K + L), ∑ p ∈ antidiagonal n, a p.1 p.2 =
      ∑ i ∈ range K, ∑ j ∈ range L, a i j := by
  rw [← sum_product', ← sum_fiberwise_of_maps_to (s := range K ×ˢ range L) (t := range (K + L))
    (g := fun p => p.1 + p.2) fun p hp => by
      have := mem_product.1 hp
      have h3 := mem_range.1 this.1
      have h4 := mem_range.1 this.2
      exact mem_range.2 (by omega)]
  refine sum_congr rfl fun n _ => (sum_subset (fun p hp => ?_) fun p hp hp' => ?_).symm
  · exact mem_antidiagonal.2 (mem_filter.1 hp).2
  · rw [mem_filter, mem_product, mem_range, mem_range] at hp'
    by_cases h3 : K ≤ p.1
    · exact h1 _ _ h3
    · exact h2 _ _ (not_lt.1 fun h4 => hp' ⟨⟨not_le.1 h3, h4⟩, mem_antidiagonal.1 hp⟩)

/-! ### The exponential of `Δ` -/

/-- `Δ^n / n!`. -/
noncomputable def lowPow (D r s : ℝ) (n : ℕ) : Module.End ℝ SymF :=
  ((n.factorial : ℝ)⁻¹) • lowOp D r s ^ n

lemma lowPow_zero (D r s : ℝ) (f : SymF) : lowPow D r s 0 f = f := by simp [lowPow]

lemma lowOp_lowPow (D r s : ℝ) (n : ℕ) (f : SymF) :
    lowOp D r s (lowPow D r s n f) = ((n : ℝ) + 1) • lowPow D r s (n + 1) f := by
  have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [lowPow, lowPow, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, pow_succ',
    Module.End.mul_apply, smul_smul, Nat.factorial_succ]
  congr 1
  push_cast; field_simp

lemma lowPow_lowOp (D r s : ℝ) (n : ℕ) (f : SymF) :
    lowPow D r s n (lowOp D r s f) = lowOp D r s (lowPow D r s n f) := by
  rw [lowPow, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← Module.End.mul_apply,
    ← Module.End.mul_apply, (Commute.refl (lowOp D r s)).pow_left n]

lemma lowPow_lowPow (D r s : ℝ) (m n : ℕ) (f : SymF) : lowPow D r s m (lowPow D r s n f) =
    ((m + n).choose m : ℝ) • lowPow D r s (m + n) f := by
  rw [lowPow, lowPow, lowPow, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    map_smul, smul_smul, smul_smul, pow_add, Module.End.mul_apply]
  congr 1
  have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((m + n).factorial : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_add_choose]
  field_simp

lemma exists_lowPow_eq_zero (hD : 0 < D) (r s : ℝ) (f : SymF) :
    ∃ n, ∀ m, n ≤ m → lowPow D r s m f = 0 := by
  obtain ⟨n, hn⟩ := exists_lowOp_pow_eq_zero hD r s f
  exact ⟨n, fun m hm => by rw [lowPow, LinearMap.smul_apply, hn m hm, smul_zero]⟩

/-- `e^{tΔ} f = ∑_n t^n Δ^n f / n!`; the sum has finitely many terms. -/
noncomputable def expLow (D r s t : ℝ) (f : SymF) : SymF := ∑ᶠ n : ℕ, t ^ n • lowPow D r s n f

lemma expLow_eq {t : ℝ} {f : SymF} {N : ℕ} (h : ∀ m, N ≤ m → lowPow D r s m f = 0) :
    expLow D r s t f = ∑ n ∈ range N, t ^ n • lowPow D r s n f := by
  refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
  rw [coe_range, Set.mem_Iio]
  by_contra h1
  exact hn (by change t ^ n • lowPow D r s n f = 0; rw [h n (not_lt.1 h1), smul_zero])

/-- `e^{tΔ}` as a linear map. -/
noncomputable def expLowOp (hD : 0 < D) (r s t : ℝ) : SymF →ₗ[ℝ] SymF where
  toFun := expLow D r s t
  map_add' f g := by
    obtain ⟨n, hn⟩ := exists_lowPow_eq_zero hD r s f
    obtain ⟨m, hm⟩ := exists_lowPow_eq_zero hD r s g
    rw [expLow_eq (N := max n m) fun k hk => hn k ((le_max_left _ _).trans hk),
      expLow_eq (N := max n m) fun k hk => hm k ((le_max_right _ _).trans hk),
      expLow_eq (N := max n m) fun k hk => by
        rw [map_add, hn k ((le_max_left _ _).trans hk), hm k ((le_max_right _ _).trans hk),
          add_zero], ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [map_add, smul_add]
  map_smul' c f := by
    obtain ⟨n, hn⟩ := exists_lowPow_eq_zero hD r s f
    rw [RingHom.id_apply, expLow_eq hn,
      expLow_eq (N := n) fun k hk => by rw [map_smul, hn k hk, smul_zero], smul_sum]
    exact sum_congr rfl fun k _ => by rw [map_smul, smul_comm]

lemma expLowOp_apply (hD : 0 < D) (r s t : ℝ) (f : SymF) :
    expLowOp hD r s t f = expLow D r s t f := rfl

/-- `e^{tΔ} e^{uΔ} = e^{(t+u)Δ}`. -/
theorem expLow_expLow (hD : 0 < D) (r s t u : ℝ) (f : SymF) :
    expLow D r s t (expLow D r s u f) = expLow D r s (t + u) f := by
  obtain ⟨N, hN⟩ := exists_lowPow_eq_zero hD r s f
  have h0 : ∀ i j, N ≤ i + j → lowPow D r s i (lowPow D r s j f) = 0 := fun i j h => by
    rw [lowPow_lowPow, hN _ h, smul_zero]
  have h1 : ∀ n, ∑ p ∈ antidiagonal n,
      (t ^ p.1 * u ^ p.2) • lowPow D r s p.1 (lowPow D r s p.2 f) =
      (t + u) ^ n • lowPow D r s n f := fun n => by
    rw [(Commute.all t u).add_pow', sum_smul]
    refine sum_congr rfl fun p hp => ?_
    rw [lowPow_lowPow, mem_antidiagonal.1 hp, smul_smul, nsmul_eq_mul, mul_comm]
  rw [← expLowOp_apply hD, expLow_eq hN, map_sum,
    expLow_eq (N := N + N) fun m hm => hN m (by omega),
    ← sum_congr rfl fun n _ => h1 n, sum_range_antidiagonal
      (fun i j => (t ^ i * u ^ j) • lowPow D r s i (lowPow D r s j f)) N N
      (fun i j h => by rw [h0 i j (by omega), smul_zero])
      (fun i j h => by rw [h0 i j (by omega), smul_zero]), sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, expLowOp_apply, expLow_eq (N := N) fun m hm => h0 m j (by omega), smul_sum]
  exact sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]

lemma expLow_zero (hD : 0 < D) (r s : ℝ) (f : SymF) : expLow D r s 0 f = f := by
  obtain ⟨N, hN⟩ := exists_lowPow_eq_zero hD r s f
  rw [expLow_eq (N := N + 1) fun m hm => hN m (by omega), sum_range_succ']
  simp [lowPow_zero]

/-- `e^Δ e^{-Δ} = 1`. -/
lemma expLow_neg (hD : 0 < D) (r s : ℝ) (f : SymF) :
    expLow D r s 1 (expLow D r s (-1) f) = f := by
  rw [expLow_expLow hD, add_neg_cancel, expLow_zero hD]

lemma lowOp_one (hD : 0 < D) (r s : ℝ) : lowOp D r s 1 = 0 := by
  have h := lowOp_pow_eq_zero hD r s (n := 0) (m := 1) (f := 1) (isWeightedHomogeneous_one _ _)
    one_pos
  rwa [pow_one] at h

lemma expLow_one (hD : 0 < D) (r s t : ℝ) : expLow D r s t 1 = 1 := by
  rw [expLow_eq (N := 1) fun m hm => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [lowPow, LinearMap.smul_apply, pow_succ, Module.End.mul_apply, lowOp_one hD, map_zero,
      smul_zero]]
  simp [lowPow_zero]

/-! ### Conjugation with `e^Δ` -/

/-- If `[Δ, T_i] = (i + 1) T_{i+1}` and `T_5 = 0`, up to terms orthogonal to everything, then
`e^Δ T_0 = (T_0 + T_1 + T_2 + T_3 + T_4) e^Δ` up to such terms. -/
lemma pivForm_expLow_chain (hD : 0 < D) (r s : ℝ) (T : ℕ → Module.End ℝ SymF)
    (h1 : ∀ i h f, pivForm hD r s h (lowOp D r s (T i f)) =
      pivForm hD r s h (T i (lowOp D r s f)) + ((i : ℝ) + 1) * pivForm hD r s h (T (i + 1) f))
    (h2 : ∀ i h f, 5 ≤ i → pivForm hD r s h (T i f) = 0) (h f : SymF) :
    pivForm hD r s h (expLow D r s 1 (T 0 f)) =
      ∑ i ∈ range 5, pivForm hD r s h (T i (expLow D r s 1 f)) := by
  have h3 : ∀ n h, pivForm hD r s h (lowPow D r s n (T 0 f)) =
      ∑ p ∈ antidiagonal n, pivForm hD r s h (T p.1 (lowPow D r s p.2 f)) := fun n => by
    induction n with
    | zero => intro h; simp [lowPow_zero]
    | succ n ih =>
      intro h
      have h4 := ih (X 0 * h)
      simp only [pivForm_X_mul, h1, lowOp_lowPow, map_smul, smul_eq_mul] at h4
      have h5 := sum_antidiagonal_mul_add
        (fun i j => pivForm hD r s h (T i (lowPow D r s j f))) n
      simp only [smul_eq_mul] at h5
      rw [h5] at h4
      exact mul_left_cancel₀ (by positivity) h4
  obtain ⟨N, hN⟩ := exists_lowPow_eq_zero hD r s f
  obtain ⟨M, hM⟩ := exists_lowPow_eq_zero hD r s (T 0 f)
  have h4 : ∀ i j, N + M ≤ j → pivForm hD r s h (T i (lowPow D r s j f)) = 0 := fun i j hj => by
    rw [hN j (by omega), map_zero, map_zero]
  rw [expLow_eq (N := 5 + (N + M)) fun m hm => hM m (by omega), map_sum,
    sum_congr rfl fun n _ => by rw [one_pow, one_smul, h3 n h],
    sum_range_antidiagonal (fun i j => pivForm hD r s h (T i (lowPow D r s j f))) 5 (N + M)
      (fun i j hi => h2 i h _ hi) h4]
  refine sum_congr rfl fun i _ => ?_
  rw [expLow_eq (N := N + M) fun m hm => hN m (by omega), map_sum, map_sum]
  exact sum_congr rfl fun j _ => by rw [one_pow, one_smul]

end JackFunctions
