/-
"The Barnes--Gindikin Symbol at Fractional Rank", Propositions 7.7 and 7.8: the expansion at
`z = 0` of the generating function `z²e^{-βz}/((1 - e^{-z})(1 - e^{-hz}))`, with an estimate of the
remainder on sectors `Re z ≥ σ|z|` that is uniform for bounded `β`.

The coefficients come from `z/(1 - e^{-z}) = ∑ B_j(1) z^j/j!`, as identities of formal power series.
The estimates near `z = 0` follow from the formal identities (`expand_mul`), and those for `|z|`
away from `0` are direct.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.BernoulliPolynomials

namespace GindikinRank

open Finset Complex

/-- If `F` and `G` are given by finite expansions in `z` up to `O(|z|^N)`, then so is `FG`, with the
coefficients of the product of power series. -/
lemma expand_mul {N : ℕ} {f g : ℕ → ℂ} {z F G : ℂ} {M₁ M₂ C₁ C₂ : ℝ} (hz : ‖z‖ ≤ 1)
    (hf : ∀ i, i < N → ‖f i‖ ≤ C₁) (hg : ∀ i, i < N → ‖g i‖ ≤ C₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hF : ‖F - ∑ i ∈ range N, f i * z ^ i‖ ≤ M₁ * ‖z‖ ^ N)
    (hG : ‖G - ∑ i ∈ range N, g i * z ^ i‖ ≤ M₂ * ‖z‖ ^ N) :
    ‖F * G - ∑ m ∈ range N, (∑ p ∈ antidiagonal m, f p.1 * g p.2) * z ^ m‖ ≤
      (M₁ * (N * C₂ + M₂) + N * C₁ * M₂ + N * N * (C₁ * C₂)) * ‖z‖ ^ N := by
  set P := ∑ i ∈ range N, f i * z ^ i with hP
  set Q := ∑ i ∈ range N, g i * z ^ i with hQ
  have hz0 := norm_nonneg z
  have hzN : ‖z‖ ^ N ≤ 1 := pow_le_one₀ hz0 hz
  have h1 : ∀ {k : ℕ → ℂ} {C : ℝ}, 0 ≤ C → (∀ i, i < N → ‖k i‖ ≤ C) →
      ‖∑ i ∈ range N, k i * z ^ i‖ ≤ N * C := fun {k C} hC hk => by
    refine (norm_sum_le_of_le _ (n := fun _ => C) fun i hi => ?_).trans (by simp)
    rw [norm_mul, norm_pow]
    exact (mul_le_mul (hk i (mem_range.1 hi)) (pow_le_one₀ hz0 hz) (by positivity) hC).trans
      (le_of_eq (mul_one C))
  have h2 : ‖G‖ ≤ N * C₂ + M₂ := by
    have : G = Q + (G - Q) := by ring
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add (h1 hC₂ hg) (hG.trans ?_))
    exact mul_le_of_le_one_right hM₂ hzN
  -- the product of the two polynomials
  have h3 : ‖P * Q - ∑ m ∈ range N, (∑ p ∈ antidiagonal m, f p.1 * g p.2) * z ^ m‖ ≤
      N * N * (C₁ * C₂) * ‖z‖ ^ N := by
    have h4 : ∑ m ∈ range N, (∑ p ∈ antidiagonal m, f p.1 * g p.2) * z ^ m =
        ∑ p ∈ (range N ×ˢ range N).filter (fun p => p.1 + p.2 < N),
          f p.1 * z ^ p.1 * (g p.2 * z ^ p.2) := by
      rw [← sum_fiberwise_of_maps_to (s := (range N ×ˢ range N).filter (fun p => p.1 + p.2 < N))
        (t := range N) (g := fun p => p.1 + p.2) (fun p hp => mem_range.2 (mem_filter.1 hp).2)]
      refine sum_congr rfl fun m hm => ?_
      rw [sum_mul]
      refine sum_congr ?_ fun p hp => ?_
      · ext p
        simp only [mem_antidiagonal, mem_filter, mem_product, mem_range] at hm ⊢
        omega
      · rw [← (mem_filter.1 hp).2, pow_add]; ring
    have h5 : P * Q = ∑ p ∈ range N ×ˢ range N, f p.1 * z ^ p.1 * (g p.2 * z ^ p.2) := by
      rw [hP, hQ, sum_mul_sum, sum_product]
    rw [h5, h4, ← sum_filter_add_sum_filter_not (range N ×ˢ range N) (fun p => p.1 + p.2 < N),
      add_sub_cancel_left]
    refine (norm_sum_le_of_le _ (n := fun _ => C₁ * C₂ * ‖z‖ ^ N) fun p hp => ?_).trans ?_
    · simp only [mem_filter, mem_product, mem_range, not_lt] at hp
      have h6 : ‖f p.1 * z ^ p.1 * (g p.2 * z ^ p.2)‖ =
          ‖f p.1‖ * ‖g p.2‖ * ‖z‖ ^ (p.1 + p.2) := by
        rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, pow_add]; ring
      rw [h6]
      exact mul_le_mul (mul_le_mul (hf _ hp.1.1) (hg _ hp.1.2) (norm_nonneg _) hC₁)
        (pow_le_pow_of_le_one hz0 hz hp.2) (by positivity) (by positivity)
    · rw [sum_const, nsmul_eq_mul, mul_assoc]
      have h7 : (((range N ×ˢ range N).filter fun p => ¬ p.1 + p.2 < N).card : ℝ) ≤ N * N := by
        have := card_filter_le (range N ×ˢ range N) (fun p => ¬ p.1 + p.2 < N)
        rw [card_product, card_range] at this
        exact_mod_cast this
      have h8 : 0 ≤ C₁ * C₂ * ‖z‖ ^ N := by positivity
      nlinarith
  have h6 : F * G - ∑ m ∈ range N, (∑ p ∈ antidiagonal m, f p.1 * g p.2) * z ^ m =
      (F - P) * G + P * (G - Q) +
        (P * Q - ∑ m ∈ range N, (∑ p ∈ antidiagonal m, f p.1 * g p.2) * z ^ m) := by ring
  rw [h6]
  refine (norm_add_le _ _).trans ?_
  have h7 : ‖(F - P) * G + P * (G - Q)‖ ≤
      M₁ * ‖z‖ ^ N * (N * C₂ + M₂) + N * C₁ * (M₂ * ‖z‖ ^ N) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul hF h2 (norm_nonneg _) (by positivity)
    · rw [norm_mul]
      exact mul_le_mul (h1 hC₁ hf) hG (norm_nonneg _) (by positivity)
  refine (add_le_add h7 h3).trans (le_of_eq (by ring))

/-- The coefficient `B_j(1)/j!` of `z/(1 - e^{-z})`. -/
noncomputable def bern (j : ℕ) : ℂ := ((bernoulli' j / j.factorial : ℚ) : ℂ)

/-- The formal identity `(∑ B_j(1) z^j/j!)(1 - e^{-z}) = z`. -/
lemma bern_mul (m : ℕ) : ∑ p ∈ antidiagonal m, bern p.1 *
    (if p.2 = 0 then 0 else -((-1) ^ p.2 / (p.2.factorial : ℂ))) = if m = 1 then 1 else 0 := by
  have h1 := bernoulli'PowerSeries_mul_exp_sub_one ℂ
  have h2 : PowerSeries.exp ℂ * PowerSeries.evalNegHom (PowerSeries.exp ℂ) = 1 :=
    PowerSeries.exp_mul_exp_neg_eq_one
  have h3 : bernoulli'PowerSeries ℂ * (1 - PowerSeries.evalNegHom (PowerSeries.exp ℂ)) =
      PowerSeries.X := by
    calc bernoulli'PowerSeries ℂ * (1 - PowerSeries.evalNegHom (PowerSeries.exp ℂ))
        = bernoulli'PowerSeries ℂ * (PowerSeries.exp ℂ - 1) *
          PowerSeries.evalNegHom (PowerSeries.exp ℂ) := by
          linear_combination -(bernoulli'PowerSeries ℂ) * h2
      _ = _ := by rw [h1]; linear_combination PowerSeries.X * h2
  have h4 := congrArg (PowerSeries.coeff m) h3
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_X] at h4
  rw [← h4]
  refine sum_congr rfl fun p _ => ?_
  congr 1
  · simp [bern, bernoulli'PowerSeries]
  · rw [map_sub, PowerSeries.coeff_one, PowerSeries.evalNegHom, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp]
    split_ifs with h5
    · simp [h5]
    · simp [div_eq_mul_inv]

lemma exists_coeff_bound (f : ℕ → ℂ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, i < N → ‖f i‖ ≤ C :=
  ⟨∑ i ∈ range N, ‖f i‖, sum_nonneg fun _ _ => norm_nonneg _, fun _ hi =>
    single_le_sum (f := fun i => ‖f i‖) (fun _ _ => norm_nonneg _) (mem_range.2 hi)⟩

/-- The expansion of `e^{-βz}` with remainder. -/
lemma expand_exp (β z : ℂ) (N : ℕ) :
    ‖exp (-(β * z)) - ∑ i ∈ range N, (-β) ^ i / i.factorial * z ^ i‖ ≤
      (‖β‖ * ‖z‖) ^ N * Real.exp (‖β‖ * ‖z‖) := by
  have h1 := norm_exp_sub_sum_le_norm_mul_exp (-(β * z)) N
  rw [norm_neg, norm_mul] at h1
  convert h1 using 4
  rw [neg_mul_eq_neg_mul, mul_pow]; ring

/-- The expansion of `z/(1 - e^{-z})` near `z = 0`. -/
lemma expand_phi (N : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 2 →
    ‖z / (1 - exp (-z)) - ∑ j ∈ range N, bern j * z ^ j‖ ≤ M * ‖z‖ ^ N := by
  set g : ℕ → ℂ := fun i => if i = 0 then 0 else -((-1) ^ i / (i.factorial : ℂ)) with hg
  obtain ⟨C₁, hC₁, h1⟩ := exists_coeff_bound bern (N + 2)
  obtain ⟨C₂, hC₂, h2⟩ := exists_coeff_bound g (N + 2)
  set C := (0 * (((N + 2 : ℕ) : ℝ) * C₂ + Real.exp 1) + ((N + 2 : ℕ) : ℝ) * C₁ * Real.exp 1 +
    ((N + 2 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) * (C₁ * C₂)) with hC
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  refine ⟨2 * C + 2 * C₁, by positivity, fun z hz0 hz => ?_⟩
  have hz' : ‖z‖ ≤ 1 := by linarith
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  -- the denominator
  have hG : ‖z‖ / 2 ≤ ‖1 - exp (-z)‖ := by
    have h3 := norm_exp_sub_one_sub_id_le (x := -z) (by rwa [norm_neg])
    rw [norm_neg] at h3
    have h4 : 1 - exp (-z) = z - (exp (-z) - 1 - -z) := by ring
    rw [h4]
    have h5 := norm_sub_norm_le z (exp (-z) - 1 - -z)
    nlinarith
  have hG0 : 1 - exp (-z) ≠ 0 := norm_pos_iff.1 (by linarith)
  have h3 : ‖(1 - exp (-z)) - ∑ i ∈ range (N + 2), g i * z ^ i‖ ≤ Real.exp 1 * ‖z‖ ^ (N + 2) := by
    have h4 := expand_exp 1 z (N + 2)
    have h5 : ∑ i ∈ range (N + 2), g i * z ^ i =
        1 - ∑ i ∈ range (N + 2), (-1) ^ i / (i.factorial : ℂ) * z ^ i := by
      rw [sum_range_succ', sum_range_succ' (fun i => (-1) ^ i / (i.factorial : ℂ) * z ^ i)]
      simp [hg, sum_neg_distrib]
    rw [h5]
    rw [one_mul, norm_one, one_mul] at h4
    have h6 : (1 - exp (-z)) - (1 - ∑ i ∈ range (N + 2), (-1) ^ i / (i.factorial : ℂ) * z ^ i) =
        -(exp (-z) - ∑ i ∈ range (N + 2), (-1) ^ i / (i.factorial : ℂ) * z ^ i) := by ring
    rw [h6, norm_neg, mul_comm]
    exact h4.trans (by gcongr)
  have h4 := expand_mul (F := ∑ i ∈ range (N + 2), bern i * z ^ i) hz' h1 h2 hC₁ hC₂ le_rfl
    (Real.exp_pos 1).le (by simp) h3
  rw [← hC] at h4
  have h5 : ∑ m ∈ range (N + 2), (∑ p ∈ antidiagonal m, bern p.1 * g p.2) * z ^ m = z := by
    rw [sum_congr rfl fun m _ => by rw [hg, bern_mul m]]
    rw [sum_eq_single 1 (fun b _ hb => by simp [hb]) (fun h => absurd (mem_range.2 (by omega)) h)]
    simp
  rw [h5] at h4
  have h6 : ‖z / (1 - exp (-z)) - ∑ i ∈ range (N + 2), bern i * z ^ i‖ ≤ 2 * C * ‖z‖ ^ N := by
    have h7 : z / (1 - exp (-z)) - ∑ i ∈ range (N + 2), bern i * z ^ i =
        -(((∑ i ∈ range (N + 2), bern i * z ^ i) * (1 - exp (-z)) - z) / (1 - exp (-z))) := by
      field_simp; ring
    rw [h7, norm_neg, norm_div, div_le_iff₀ (norm_pos_iff.2 hG0)]
    refine h4.trans ?_
    calc C * ‖z‖ ^ (N + 2) = 2 * C * ‖z‖ ^ N * (‖z‖ * (‖z‖ / 2)) := by ring
      _ ≤ 2 * C * ‖z‖ ^ N * (1 * ‖1 - exp (-z)‖) := by gcongr
      _ = _ := by ring
  have h7 : z / (1 - exp (-z)) - ∑ j ∈ range N, bern j * z ^ j =
      (z / (1 - exp (-z)) - ∑ i ∈ range (N + 2), bern i * z ^ i) +
        (bern N * z ^ N + bern (N + 1) * z ^ (N + 1)) := by
    rw [sum_range_succ, sum_range_succ]; ring
  rw [h7]
  refine (norm_add_le _ _).trans ?_
  have h8 : ‖bern N * z ^ N + bern (N + 1) * z ^ (N + 1)‖ ≤ 2 * C₁ * ‖z‖ ^ N := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have h9 : ‖z‖ ^ (N + 1) ≤ ‖z‖ ^ N := pow_le_pow_of_le_one hn.le hz' (by omega)
    calc ‖bern N‖ * ‖z‖ ^ N + ‖bern (N + 1)‖ * ‖z‖ ^ (N + 1)
        ≤ C₁ * ‖z‖ ^ N + C₁ * ‖z‖ ^ N := by
          gcongr
          · exact h1 N (by omega)
          · exact h1 (N + 1) (by omega)
      _ = _ := by ring
  linarith

/-- `z/(1 - e^{-z})`. -/
noncomputable def phiFun (z : ℂ) : ℂ := z / (1 - exp (-z))

/-- The generating function `z² e^{-βz}/((1 - e^{-z})(1 - e^{-hz}))`. -/
noncomputable def genE (h : ℝ) (β z : ℂ) : ℂ :=
  (h : ℂ)⁻¹ * (phiFun z * phiFun (h * z) * exp (-(β * z)))

/-- The coefficients of `z/(1 - e^{-z}) · hz/(1 - e^{-hz})`. -/
noncomputable def coeffA (h : ℝ) (m : ℕ) : ℂ :=
  ∑ p ∈ antidiagonal m, bern p.1 * (bern p.2 * (h : ℂ) ^ p.2)

/-- The coefficients of `genE h β`. -/
noncomputable def coeffE (h : ℝ) (β : ℂ) (m : ℕ) : ℂ :=
  (h : ℂ)⁻¹ * ∑ p ∈ antidiagonal m, coeffA h p.1 * ((-β) ^ p.2 / p.2.factorial)

lemma one_sub_exp_ne_zero {z : ℂ} (hz : 0 < z.re) : 1 - exp (-z) ≠ 0 := by
  intro h1
  have h2 : ‖exp (-z)‖ = 1 := by rw [← sub_eq_zero.1 h1, norm_one]
  rw [norm_exp, neg_re, Real.exp_eq_one_iff] at h2
  linarith

lemma norm_phiFun_le {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hz : δ ≤ z.re) :
    ‖phiFun z‖ ≤ ‖z‖ / (1 - Real.exp (-δ)) := by
  have h1 : 0 < 1 - Real.exp (-δ) := by
    have : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  rw [phiFun, norm_div]
  refine div_le_div_of_nonneg_left (norm_nonneg z) h1 ?_
  have h2 := norm_sub_norm_le 1 (exp (-z))
  rw [norm_one, norm_exp, neg_re] at h2
  have h3 : Real.exp (-z.re) ≤ Real.exp (-δ) := Real.exp_le_exp.2 (by linarith)
  linarith

lemma differentiableOn_phiFun : DifferentiableOn ℂ phiFun {z | 0 < z.re} := fun z hz =>
  (DifferentiableAt.fun_div (c := fun z : ℂ => z) (d := fun z : ℂ => 1 - exp (-z)) (by fun_prop)
    (by fun_prop) (one_sub_exp_ne_zero hz)).differentiableWithinAt

lemma norm_pow_div_factorial_le {β : ℂ} {B : ℝ} (hβ : ‖β‖ ≤ B) (i : ℕ) :
    ‖(-β) ^ i / (i.factorial : ℂ)‖ ≤ Real.exp B := by
  have hB : 0 ≤ B := (norm_nonneg β).trans hβ
  rw [norm_div, norm_pow, norm_neg, norm_natCast]
  exact (by gcongr : ‖β‖ ^ i / (i.factorial : ℝ) ≤ B ^ i / i.factorial).trans
    (Real.pow_div_factorial_le_exp B hB i)

lemma exists_coeffE_bound (h B : ℝ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℂ, ‖β‖ ≤ B →
    ∀ m, m < N → ‖coeffE h β m‖ ≤ C := by
  refine ⟨∑ m ∈ range N, ‖(h : ℂ)⁻¹‖ * ∑ p ∈ antidiagonal m, ‖coeffA h p.1‖ * Real.exp B,
    by positivity, fun β hβ m hm => ?_⟩
  refine le_trans ?_ (single_le_sum (f := fun m => ‖(h : ℂ)⁻¹‖ *
    ∑ p ∈ antidiagonal m, ‖coeffA h p.1‖ * Real.exp B) (fun _ _ => by positivity)
    (mem_range.2 hm))
  rw [coeffE, norm_mul]
  gcongr
  refine norm_sum_le_of_le _ fun p _ => ?_
  rw [norm_mul]
  gcongr
  exact norm_pow_div_factorial_le hβ _

/-- The expansion of `z/(1 - e^{-z}) · hz/(1 - e^{-hz})` near `z = 0`. -/
lemma phi_mul_expansion {h : ℝ} (hh : 0 < h) (N : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ρ →
      ‖phiFun z * phiFun (h * z) - ∑ m ∈ range N, coeffA h m * z ^ m‖ ≤ M * ‖z‖ ^ N := by
  obtain ⟨M₁, hM₁, h1⟩ := expand_phi N
  obtain ⟨C₁, hC₁, h2⟩ := exists_coeff_bound bern N
  obtain ⟨C₂, hC₂, h3⟩ := exists_coeff_bound (fun j => bern j * (h : ℂ) ^ j) N
  have hM₂ : 0 ≤ M₁ * h ^ N := by positivity
  refine ⟨min (1 / 2) (1 / (2 * h)), by positivity, (min_le_left _ _).trans (by norm_num),
    M₁ * (N * C₂ + M₁ * h ^ N) + N * C₁ * (M₁ * h ^ N) + N * N * (C₁ * C₂), by positivity,
    fun z hz0 hz => ?_⟩
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have g1 : ‖z‖ ≤ 1 / 2 := hz.trans (min_le_left _ _)
  have g2 : ‖(h : ℂ) * z‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hh.le]
    calc h * ‖z‖ ≤ h * (1 / (2 * h)) := by gcongr; exact hz.trans (min_le_right _ _)
      _ = _ := by field_simp
  have e2 : ‖phiFun (h * z) - ∑ j ∈ range N, bern j * (h : ℂ) ^ j * z ^ j‖ ≤
      M₁ * h ^ N * ‖z‖ ^ N := by
    have := h1 (h * z) (mul_ne_zero hh' hz0) g2
    rw [norm_mul, norm_real, Real.norm_of_nonneg hh.le, mul_pow] at this
    simpa only [mul_pow, mul_assoc, phiFun] using this
  have e1 : ‖phiFun z - ∑ j ∈ range N, bern j * z ^ j‖ ≤ M₁ * ‖z‖ ^ N := h1 z hz0 g1
  have e3 := expand_mul (F := phiFun z) (G := phiFun (h * z)) (by linarith) h2 h3 hC₁ hC₂ hM₁ hM₂
    e1 e2
  have e4 : ∀ m, ∑ p ∈ antidiagonal m, bern p.1 * (bern p.2 * (h : ℂ) ^ p.2) = coeffA h m :=
    fun _ => rfl
  simp only [e4] at e3
  exact e3

/-- The expansion of `genE h β` near `z = 0`, uniform for `|β| ≤ B`. -/
lemma genE_expansion_small {h : ℝ} (hh : 0 < h) {B : ℝ} (hB : 0 ≤ B) (N : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ β : ℂ, ‖β‖ ≤ B → ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ρ →
      ‖genE h β z - ∑ m ∈ range N, coeffE h β m * z ^ m‖ ≤ M * ‖z‖ ^ N := by
  obtain ⟨ρ, hρ, hρ1, M₃, hM₃, h1⟩ := phi_mul_expansion hh N
  obtain ⟨C₃, hC₃, h4⟩ := exists_coeff_bound (coeffA h) N
  have hM₄ : 0 ≤ B ^ N * Real.exp B := by positivity
  obtain ⟨M₄, hM₄e⟩ : ∃ M₄, M₄ = B ^ N * Real.exp B := ⟨_, rfl⟩
  rw [← hM₄e] at hM₄
  obtain ⟨M₅, hM₅⟩ : ∃ M₅, M₅ = M₃ * (N * Real.exp B + M₄) + N * C₃ * M₄ +
    N * N * (C₃ * Real.exp B) := ⟨_, rfl⟩
  have hM₅0 : 0 ≤ M₅ := by rw [hM₅]; positivity
  refine ⟨ρ, hρ, hρ1, ‖(h : ℂ)⁻¹‖ * M₅, by positivity, fun β hβ z hz0 hz => ?_⟩
  have g3 : ‖z‖ ≤ 1 := hz.trans hρ1
  have e4 : ‖exp (-(β * z)) - ∑ i ∈ range N, (-β) ^ i / i.factorial * z ^ i‖ ≤ M₄ * ‖z‖ ^ N := by
    refine (expand_exp β z N).trans ?_
    rw [mul_pow, hM₄e]
    calc ‖β‖ ^ N * ‖z‖ ^ N * Real.exp (‖β‖ * ‖z‖)
        ≤ B ^ N * ‖z‖ ^ N * Real.exp (B * 1) := by gcongr
      _ = _ := by rw [mul_one]; ring
  have e5 := expand_mul g3 h4 (fun i _ => norm_pow_div_factorial_le hβ i) hC₃ (Real.exp_pos B).le
    hM₃ hM₄ (h1 z hz0 hz) e4
  rw [← hM₅] at e5
  have e6 : genE h β z - ∑ m ∈ range N, coeffE h β m * z ^ m = (h : ℂ)⁻¹ *
      (phiFun z * phiFun (h * z) * exp (-(β * z)) - ∑ m ∈ range N,
        (∑ p ∈ antidiagonal m, coeffA h p.1 * ((-β) ^ p.2 / p.2.factorial)) * z ^ m) := by
    rw [genE, mul_sub, mul_sum]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    rw [coeffE, mul_assoc]
  rw [e6, norm_mul, mul_assoc ‖(h : ℂ)⁻¹‖]
  exact mul_le_mul_of_nonneg_left e5 (norm_nonneg (h : ℂ)⁻¹)

/-- The expansion of `genE h β` on the sector `Re z ≥ σ|z|`, uniform for `|β| ≤ B`. -/
theorem genE_expansion {h : ℝ} (hh : 0 < h) {σ B : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B) {N : ℕ}
    (hN : 2 ≤ N) : ∃ M : ℝ, 0 ≤ M ∧ ∀ β : ℂ, ‖β‖ ≤ B → ∀ z : ℂ, 0 < z.re → σ * ‖z‖ ≤ z.re →
      ‖genE h β z - ∑ m ∈ range N, coeffE h β m * z ^ m‖ ≤
        M * ‖z‖ ^ N * Real.exp (B * ‖z‖) := by
  obtain ⟨ρ, hρ, hρ1, M₁, hM₁, h1⟩ := genE_expansion_small hh hB N
  obtain ⟨C, hC, h2⟩ := exists_coeffE_bound h B N
  have hs1 : 0 < 1 - Real.exp (-(σ * ρ)) := by
    have : Real.exp (-(σ * ρ)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    linarith
  have hs2 : 0 < 1 - Real.exp (-(h * (σ * ρ))) := by
    have : Real.exp (-(h * (σ * ρ))) < 1 := Real.exp_lt_one_iff.2 (by
      have : 0 < h * (σ * ρ) := by positivity
      linarith)
    linarith
  set A := (1 - Real.exp (-(σ * ρ)))⁻¹ * (1 - Real.exp (-(h * (σ * ρ))))⁻¹ with hA
  have hA0 : 0 < A := by positivity
  refine ⟨M₁ + (A * (ρ⁻¹) ^ N + N * (C * (ρ⁻¹) ^ N)), by positivity, fun β hβ z hz0 hz => ?_⟩
  have hz1 : z ≠ 0 := fun h => by rw [h] at hz0; simp at hz0
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz1
  have hex : 1 ≤ Real.exp (B * ‖z‖) := Real.one_le_exp (by positivity)
  rcases le_total ‖z‖ ρ with h3 | h3
  · refine (h1 β hβ z hz1 h3).trans ?_
    calc M₁ * ‖z‖ ^ N ≤ (M₁ + (A * (ρ⁻¹) ^ N + N * (C * (ρ⁻¹) ^ N))) * ‖z‖ ^ N * 1 := by
          rw [mul_one]; gcongr; exact le_add_of_nonneg_right (by positivity)
      _ ≤ _ := by gcongr
  · -- powers of `|z|` for `|z| ≥ ρ`
    have hpow : ∀ m, m ≤ N → ‖z‖ ^ m ≤ (ρ⁻¹) ^ N * ‖z‖ ^ N := fun m hm => by
      have k1 : 1 ≤ ρ⁻¹ * ‖z‖ := by
        rw [inv_mul_eq_div, le_div_iff₀ hρ]; linarith
      have k2 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).2 hρ1
      calc ‖z‖ ^ m = ‖z‖ ^ m * 1 := (mul_one _).symm
        _ ≤ ‖z‖ ^ m * ((ρ⁻¹) ^ m * (ρ⁻¹ * ‖z‖) ^ (N - m)) := by
            gcongr
            exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ k2) (one_le_pow₀ k1)
        _ = (ρ⁻¹) ^ m * (ρ⁻¹) ^ (N - m) * (‖z‖ ^ m * ‖z‖ ^ (N - m)) := by rw [mul_pow]; ring
        _ = _ := by rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hm]
    have h4 : σ * ρ ≤ z.re := (mul_le_mul_of_nonneg_left h3 hσ.le).trans hz
    have h5 := norm_phiFun_le (mul_pos hσ hρ) h4
    have h6 := norm_phiFun_le (z := h * z) (δ := h * (σ * ρ)) (by positivity) (by
      rw [re_ofReal_mul]; gcongr)
    have h7 : ‖genE h β z‖ ≤ A * ((ρ⁻¹) ^ N * ‖z‖ ^ N) * Real.exp (B * ‖z‖) := by
      have k1 : ‖exp (-(β * z))‖ ≤ Real.exp (B * ‖z‖) := by
        rw [norm_exp]
        refine Real.exp_le_exp.2 ((re_le_norm _).trans ?_)
        rw [norm_neg, norm_mul]; gcongr
      rw [norm_mul, norm_real, Real.norm_of_nonneg hh.le] at h6
      rw [genE, norm_mul, norm_mul, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hh.le]
      calc h⁻¹ * (‖phiFun z‖ * ‖phiFun (h * z)‖ * ‖exp (-(β * z))‖)
          ≤ h⁻¹ * (‖z‖ / (1 - Real.exp (-(σ * ρ))) *
            (h * ‖z‖ / (1 - Real.exp (-(h * (σ * ρ))))) * Real.exp (B * ‖z‖)) := by gcongr
        _ = A * ‖z‖ ^ 2 * Real.exp (B * ‖z‖) := by rw [hA]; field_simp
        _ ≤ _ := by gcongr; exact hpow 2 hN
    have h8 : ‖∑ m ∈ range N, coeffE h β m * z ^ m‖ ≤
        N * (C * ((ρ⁻¹) ^ N * ‖z‖ ^ N)) * Real.exp (B * ‖z‖) := by
      refine (norm_sum_le_of_le _ (n := fun _ => C * ((ρ⁻¹) ^ N * ‖z‖ ^ N)) fun m hm => ?_).trans ?_
      · rw [norm_mul, norm_pow]
        have hm' := mem_range.1 hm
        exact mul_le_mul (h2 β hβ m hm') (hpow m hm'.le) (by positivity) hC
      · rw [sum_const, card_range, nsmul_eq_mul]
        exact le_mul_of_one_le_right (by positivity) hex
    refine (norm_sub_le _ _).trans ((add_le_add h7 h8).trans ?_)
    have h9 : 0 ≤ M₁ * ‖z‖ ^ N * Real.exp (B * ‖z‖) := by positivity
    linear_combination h9

end GindikinRank
