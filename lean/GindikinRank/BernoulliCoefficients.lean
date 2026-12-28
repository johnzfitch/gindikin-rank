/-
"The Barnes--Gindikin Symbol at Fractional Rank", eq. (52): the coefficients `S_m(r; h)` of the
spectral expansion, as differences of coefficients of the generating function of
`GindikinRank.Expansion`.

The paper identifies the coefficients at integral `r = N` by Stirling's formula and Faulhaber's sum
and concludes by a polynomial identity in `r`. Here the identity is proved for all `r` at once, with
formal power series: `(∑ B_j(r) z^j/j! - ∑ B_j z^j/j!)(e^z - 1) = z(e^{rz} - 1)`.
-/
import GindikinRank.Expansion

namespace GindikinRank

open Finset Complex PowerSeries

/-- Eq. (52): `S_m(r; h) = ∑_{k ≤ m} C(m, k) B_{m-k} (-h)^k (B_{k+1}(r) - B_{k+1})/(k + 1)`. -/
noncomputable def coeffS (m : ℕ) (r : ℂ) (h : ℝ) : ℂ :=
  ∑ k ∈ range (m + 1), (m.choose k : ℂ) * (bernoulli (m - k) : ℚ) * (-h : ℂ) ^ k *
    (Polynomial.aeval r (Polynomial.bernoulli (k + 1)) - (bernoulli (k + 1) : ℚ)) / (k + 1)

lemma exp_sub_one_ne_zero : (exp ℂ - 1 : ℂ⟦X⟧) ≠ 0 := fun h => by
  have := congrArg (coeff 1) h
  simp [coeff_one] at this

/-- The generating function of `(B_j(r) - B_j)/j!`. -/
noncomputable def bernDiff (r : ℂ) : ℂ⟦X⟧ :=
  mk fun n => Polynomial.aeval r ((1 / n.factorial : ℚ) • Polynomial.bernoulli n) -
    ((bernoulli n / n.factorial : ℚ) : ℂ)

lemma bernDiff_eq (r : ℂ) : bernoulliPowerSeries ℂ * (rescale r (exp ℂ) - 1) = bernDiff r := by
  refine mul_right_cancel₀ exp_sub_one_ne_zero ?_
  have h1 := Polynomial.bernoulli_generating_function r
  have h2 := bernoulliPowerSeries_mul_exp_sub_one ℂ
  have h3 : bernDiff r = (mk fun n =>
      Polynomial.aeval r ((1 / n.factorial : ℚ) • Polynomial.bernoulli n)) -
        bernoulliPowerSeries ℂ := by
    ext n
    simp [bernDiff, bernoulliPowerSeries]
  rw [h3, sub_mul, h1]
  linear_combination (rescale r (exp ℂ)) * h2

lemma bernoulli'_eq_mul_exp : bernoulli'PowerSeries ℂ = bernoulliPowerSeries ℂ * exp ℂ := by
  refine mul_right_cancel₀ exp_sub_one_ne_zero ?_
  have h1 := bernoulli'PowerSeries_mul_exp_sub_one ℂ
  have h2 := bernoulliPowerSeries_mul_exp_sub_one ℂ
  linear_combination h1 - (exp ℂ) * h2

/-- The formal power series of `genE h β`. -/
noncomputable def serE (h : ℝ) (β : ℂ) : ℂ⟦X⟧ :=
  C (h : ℂ)⁻¹ * (bernoulli'PowerSeries ℂ * rescale (h : ℂ) (bernoulli'PowerSeries ℂ) *
    rescale (-β) (exp ℂ))

lemma coeff_serE (h : ℝ) (β : ℂ) (m : ℕ) : coeff m (serE h β) = coeffE h β m := by
  have h1 : ∀ j, coeff j (bernoulli'PowerSeries ℂ) = bern j := fun j => by
    simp [bern, bernoulli'PowerSeries]
  have h2 : ∀ j, coeff j (bernoulli'PowerSeries ℂ * rescale (h : ℂ) (bernoulli'PowerSeries ℂ)) =
      coeffA h j := fun j => by
    rw [coeff_mul, coeffA]
    refine sum_congr rfl fun p _ => ?_
    rw [coeff_rescale, h1, h1, mul_comm ((h : ℂ) ^ p.2)]
  rw [serE, coeff_C_mul, coeff_mul, coeffE]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [h2, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

lemma serE_sub (h : ℝ) (r : ℂ) : serE h (h - r * h) - serE h h =
    C (h : ℂ)⁻¹ * (bernoulli'PowerSeries ℂ * rescale (h : ℂ) (bernDiff r)) := by
  have h1 : rescale (h : ℂ) (bernoulli'PowerSeries ℂ) * rescale (-(h : ℂ)) (exp ℂ) =
      rescale (h : ℂ) (bernoulliPowerSeries ℂ) := by
    have h2 : rescale (h : ℂ) (exp ℂ) * rescale (-(h : ℂ)) (exp ℂ) = 1 := by
      rw [exp_mul_exp_eq_exp_add]; simp
    rw [bernoulli'_eq_mul_exp, map_mul, mul_assoc, h2, mul_one]
  have h3 : rescale (-(h - r * h : ℂ)) (exp ℂ) =
      rescale (-(h : ℂ)) (exp ℂ) * rescale (h : ℂ) (rescale r (exp ℂ)) := by
    rw [rescale_rescale, exp_mul_exp_eq_exp_add]
    congr 2; ring
  rw [← bernDiff_eq, map_mul, ← h1, map_sub, map_one, serE, serE, h3]
  ring

/-- The coefficients of the expansion of the symbol:
`e_{m+1}(h - rh) - e_{m+1}(h) = (-1)^m S_m(r; h)/m!`. -/
theorem coeffE_sub {h : ℝ} (hh : 0 < h) (r : ℂ) (m : ℕ) :
    coeffE h (h - r * h) (m + 1) - coeffE h h (m + 1) =
      (-1) ^ m * coeffS m r h / m.factorial := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have hf : ∀ n : ℕ, (n.factorial : ℂ) ≠ 0 := fun n => Nat.cast_ne_zero.2 n.factorial_ne_zero
  have h0 : coeff 0 (rescale (h : ℂ) (bernDiff r)) = 0 := by
    simp [bernDiff]
  have hS : coeffS m r h = ∑ p ∈ antidiagonal m, (m.choose p.2 : ℂ) * (bernoulli p.1 : ℚ) *
      (-h : ℂ) ^ p.2 * (Polynomial.aeval r (Polynomial.bernoulli (p.2 + 1)) -
        (bernoulli (p.2 + 1) : ℚ)) / (p.2 + 1) := by
    rw [coeffS, ← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rfl
  rw [← coeff_serE, ← coeff_serE, ← map_sub, serE_sub, coeff_C_mul, coeff_mul,
    Nat.sum_antidiagonal_succ', h0, mul_zero, zero_add, hS, mul_sum, mul_sum, sum_div]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨i, k⟩ := p
  rw [mem_antidiagonal] at hp
  simp only at hp ⊢
  subst hp
  have h1 : (((i + k).choose k : ℕ) : ℂ) * i.factorial * k.factorial = (i + k).factorial := by
    have := Nat.add_choose_mul_factorial_mul_factorial i k
    exact_mod_cast this
  have h2 : coeff i (bernoulli'PowerSeries ℂ) =
      (-1) ^ i * (bernoulli i : ℚ) / i.factorial := by
    simp [bernoulli'PowerSeries, bernoulli'_eq_bernoulli]
  have h3 : coeff (k + 1) (rescale (h : ℂ) (bernDiff r)) = (h : ℂ) ^ (k + 1) *
      ((Polynomial.aeval r (Polynomial.bernoulli (k + 1)) - (bernoulli (k + 1) : ℚ)) /
        ((k + 1) * k.factorial)) := by
    rw [coeff_rescale, bernDiff, coeff_mk, map_smul, Nat.factorial_succ, Rat.smul_def]
    have := hf k
    have h4 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
    push_cast
    field_simp
  rw [h2, h3, ← h1]
  have g1 := hf i
  have g2 := hf k
  have g3 : (((i + k).choose k : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left k i)).ne'
  have g4 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have g5 : (-1 : ℂ) ^ (i + k) * (-h : ℂ) ^ k = (-1) ^ i * (h : ℂ) ^ k := by
    rw [neg_pow (h : ℂ), pow_add]
    have : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    linear_combination (-1 : ℂ) ^ i * (h : ℂ) ^ k * this
  generalize (Polynomial.aeval r (Polynomial.bernoulli (k + 1)) -
    ((bernoulli (k + 1) : ℚ) : ℂ)) = D
  field_simp
  linear_combination -(((bernoulli i : ℚ) : ℂ) * D * h) * g5

end GindikinRank
