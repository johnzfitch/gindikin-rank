/-
"The Barnes--Gindikin Symbol at Fractional Rank", Propositions 7.7 and 7.8: the asymptotic expansion
of `F_h`, eq. (45), and of the symbol for `s + h - rh → ∞`, the growth of the symbol in the rank,
eq. (46), and the expansion of the symbol for `s → ∞`, eq. (53).

These are cases of `barnesFs_add_expansion`, the expansion of `F_h(s + β)` for `|s| → ∞` that is
uniform for bounded `β`: eq. (45) is `β = 0`, eq. (46) has `s = -ihT`, and eq. (53) is the
difference of `β = h - rh` and `β = h`.
-/
import GindikinRank.BernoulliCoefficients
import GindikinRank.SlitPlane
import GindikinRank.Symbol
import Mathlib.Analysis.Complex.ExponentialBounds

namespace GindikinRank

open Finset Filter Topology Complex

variable {h : ℝ} {a r s β : ℂ}

/-! ### The first coefficients -/

lemma bern_values : bern 0 = 1 ∧ bern 1 = 1 / 2 ∧ bern 2 = 1 / 12 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [bern]
  · simp [bern]
  · rw [bern, bernoulli'_two]; norm_num [Nat.factorial]

lemma coeffE_zero (h : ℝ) (β : ℂ) : coeffE h β 0 = 1 / h := by
  obtain ⟨h0, -, -⟩ := bern_values
  simp [coeffE, coeffA, h0]

lemma coeffE_one (hh : 0 < h) (β : ℂ) : coeffE h β 1 = (1 + h) / (2 * h) - β / h := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  obtain ⟨h0, h1, -⟩ := bern_values
  simp only [coeffE, coeffA, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    sum_range_zero, h0, h1, Nat.factorial]
  field_simp
  push_cast
  ring

lemma coeffE_two (hh : 0 < h) (β : ℂ) : coeffE h β 2 =
    (h ^ 2 + 3 * h + 1) / (12 * h) - β * (1 + h) / (2 * h) + β ^ 2 / (2 * h) := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  obtain ⟨h0, h1, h2⟩ := bern_values
  simp only [coeffE, coeffA, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    sum_range_zero, h0, h1, h2, Nat.factorial]
  field_simp
  push_cast
  ring

/-- The coefficients `c_n(h) = (1/h) ∑_{j + k = n + 2} B_j(1) B_k(1) h^k/(j! k!)` of
Proposition 7.7, for `n ≥ 0`. -/
noncomputable def coeffC (h : ℝ) (n : ℕ) : ℂ :=
  1 / h * ∑ p ∈ antidiagonal (n + 2), (bernoulli' p.1 : ℚ) * (bernoulli' p.2 : ℚ) * (h : ℂ) ^ p.2 /
    (p.1.factorial * p.2.factorial)

lemma coeffE_zero_right (h : ℝ) (n : ℕ) : coeffE h 0 (n + 2) = coeffC h n := by
  have h1 : ∑ p ∈ antidiagonal (n + 2), coeffA h p.1 * ((-0) ^ p.2 / (p.2.factorial : ℂ)) =
      coeffA h (n + 2) := by
    rw [sum_eq_single (n + 2, 0)]
    · simp
    · rintro ⟨i, j⟩ hp hne
      rw [mem_antidiagonal] at hp
      have : j ≠ 0 := fun hj => hne (by simp only at hp; rw [hj] at hp ⊢; rw [← hp]; simp)
      simp [this]
    · intro hp; exact absurd (mem_antidiagonal.2 (by simp)) hp
  rw [coeffE, h1, coeffA, coeffC, one_div]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [bern, bern]
  push_cast
  field_simp

lemma sum_Icc_one (f : ℕ → ℂ) (M : ℕ) : ∑ n ∈ Icc 1 M, f n = ∑ n ∈ range M, f (n + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma coeffC_zero (hh : 0 < h) : coeffC h 0 = (h ^ 2 + 3 * h + 1) / (12 * h) := by
  rw [← coeffE_zero_right, coeffE_two hh]; ring

/-- Proposition 7.7, the coefficients: `c_{-2} = 1/h`, `c_{-1} = (1 + h)/(2h)`,
`c_0 = (h² + 3h + 1)/(12h)` and `c_n = coeffC h n`, `n ≥ 1`, are the coefficients of the Laurent
expansion of the kernel `1/((1 - e^{-t})(1 - e^{-ht}))` at `t = 0`. -/
theorem kernel_laurent (hh : 0 < h) (M : ℕ) :
    (fun t : ℂ => 1 / ((1 - exp (-t)) * (1 - exp (-(h * t)))) - (1 / h / t ^ 2 +
      (1 + h) / (2 * h) / t + (h ^ 2 + 3 * h + 1) / (12 * h) +
        ∑ n ∈ Icc 1 M, coeffC h n * t ^ n)) =O[𝓝[≠] 0] fun t => t ^ (M + 1) := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  obtain ⟨ρ, hρ, -, C, hC, h1⟩ := genE_expansion_small hh le_rfl (M + 3)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds
    (0 : ℂ) hρ)] with t ht ht'
  have ht0 : t ≠ 0 := ht
  have h2 := h1 0 (by simp) t ht0 (by simpa using ht')
  have h3 : genE h 0 t = t ^ 2 * (1 / ((1 - exp (-t)) * (1 - exp (-(h * t))))) := by
    rw [genE, phiFun, phiFun, zero_mul, neg_zero, exp_zero, mul_one, div_mul_div_comm]
    field_simp
  have h4 : ∑ m ∈ range (M + 3), coeffE h 0 m * t ^ m = t ^ 2 * (1 / h / t ^ 2 +
      (1 + h) / (2 * h) / t + (h ^ 2 + 3 * h + 1) / (12 * h) +
        ∑ n ∈ Icc 1 M, coeffC h n * t ^ n) := by
    rw [sum_range_succ', sum_range_succ', sum_range_succ', sum_Icc_one, coeffE_zero, coeffE_one hh,
      coeffE_two hh]
    simp only [show ∀ n, coeffE h 0 (n + 1 + 1 + 1) = coeffC h (n + 1) from
      fun n => coeffE_zero_right h (n + 1)]
    rw [mul_add (t ^ 2), mul_sum, sum_congr rfl fun n _ => (by ring :
      coeffC h (n + 1) * t ^ (n + 1 + 1 + 1) = t ^ 2 * (coeffC h (n + 1) * t ^ (n + 1)))]
    field_simp
    ring
  rw [h3, h4, ← mul_sub, norm_mul, norm_pow] at h2
  have h5 : 0 < ‖t‖ ^ 2 := by positivity
  rw [norm_pow]
  refine le_of_mul_le_mul_left (h2.trans (le_of_eq ?_)) h5
  ring

/-! ### Sectors -/

lemma exists_cos_bound {δ : ℝ} (hδ : 0 < δ) : ∃ σ : ℝ, 0 < σ ∧ ∀ a : ℂ,
    |arg a| ≤ Real.pi - δ → σ ≤ Real.cos (arg a / 2) := by
  rcases le_total δ Real.pi with h1 | h1
  · refine ⟨Real.cos ((Real.pi - δ) / 2), Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith⟩, fun a ha => ?_⟩
    rw [← Real.cos_abs (arg a / 2), abs_div, abs_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith)
  · refine ⟨1, one_pos, fun a ha => ?_⟩
    have h2 : arg a = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
    rw [h2]; simp

lemma mem_slitPlane_of_sector {δ : ℝ} (hδ : 0 < δ) (h1 : 0 < ‖a‖) (h2 : |arg a| ≤ Real.pi - δ) :
    a ∈ slitPlane :=
  mem_slitPlane_of_abs_arg (norm_pos_iff.1 h1) (by linarith)

/-- Proposition 7.7, eq. (45), and Lemma 7.6: for every `M` and `δ > 0`, with a constant that
depends on `h`, `M`, `δ` only,
`F_h(a) = -a² log a/(2h) + 3a²/(4h) + (1 + h) a (log a - 1)/(2h) - (h² + 3h + 1) log a/(12h)
  + ∑_{n = 1}^M c_n(h) (n - 1)! a^{-n} + O(|a|^{-M-1})` on the sector `|arg a| ≤ π - δ`. -/
theorem barnesFs_expansion (hh : 0 < h) (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C R : ℝ, 0 < R ∧ ∀ a : ℂ, R ≤ ‖a‖ → |arg a| ≤ Real.pi - δ →
      ‖barnesFs h a - (-(a ^ 2 * log a) / (2 * h) + 3 * a ^ 2 / (4 * h) +
        (1 + h) * a * (log a - 1) / (2 * h) - (h ^ 2 + 3 * h + 1) * log a / (12 * h) +
        ∑ n ∈ Icc 1 M, coeffC h n * (n - 1).factorial / a ^ n)‖ ≤ C / ‖a‖ ^ (M + 1) := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  obtain ⟨σ, hσ, h1⟩ := exists_cos_bound hδ
  obtain ⟨C, R, hR, h2⟩ := barnesFs_add_expansion hh hσ le_rfl M
  refine ⟨C, R, hR, fun a ha ha' => ?_⟩
  have h3 := h2 0 (by simp) a (mem_slitPlane_of_sector hδ (hR.trans_le ha) ha') (h1 a ha') ha
  rw [add_zero] at h3
  convert h3 using 3
  have h4 : ∑ n ∈ Icc 1 M, coeffC h n * (n - 1).factorial / a ^ n =
      ∑ n ∈ range M, coeffE h 0 (n + 3) * n.factorial / a ^ (n + 1) := by
    rw [sum_Icc_one]
    exact sum_congr rfl fun n _ => by rw [← coeffE_zero_right, Nat.add_sub_cancel]
  rw [h4, mainE, coeffE_zero, coeffE_one hh, coeffE_two hh]
  field_simp
  ring

/-! ### Growth in the rank -/

/-- Proposition 7.7, eq. (46): for real `x` and a complex `s` with `s + h` off the lattice, as
`T → +∞`,
`log|𝒢_h(x + iT, s)| = (h/2) T² log T + (h/2)(log(h/2π) - 3/2) T² + O(T log T)`. -/
theorem symbol_rank_growth (hh : 0 < h) (x : ℝ) (hs : OffLattice h (s + h)) :
    (fun T : ℝ => Real.log ‖symbol h (x + T * I) s‖ - (h / 2 * T ^ 2 * Real.log T +
      h / 2 * (Real.log (h / (2 * Real.pi)) - 3 / 2) * T ^ 2)) =O[atTop]
        fun T => T * Real.log T := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  set c : ℂ := s + h - x * h with hc
  obtain ⟨C, R, hR, h1⟩ := barnesFs_add_expansion hh (σ := 1 / 2) (by norm_num) (norm_nonneg c) 0
  set k := 1 + |Real.log h| with hk
  have hk0 : 0 ≤ k := by positivity
  set K₀ := |(x / 2 + h * (x ^ 2 - x) / 2) * Real.log (2 * Real.pi)| +
    |Real.log ‖barnesB h (s + h)‖| with hK₀
  set K := K₀ + |C| / R + ‖coeffE h c 1‖ * (h * (k + 3)) + ‖coeffE h c 2‖ * (k + 2) with hK
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop (R / h),
    eventually_ge_atTop ((‖c‖ + 1) * 2 / h)] with T hT hTR hTc
  have hT0 : 0 < T := by linarith
  have hTh : 0 < T * h := mul_pos hT0 hh
  -- the point `-iTh` and its logarithm
  set σ : ℂ := ((T * h : ℝ) : ℂ) * -I with hσ
  have hI : (-I : ℂ) ≠ 0 := neg_ne_zero.2 I_ne_zero
  have hargσ : arg σ = -(Real.pi / 2) := by rw [hσ, arg_real_mul _ hTh, arg_neg_I]
  have hnσ : ‖σ‖ = T * h := by
    rw [hσ, norm_mul, norm_neg, norm_I, mul_one, norm_real, Real.norm_of_nonneg hTh.le]
  have hσs : σ ∈ slitPlane := mem_slitPlane_of_abs_arg
    (norm_pos_iff.1 (by rw [hnσ]; exact hTh)) (by
      rw [hargσ, abs_neg, abs_of_pos (by positivity)]; linarith [Real.pi_pos])
  have hcos : 1 / 2 ≤ Real.cos (arg σ / 2) := by
    rw [hargσ, show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg, Real.cos_pi_div_four]
    have : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
    linarith
  have hlogσ : log σ = Real.log (T * h) - Real.pi / 2 * I := by
    rw [hσ, log_ofReal_mul hTh hI, log_neg_I]; ring
  have hσR : R ≤ ‖σ‖ := by rw [hnσ]; exact (div_le_iff₀ hh).1 hTR
  have hreg : σ ∈ slitRegion ‖c‖ := by
    refine ⟨hσs, ?_⟩
    rw [hnσ]
    rw [div_le_iff₀ hh] at hTc
    nlinarith
  have h2 := h1 c le_rfl σ hσs hcos hσR
  rw [sum_range_zero, add_zero, zero_add, pow_one] at h2
  have h3 : ‖barnesFs h (σ + c) - mainE h c σ‖ ≤ |C| / R :=
    h2.trans ((div_le_div_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (abs_nonneg C) hR hσR))
  -- the logarithm of the modulus of the symbol
  have harg : s + h - (x + T * I) * h = σ + c := by rw [hσ, hc]; push_cast; ring
  have hA : (coneExp h (x + T * I)).re = x / 2 + h * (x ^ 2 - x) / 2 - h / 2 * T ^ 2 := by
    have : coneExp h (x + T * I) = ((x / 2 + h * (x ^ 2 - x) / 2 - h / 2 * T ^ 2 : ℝ) : ℂ) +
        ((T / 2 + h * (2 * x - 1) * T / 2 : ℝ) : ℂ) * I := by
      rw [coneExp]; push_cast
      linear_combination (h * T ^ 2 / 2 : ℂ) * I_sq
    rw [this, add_re, re_ofReal_mul, I_re, ofReal_re, mul_zero, add_zero]
  have h4 : Real.log ‖symbol h (x + T * I) s‖ =
      (x / 2 + h * (x ^ 2 - x) / 2 - h / 2 * T ^ 2) * Real.log (2 * Real.pi) +
        ((barnesFs h (σ + c)).re - Real.log ‖barnesB h (s + h)‖) := by
    have g1 : ‖(2 * Real.pi : ℂ) ^ coneExp h (x + T * I)‖ = (2 * Real.pi) ^
        (x / 2 + h * (x ^ 2 - x) / 2 - h / 2 * T ^ 2) := by
      have : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [this, norm_cpow_eq_rpow_re_of_pos h2π, hA]
    have g2 : 0 < ‖barnesB h (s + h)‖ := norm_pos_iff.2 (barnesB_ne_zero hh hs)
    rw [symbol, harg, ← exp_barnesFs hh (add_mem_slitPlane le_rfl hreg), norm_mul, norm_div, g1,
      norm_exp, Real.log_mul (by positivity) (by positivity), Real.log_div (Real.exp_pos _).ne'
      g2.ne', Real.log_exp, Real.log_rpow h2π]
  -- the leading term
  set E₁ : ℂ := coeffE h c 1 * (σ * log σ - σ) - coeffE h c 2 * log σ with hE₁
  have h5 : (mainE h c σ).re = h / 2 * T ^ 2 * Real.log (T * h) - 3 / 4 * h * T ^ 2 + E₁.re := by
    have : mainE h c σ = ((h / 2 * T ^ 2 * Real.log (T * h) - 3 / 4 * h * T ^ 2 : ℝ) : ℂ) +
        ((-(h * T ^ 2 * Real.pi / 4) : ℝ) : ℂ) * I + E₁ := by
      have e1 : (1 / h : ℂ) * σ ^ 2 = -(T ^ 2 * h) := by
        rw [hσ, mul_pow, neg_sq, I_sq]; push_cast; field_simp
      rw [mainE, coeffE_zero, hE₁, hlogσ]
      push_cast
      linear_combination (3 / 4 - (Real.log (T * h) - Real.pi / 2 * I) / 2 : ℂ) * e1
    rw [this, add_re, add_re, re_ofReal_mul, I_re, ofReal_re, mul_zero, add_zero]
  -- the bounds
  set u := T * Real.log T with hu
  have hl1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]; linarith [Real.exp_one_lt_three]
  have hu1 : T ≤ u := le_mul_of_one_le_right hT0.le hl1
  have hu2 : 1 ≤ u := by linarith
  have hu3 : Real.log T ≤ u := le_mul_of_one_le_left (by linarith) (by linarith)
  have hL : |Real.log (T * h)| ≤ k * Real.log T := by
    rw [Real.log_mul hT0.ne' hh.ne']
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by linarith : 0 < Real.log T), hk]
    nlinarith [abs_nonneg (Real.log h)]
  have hlogn : ‖log σ‖ ≤ k * Real.log T + 2 := by
    rw [hlogσ]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_real, Real.norm_eq_abs]; exact hL
    · have : (Real.pi / 2 * I : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * I := by push_cast; rfl
      rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [Real.pi_le_four]
  have h6 : ‖E₁‖ ≤ (‖coeffE h c 1‖ * (h * (k + 3)) + ‖coeffE h c 2‖ * (k + 2)) * u := by
    have g1 : ‖σ * log σ - σ‖ ≤ h * (k + 3) * u := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, hnσ]
      calc T * h * ‖log σ‖ + T * h ≤ T * h * (k * Real.log T + 2) + T * h := by gcongr
        _ = h * (k * u + 3 * T) := by rw [hu]; ring
        _ ≤ h * (k * u + 3 * u) := by gcongr
        _ = _ := by ring
    have g2 : ‖log σ‖ ≤ (k + 2) * u := by
      refine hlogn.trans ?_
      nlinarith
    rw [hE₁]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left g1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left g2 (norm_nonneg _))).trans (le_of_eq (by ring))
  have h7 : Real.log ‖symbol h (x + T * I) s‖ - (h / 2 * T ^ 2 * Real.log T +
      h / 2 * (Real.log (h / (2 * Real.pi)) - 3 / 2) * T ^ 2) =
      (x / 2 + h * (x ^ 2 - x) / 2) * Real.log (2 * Real.pi) - Real.log ‖barnesB h (s + h)‖ +
        (barnesFs h (σ + c) - mainE h c σ).re + E₁.re := by
    rw [h4, sub_re, h5, Real.log_div hh.ne' h2π.ne', Real.log_mul hT0.ne' hh.ne']
    ring
  rw [h7, Real.norm_eq_abs, Real.norm_of_nonneg (by linarith : 0 ≤ u)]
  have h8 := (abs_re_le_norm (barnesFs h (σ + c) - mainE h c σ)).trans h3
  have h9 := (abs_re_le_norm E₁).trans h6
  have h10 : |(x / 2 + h * (x ^ 2 - x) / 2) * Real.log (2 * Real.pi) -
      Real.log ‖barnesB h (s + h)‖| ≤ K₀ := abs_sub _ _
  have h11 : 0 ≤ K₀ + |C| / R := by positivity
  calc _ ≤ K₀ + |C| / R +
        (‖coeffE h c 1‖ * (h * (k + 3)) + ‖coeffE h c 2‖ * (k + 2)) * u :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h10 h8)) h9)
    _ ≤ (K₀ + |C| / R) * u +
        (‖coeffE h c 1‖ * (h * (k + 3)) + ‖coeffE h c 2‖ * (k + 2)) * u := by
        gcongr; exact le_mul_of_one_le_right h11 hu2
    _ = K * u := by rw [hK]; ring

/-- The condition on `s` in eq. (46) is needed: if `s + h` is on the lattice, then
`𝒢_h(x + iT, s) = 0` for every `T > 0` and the formula fails. -/
theorem symbol_rank_growth_fails (hh : 0 < h) (x : ℝ) (hs : ¬ OffLattice h (s + h)) :
    ¬ (fun T : ℝ => Real.log ‖symbol h (x + T * I) s‖ - (h / 2 * T ^ 2 * Real.log T +
      h / 2 * (Real.log (h / (2 * Real.pi)) - 3 / 2) * T ^ 2)) =O[atTop]
        fun T => T * Real.log T := by
  intro h1
  obtain ⟨C, h2⟩ := h1.bound
  set c := Real.log (h / (2 * Real.pi)) - 3 / 2
  obtain ⟨T, h3, h4, h5, h6⟩ := (h2.and ((eventually_ge_atTop (1 : ℝ)).and
    ((Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (2 * |c|))).and
      (eventually_gt_atTop (4 * C / h))))).exists
  have h7 : 1 ≤ Real.log T := (le_max_left _ _).trans h5
  have h8 : 2 * |c| ≤ Real.log T := (le_max_right _ _).trans h5
  have h9 : 0 < T * Real.log T := by positivity
  rw [symbol_eq_zero hh hs, norm_zero, Real.log_zero, zero_sub, norm_neg, Real.norm_eq_abs,
    Real.norm_of_nonneg h9.le] at h3
  have e1 : h / 4 * T ^ 2 * Real.log T ≤ h / 2 * T ^ 2 * Real.log T + h / 2 * c * T ^ 2 := by
    have e2 : 0 ≤ h / 4 * T ^ 2 * (Real.log T + 2 * c) :=
      mul_nonneg (by positivity) (by linarith [neg_abs_le c])
    linarith
  have e3 := e1.trans ((le_abs_self _).trans h3)
  have e4 : h / 4 * T ≤ C := by
    refine le_of_mul_le_mul_right ?_ h9
    linarith
  rw [div_lt_iff₀ hh] at h6
  linarith

/-! ### The expansion of the symbol for `s → ∞` -/

/-- The logarithm of the symbol of eq. (10), with the continuation of `F_h` to the slit plane:
`log 𝒢_h(r, s) = F_h(s + h - rh) - F_h(s + h) + A_h(r) log 2π`. -/
noncomputable def symbolLog (h : ℝ) (r s : ℂ) : ℂ :=
  barnesFs h (s + h - r * h) - barnesFs h (s + h) + coneExp h r * Real.log (2 * Real.pi)

/-- `symbolLog` is a logarithm of the symbol. -/
theorem exp_symbolLog (hh : 0 < h) (h1 : s + h - r * h ∈ slitPlane) (h2 : s + h ∈ slitPlane) :
    exp (symbolLog h r s) = symbol h r s := by
  rw [symbolLog, exp_add, exp_sub, exp_barnesFs hh h1, exp_barnesFs hh h2, symbol,
    cpow_def_of_ne_zero two_pi_ne_zero', mul_comm (coneExp h r)]
  have : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [this, ← ofReal_log (by positivity)]
  ring

/-- Proposition 7.7, the expansion in the rank: `log 𝒢_h(r, s)` for `a_r = s + h - rh → ∞` in the
sector `|arg a_r| ≤ π - δ`, that is, away from a positive ray in the plane of `r`. The constants
depend on `h`, `M`, `δ` only. -/
theorem symbolLog_rank_expansion (hh : 0 < h) (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C R : ℝ, 0 < R ∧ ∀ s : ℂ, s + h ∈ slitPlane → ∀ r a : ℂ, a = s + h - r * h → R ≤ ‖a‖ →
      |arg a| ≤ Real.pi - δ → exp (symbolLog h r s) = symbol h r s ∧
      ‖symbolLog h r s - (coneExp h r * Real.log (2 * Real.pi) - barnesFs h (s + h) +
        (-(a ^ 2 * log a) / (2 * h) + 3 * a ^ 2 / (4 * h) +
          (1 + h) * a * (log a - 1) / (2 * h) - (h ^ 2 + 3 * h + 1) * log a / (12 * h) +
          ∑ n ∈ Icc 1 M, coeffC h n * (n - 1).factorial / a ^ n))‖ ≤ C / ‖a‖ ^ (M + 1) := by
  obtain ⟨C, R, hR, h1⟩ := barnesFs_expansion hh M hδ
  refine ⟨C, R, hR, fun s hs r a ha h2 h3 => ⟨exp_symbolLog hh ?_ hs, ?_⟩⟩
  · rw [← ha]; exact mem_slitPlane_of_sector hδ (hR.trans_le h2) h3
  · refine (le_of_eq ?_).trans (h1 a h2 h3)
    rw [symbolLog, ← ha]
    congr 1; ring

/-- Proposition 7.8, eq. (53): for a compact set `K` of ranks, `M` and `δ > 0`, uniformly for
`r ∈ K` and `s → ∞` in the sector `|arg s| ≤ π - δ`,
`log 𝒢_h(r, s) = rs(log s - 1) + A_h(r) log(2π/s)
  + ∑_{n = 1}^M (-1)^{n+1} S_{n+1}(r; h)/(n(n + 1)s^n) + O(|s|^{-M-1})`. For large `|s|` both
arguments of `F_h` lie in the slit plane, so that the left-hand side is a logarithm of the
symbol. -/
theorem symbolLog_expansion (hh : 0 < h) {K : Set ℂ} (hK : IsCompact K) (M : ℕ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ C R : ℝ, 0 < R ∧ ∀ r ∈ K, ∀ s : ℂ, R ≤ ‖s‖ → |arg s| ≤ Real.pi - δ →
      (s + h - r * h ∈ slitPlane ∧ s + h ∈ slitPlane) ∧
      ‖symbolLog h r s - (r * s * (log s - 1) + coneExp h r * log (2 * Real.pi / s) +
        ∑ n ∈ Icc 1 M, (-1) ^ (n + 1) * coeffS (n + 1) r h / (n * (n + 1) * s ^ n))‖ ≤
          C / ‖s‖ ^ (M + 1) := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  obtain ⟨σ, hσ, h1⟩ := exists_cos_bound hδ
  obtain ⟨ρ, hρ⟩ := hK.isBounded.exists_norm_le
  set B := h + |ρ| * h with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨C, R, hR, h2⟩ := barnesFs_add_expansion hh hσ hB0 M
  refine ⟨C + C, max R ((B + 1) / σ), lt_max_of_lt_left hR, fun r hr s hs hs' => ?_⟩
  have hs1 : R ≤ ‖s‖ := (le_max_left _ _).trans hs
  have hs2 : (B + 1) / σ ≤ ‖s‖ := (le_max_right _ _).trans hs
  have hs0 : 0 < ‖s‖ := hR.trans_le hs1
  have hsl := mem_slitPlane_of_sector hδ hs0 hs'
  have hs3 : s ≠ 0 := norm_pos_iff.1 hs0
  have hβ₂ : ‖(h : ℂ)‖ ≤ B := by
    rw [norm_real, Real.norm_of_nonneg hh.le, hB]
    exact le_add_of_nonneg_right (by positivity)
  have hβ₁ : ‖(h - r * h : ℂ)‖ ≤ B := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg hh.le, hB]
    gcongr
    exact (hρ r hr).trans (le_abs_self ρ)
  have hreg : s ∈ slitRegion B := by
    refine ⟨hsl, ?_⟩
    rw [div_le_iff₀ hσ] at hs2
    calc B < ‖s‖ * σ := by linarith
      _ ≤ _ := by gcongr; exact h1 s hs'
  have g1 := h2 _ hβ₁ s hsl (h1 s hs') hs1
  have g2 := h2 _ hβ₂ s hsl (h1 s hs') hs1
  refine ⟨⟨?_, add_mem_slitPlane hβ₂ hreg⟩, ?_⟩
  · rw [add_sub_assoc]; exact add_mem_slitPlane hβ₁ hreg
  have hlog : log (2 * Real.pi / s) = Real.log (2 * Real.pi) - log s := by
    have : (2 * Real.pi / s : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * s⁻¹ := by push_cast; rfl
    rw [this, log_ofReal_mul (by positivity) (inv_ne_zero hs3),
      log_inv _ (mem_slitPlane_iff_arg.1 hsl).1, sub_eq_add_neg]
  have hsum : ∑ n ∈ Icc 1 M, (-1) ^ (n + 1) * coeffS (n + 1) r h / (n * (n + 1) * s ^ n) =
      ∑ n ∈ range M, coeffE h (h - r * h) (n + 3) * n.factorial / s ^ (n + 1) -
        ∑ n ∈ range M, coeffE h h (n + 3) * n.factorial / s ^ (n + 1) := by
    rw [sum_Icc_one, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    have h3 := coeffE_sub hh r (n + 2)
    have h4 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have h5 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have h6 : (n : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast (n + 1).succ_ne_zero
    have h7 : (((n + 2).factorial : ℕ) : ℂ) = (n + 1 + 1) * ((n + 1) * n.factorial) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [← sub_div, ← sub_mul, h3, h7]
    push_cast
    field_simp
  have hmain : mainE h (h - r * h) s - mainE h h s + coneExp h r * Real.log (2 * Real.pi) =
      r * s * (log s - 1) + coneExp h r * log (2 * Real.pi / s) := by
    rw [hlog, mainE, mainE, coeffE_zero, coeffE_zero, coeffE_one hh, coeffE_one hh, coeffE_two hh,
      coeffE_two hh, coneExp]
    field_simp
    ring
  rw [← hmain, hsum, symbolLog, add_sub_assoc s]
  refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans ((add_le_add g1 g2).trans
    (le_of_eq (by rw [← add_div]))))
  congr 1
  ring

end GindikinRank
