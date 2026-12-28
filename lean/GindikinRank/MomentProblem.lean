/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.4, first question, in one variable:
a moment problem. For which `a, b, c` is `m_k = (a)_k (b)_k / (c)_k` the sequence of moments of a
positive measure on `[0, ∞)`? This file proves that it is not for `0 < c < a, b`, and not for
`-1 < a, b < 0 < c`. `GindikinRank.NormMeasure` applies this to the norm of Theorem 12.2.

Idea of the proof. Let `M(x) = ∫ e^{-xT}` be the Laplace transform of the measure. The moments grow
like `k!` times a power of `k`, so `M` is analytic for `x > -1`, and the recursion
`(c+k) m_{k+1} = (a+k)(b+k) m_k` says that `M` solves the hypergeometric equation
`x(1+x) M'' + (c + (a+b+1)x) M' + ab M = 0` near `0`, hence for all `x > 0`.
If `a, b > c`, then `A = x^c ((1+x) M' + (a+b-c) M)` satisfies `A' = -(a-c)(b-c) x^{c-1} M < 0` and
`A(0) = 0`, so `A ≤ -δ < 0` for `x ≥ 1`. It follows that `(1+x)^{a+b-c} M(x)` has derivative at most
`-δ/(1+x)` and tends to `-∞`, but `M > 0`. The second case is similar with `x^c (1+x)^{a+b+1-c} M'`.
-/
import GindikinRank.PivotGrowth
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Moments.MGFAnalytic

namespace GindikinRank

open Filter Topology MeasureTheory ProbabilityTheory Set

/-! ### The Laplace transform of a measure with these moments -/

section Laplace

variable {Ω : Type*} {_mΩ : MeasurableSpace Ω} {ν : Measure Ω} {T : Ω → ℝ} {a b c : ℝ}

/-- The hypotheses of the moment problem: `T ≥ 0`, all moments are finite and positive, and they
satisfy the recursion of `(a)_k (b)_k / (c)_k`. -/
structure HasHyperMoments (ν : Measure Ω) (T : Ω → ℝ) (a b c : ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ T ω
  integrable : ∀ k : ℕ, Integrable (fun ω => T ω ^ k) ν
  pos : ∀ k : ℕ, 0 < ∫ ω, T ω ^ k ∂ν
  step : ∀ k : ℕ, (c + k) * ∫ ω, T ω ^ (k + 1) ∂ν = (a + k) * (b + k) * ∫ ω, T ω ^ k ∂ν

namespace HasHyperMoments

variable (h : HasHyperMoments ν T a b c)
include h

lemma aemeasurable : AEMeasurable T ν := by
  simpa using (h.integrable 1).aemeasurable

/-- `∑ y^k m_{n+k}/k!` converges for `|y| < 1`. -/
lemma summable (hc : 0 < c) (n : ℕ) {y : ℝ} (hy : |y| < 1) :
    Summable fun k : ℕ => |y| ^ k / k.factorial * ∫ ω, T ω ^ (n + k) ∂ν := by
  rcases eq_or_ne y 0 with rfl | hy0
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    rw [abs_zero, zero_pow (by simpa using hk), zero_div, zero_mul]
  have hy1 : 0 < |y| := abs_pos.2 hy0
  have hf : ∀ k : ℕ, 0 < |y| ^ k / k.factorial * ∫ ω, T ω ^ (n + k) ∂ν := fun k =>
    mul_pos (by positivity) (h.pos _)
  refine summable_of_ratio_test_tendsto_lt_one hy (.of_forall fun k => (hf k).ne') ?_
  have h1 : ∀ k : ℕ, ‖|y| ^ (k + 1) / (k + 1).factorial * ∫ ω, T ω ^ (n + (k + 1)) ∂ν‖ /
      ‖|y| ^ k / k.factorial * ∫ ω, T ω ^ (n + k) ∂ν‖ =
      |y| * ((1 + (a + n - 1) / ((k : ℝ) + 1)) *
        ((1 + (b + n - 1) / ((k : ℝ) + 1)) / (1 + (c + n - 1) / ((k : ℝ) + 1)))) := fun k => by
    rw [Real.norm_of_nonneg (hf k).le, Real.norm_of_nonneg (hf (k + 1)).le]
    have h2 := h.step (n + k)
    have h3 := (h.pos (n + k)).ne'
    have h4 : c + ((n + k : ℕ) : ℝ) ≠ 0 := by positivity
    have h5 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h6 : (k : ℝ) + 1 + (c + n - 1) ≠ 0 := by
      push_cast at h4; intro h7; apply h4; linarith
    rw [← add_assoc, Nat.factorial_succ, eq_div_of_mul_eq h4 ((mul_comm _ _).trans h2)]
    push_cast at h4 ⊢
    rw [div_eq_iff (by positivity)]
    field_simp
    ring
  simp only [h1]
  have h2 : ∀ u : ℝ, Tendsto (fun k : ℕ => 1 + u / ((k : ℝ) + 1)) atTop (𝓝 1) := fun u => by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat u).comp (tendsto_add_atTop_nat 1)
      |>.const_add 1
  simpa using ((h2 _).mul ((h2 _).div (h2 _) one_ne_zero)).const_mul |y|

/-- `e^{yT}` is integrable for `y < 1`. -/
lemma integrable_exp (hc : 0 < c) {y : ℝ} (hy : y < 1) :
    Integrable (fun ω => Real.exp (y * T ω)) ν := by
  have h0 : ∀ y : ℝ, 0 ≤ y → y < 1 → Integrable (fun ω => Real.exp (y * T ω)) ν := by
    intro y hy0 hy1
    have hs := h.summable hc 0 (y := y) (by rwa [abs_of_nonneg hy0])
    simp only [zero_add, abs_of_nonneg hy0] at hs
    refine ⟨(h.aemeasurable.const_mul y).exp.aestronglyMeasurable, ?_⟩
    have h1 : ∀ ω, ‖Real.exp (y * T ω)‖ₑ =
        ∑' k : ℕ, ENNReal.ofReal (y ^ k / k.factorial * T ω ^ k) := fun ω => by
      have h2 := Real.summable_pow_div_factorial (y * T ω)
      rw [Real.enorm_of_nonneg (Real.exp_pos _).le, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div,
        ENNReal.ofReal_tsum_of_nonneg (fun k => by have := h.nonneg ω; positivity) h2]
      exact tsum_congr fun k => by rw [mul_pow]; ring_nf
    rw [HasFiniteIntegral]
    simp only [h1]
    rw [lintegral_tsum fun k => ((h.aemeasurable.pow_const k).const_mul _).ennreal_ofReal]
    have h2 : ∀ k : ℕ, ∫⁻ ω, ENNReal.ofReal (y ^ k / k.factorial * T ω ^ k) ∂ν =
        ENNReal.ofReal (y ^ k / k.factorial * ∫ ω, T ω ^ k ∂ν) := fun k => by
      rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
        ((h.integrable k).const_mul _) (.of_forall fun ω => by have := h.nonneg ω; positivity)]
    simp only [h2]
    exact hs.tsum_ofReal_lt_top
  rcases le_total 0 y with hy0 | hy0
  · exact h0 y hy0 hy
  · refine (h0 0 le_rfl one_pos).mono' (h.aemeasurable.const_mul y).exp.aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
    exact h.nonneg ω

lemma mem_interior (hc : 0 < c) {x : ℝ} (hx : -1 < x) :
    x ∈ interior (integrableExpSet (fun ω => -T ω) ν) := by
  refine interior_maximal (s := integrableExpSet (fun ω => -T ω) ν) (t := Ioi (-1))
    (fun x hx => ?_) isOpen_Ioi hx
  have h1 := h.integrable_exp hc (y := -x) (by linarith [mem_Ioi.1 hx])
  refine h1.congr (.of_forall fun ω => ?_)
  simp

/-- The integrals `∫ (-T)^n e^{-xT}` as power series near `0`. -/
lemma hasSum_laplace (hc : 0 < c) (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ => (-1) ^ (n + k) * x ^ k / k.factorial * ∫ ω, T ω ^ (n + k) ∂ν)
      (∫ ω, (-T ω) ^ n * Real.exp (x * -T ω) ∂ν) := by
  have h1 := hasSum_integral_of_summable_integral_norm (μ := ν)
    (F := fun (k : ℕ) ω => (-1) ^ (n + k) * x ^ k / k.factorial * T ω ^ (n + k))
    (fun k => (h.integrable (n + k)).const_mul _) ?_
  · convert h1 using 1
    · exact funext fun k => (integral_const_mul _ _).symm
    · refine integral_congr_ae (.of_forall fun ω => ?_)
      dsimp only
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
      exact tsum_congr fun k => by
        rw [show x * -T ω = -1 * x * T ω by ring, mul_pow, mul_pow, neg_pow (T ω), pow_add, pow_add]
        ring
  · refine (h.summable hc n hx).congr fun k => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    dsimp only
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ k.factorial),
      Real.norm_of_nonneg (pow_nonneg (h.nonneg ω) _)]

/-- The hypergeometric equation near `0`. -/
lemma ode_near (hc : 0 < c) {x : ℝ} (hx : |x| < 1) :
    x * (1 + x) * (∫ ω, (-T ω) ^ 2 * Real.exp (x * -T ω) ∂ν) +
      (c + (a + b + 1) * x) * (∫ ω, (-T ω) ^ 1 * Real.exp (x * -T ω) ∂ν) +
      a * b * (∫ ω, (-T ω) ^ 0 * Real.exp (x * -T ω) ∂ν) = 0 := by
  set m : ℕ → ℝ := fun k => ∫ ω, T ω ^ k ∂ν with hm
  set u : ℕ → ℝ := fun k => (-1) ^ k * x ^ k / k.factorial with hu
  have e0 : ∀ k : ℕ, (((k + 1).factorial : ℕ) : ℝ) = (k + 1) * k.factorial := fun k => by
    rw [Nat.factorial_succ]; push_cast; ring
  have h0 := h.hasSum_laplace hc 0 hx
  have h1 := h.hasSum_laplace hc 1 hx
  have h2 := h.hasSum_laplace hc 2 hx
  set E0 := ∫ ω, (-T ω) ^ 0 * Real.exp (x * -T ω) ∂ν
  set E1 := ∫ ω, (-T ω) ^ 1 * Real.exp (x * -T ω) ∂ν
  set E2 := ∫ ω, (-T ω) ^ 2 * Real.exp (x * -T ω) ∂ν
  -- the five series, indexed so that the term `k` carries `u k`
  have s0 : HasSum (fun k => u k * m k) E0 := h0.congr_fun fun k => by simp [hu, hm]
  have s1 : HasSum (fun k => -(u k * m (k + 1))) E1 := h1.congr_fun fun k => by
    simp only [hu, hm]; rw [add_comm 1 k, pow_succ]; ring
  have s1' : HasSum (fun k : ℕ => (k : ℝ) * u k * m k) (x * E1) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    refine (h1.mul_left x).congr_fun fun k => ?_
    simp only [hu, hm]
    rw [add_comm 1 k, e0]; push_cast
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have s2 : HasSum (fun k : ℕ => -((k : ℝ) * u k * m (k + 1))) (x * E2) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, neg_zero, sub_zero]
    refine (h2.mul_left x).congr_fun fun k => ?_
    simp only [hu, hm]
    rw [show 2 + k = k + 1 + 1 by ring, e0]; push_cast
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have s2' : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * u k * m k) (x ^ 2 * E2) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, zero_mul,
      Nat.cast_one, sub_self, mul_zero, add_zero, sub_zero]
    refine (h2.mul_left (x ^ 2)).congr_fun fun k => ?_
    simp only [hu, hm]
    rw [show 2 + k = k + 2 by ring, show k + 2 = k + 1 + 1 by ring, e0, e0]; push_cast
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    have : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp; ring
  have h3 := (((s2.add s2').add (s1.mul_left c)).add (s1'.mul_left (a + b + 1))).add
    (s0.mul_left (a * b))
  have h4 : x * (1 + x) * E2 + (c + (a + b + 1) * x) * E1 + a * b * E0 =
      x * E2 + x ^ 2 * E2 + c * E1 + (a + b + 1) * (x * E1) + a * b * E0 := by ring
  rw [h4]
  refine h3.unique (hasSum_zero.congr_fun fun k => ?_)
  have h5 := h.step k
  linear_combination -(u k) * h5

/-- The hypergeometric equation for all `x > -1`. -/
lemma ode (hc : 0 < c) {x : ℝ} (hx : -1 < x) :
    x * (1 + x) * (∫ ω, (-T ω) ^ 2 * Real.exp (x * -T ω) ∂ν) +
      (c + (a + b + 1) * x) * (∫ ω, (-T ω) ^ 1 * Real.exp (x * -T ω) ∂ν) +
      a * b * (∫ ω, (-T ω) ^ 0 * Real.exp (x * -T ω) ∂ν) = 0 := by
  set X : Ω → ℝ := fun ω => -T ω with hX
  set F : ℝ → ℝ := fun x => x * (1 + x) * iteratedDeriv 2 (mgf X ν) x +
      (c + (a + b + 1) * x) * iteratedDeriv 1 (mgf X ν) x +
      a * b * iteratedDeriv 0 (mgf X ν) x with hF
  have h1 : ∀ x : ℝ, -1 < x → F x = x * (1 + x) * (∫ ω, (-T ω) ^ 2 * Real.exp (x * -T ω) ∂ν) +
      (c + (a + b + 1) * x) * (∫ ω, (-T ω) ^ 1 * Real.exp (x * -T ω) ∂ν) +
      a * b * (∫ ω, (-T ω) ^ 0 * Real.exp (x * -T ω) ∂ν) := fun x hx => by
    have h2 := fun n => iteratedDeriv_mgf (X := X) (h.mem_interior hc hx) n
    simp only [hF, h2]
    rfl
  have h2 : AnalyticOnNhd ℝ F (Ioi (-1)) := fun x hx => by
    have h3 := fun n => analyticAt_iteratedDeriv_mgf (h.mem_interior hc hx) n
    have h4 : AnalyticAt ℝ (fun x : ℝ => x) x := analyticAt_id
    exact (((h4.mul (analyticAt_const.add h4)).mul (h3 2)).add
      ((analyticAt_const.add (analyticAt_const.mul h4)).mul (h3 1))).add
        (analyticAt_const.mul (h3 0))
  have h3 : F =ᶠ[𝓝 0] 0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with x hx
    rw [h1 x hx.1, h.ode_near hc (abs_lt.2 hx)]
    rfl
  rw [← h1 x hx]
  exact h2.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi
    (mem_Ioi.2 (by norm_num : (-1 : ℝ) < 0)) h3 hx

lemma laplace_pos (hc : 0 < c) {x : ℝ} (hx : -1 < x) :
    0 < ∫ ω, (-T ω) ^ 0 * Real.exp (x * -T ω) ∂ν := by
  have h1 : Integrable (fun ω => (-T ω) ^ 0 * Real.exp (x * -T ω)) ν :=
    (h.integrable_exp hc (y := -x) (by linarith)).congr (.of_forall fun ω => by simp)
  rw [integral_pos_iff_support_of_nonneg (fun ω => by simp only [pow_zero]; positivity) h1]
  have h2 : Function.support (fun ω => (-T ω) ^ 0 * Real.exp (x * -T ω)) = univ :=
    eq_univ_of_forall fun ω => by simp [(Real.exp_pos _).ne']
  rw [h2, pos_iff_ne_zero]
  intro h3
  have h4 := h.pos 0
  rw [Measure.measure_univ_eq_zero.1 h3] at h4
  simp at h4

lemma hasDerivAt_laplace (hc : 0 < c) (n : ℕ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun x => ∫ ω, (-T ω) ^ n * Real.exp (x * -T ω) ∂ν)
      (∫ ω, (-T ω) ^ (n + 1) * Real.exp (x * -T ω) ∂ν) x :=
  hasDerivAt_integral_pow_mul_exp_real (X := fun ω => -T ω) (h.mem_interior hc hx) n

end HasHyperMoments

end Laplace

/-! ### Two monotone quantities -/

/-- A function on `[1, ∞)` whose derivative is at most `-δ/(1+x)` is not bounded below by `0`. -/
lemma false_of_deriv_le {N N' : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hN : ∀ x, 1 ≤ x → HasDerivAt N (N' x) x) (hN' : ∀ x, 1 ≤ x → N' x ≤ -(δ / (1 + x)))
    (hpos : ∀ x, 1 ≤ x → 0 < N x) : False := by
  have h1 : AntitoneOn (fun x => N x + δ * Real.log (1 + x)) (Ici 1) := by
    have h2 : ∀ x : ℝ, 1 ≤ x → HasDerivAt (fun x => N x + δ * Real.log (1 + x))
        (N' x + δ * (1 / (1 + x))) x := fun x hx =>
      (hN x hx).add ((((hasDerivAt_id x).const_add 1).log (by simp only [id]; positivity)).const_mul
        δ)
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun x hx => (h2 x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
    · exact (h2 x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · have hx1 : (1 : ℝ) ≤ x := interior_subset hx
      rw [(h2 x hx1).deriv]
      have := hN' x hx1
      rw [mul_one_div]; linarith
  set K := (N 1 + δ * Real.log (1 + 1)) / δ with hK
  have h3 : (1 : ℝ) ≤ Real.exp |K| := Real.one_le_exp (abs_nonneg _)
  have h4 := h1 self_mem_Ici (mem_Ici.2 h3) h3
  have h5 := hpos _ h3
  have h6 : K ≤ Real.log (1 + Real.exp |K|) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_le_exp.2 (le_abs_self K)
    linarith
  have h7 : K * δ = N 1 + δ * Real.log (1 + 1) := div_mul_cancel₀ _ hδ.ne'
  have h8 := mul_le_mul_of_nonneg_left h6 hδ.le
  dsimp only at h4
  linarith

/-- A continuous function on `[0, ∞)` with value `0` at `0` and negative derivative on `(0, ∞)` is
at most its negative value at `1` for `x ≥ 1`. -/
lemma le_neg_of_deriv_neg {A A' : ℝ → ℝ} (h0 : A 0 = 0) (hA : ContinuousOn A (Ici 0))
    (hd : ∀ x, 0 < x → HasDerivAt A (A' x) x) (hA' : ∀ x, 0 < x → A' x < 0) :
    A 1 < 0 ∧ ∀ x, 1 ≤ x → A x ≤ A 1 := by
  have h1 : StrictAntiOn A (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hA fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x hx).deriv]; exact hA' x hx
  refine ⟨h0 ▸ h1 self_mem_Ici (mem_Ici.2 zero_le_one) one_pos, fun x hx => ?_⟩
  exact h1.antitoneOn (mem_Ici.2 zero_le_one) (mem_Ici.2 (zero_le_one.trans hx)) hx

lemma one_le_rpow_ratio {x c : ℝ} (hx : 1 ≤ x) (hc : 0 < c) : 1 ≤ x ^ (-c) * (1 + x) ^ c := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_neg hx0.le, ← div_eq_inv_mul, one_le_div (Real.rpow_pos_of_pos hx0 _)]
  gcongr
  linarith

section Main

variable {Ω : Type*} {_mΩ : MeasurableSpace Ω} {ν : Measure Ω} {T : Ω → ℝ} {a b c : ℝ}

/-- No positive measure on `[0, ∞)` has the moments `(a)_k (b)_k / (c)_k` if `0 < c < a, b`. -/
theorem HasHyperMoments.false_of_lt (h : HasHyperMoments ν T a b c) (hc : 0 < c) (ha : c < a)
    (hb : c < b) : False := by
  set M : ℕ → ℝ → ℝ := fun n x => ∫ ω, (-T ω) ^ n * Real.exp (x * -T ω) ∂ν with hM
  have hd : ∀ n x, -1 < x → HasDerivAt (M n) (M (n + 1) x) x := fun n x hx =>
    h.hasDerivAt_laplace hc n hx
  have hode : ∀ x, -1 < x →
      x * (1 + x) * M 2 x + (c + (a + b + 1) * x) * M 1 x + a * b * M 0 x = 0 :=
    fun x hx => h.ode hc hx
  have hpos : ∀ x, -1 < x → 0 < M 0 x := fun x hx => h.laplace_pos hc hx
  set A : ℝ → ℝ := fun x => x ^ c * ((1 + x) * M 1 x + (a + b - c) * M 0 x) with hA
  have hd1 : ∀ x, -1 < x → HasDerivAt (fun x => (1 + x) * M 1 x + (a + b - c) * M 0 x)
      (1 * M 1 x + (1 + x) * M 2 x + (a + b - c) * M 1 x) x := fun x hx =>
    (((hasDerivAt_id x).const_add 1).mul (hd 1 x hx)).add ((hd 0 x hx).const_mul _)
  have hA1 : ∀ x, 0 < x → HasDerivAt A (-((a - c) * (b - c)) * x ^ (c - 1) * M 0 x) x := by
    intro x hx
    have h1 := (Real.hasDerivAt_rpow_const (p := c) (.inl hx.ne')).mul (hd1 x (by linarith))
    refine h1.congr_deriv ?_
    have h2 : x ^ c = x ^ (c - 1) * x := by rw [← Real.rpow_add_one hx.ne']; ring_nf
    rw [h2]
    linear_combination x ^ (c - 1) * hode x (by linarith)
  obtain ⟨h1, h2⟩ := le_neg_of_deriv_neg (A := A) (by simp [hA, Real.zero_rpow hc.ne'])
    (fun x hx => ((Real.continuousAt_rpow_const _ _ (.inr hc.le)).mul
      (hd1 x (by linarith [mem_Ici.1 hx])).continuousAt).continuousWithinAt) hA1 fun x hx => by
        have h3 := hpos x (by linarith)
        have h4 : 0 < x ^ (c - 1) := Real.rpow_pos_of_pos hx _
        have h5 : 0 < (a - c) * (b - c) := mul_pos (by linarith) (by linarith)
        have h6 := mul_pos (mul_pos h5 h4) h3
        linarith
  refine false_of_deriv_le (N := fun x => (1 + x) ^ (a + b - c) * M 0 x)
    (N' := fun x => (1 + x) ^ (a + b - c - 1) * x ^ (-c) * A x) (neg_pos.2 h1) (fun x hx => ?_)
    (fun x hx => ?_)
    fun x hx => mul_pos (Real.rpow_pos_of_pos (by linarith) _) (hpos x (by linarith))
  · have hx1 : 0 < 1 + x := by linarith
    have hx0 : 0 < x := by linarith
    have h3 := (((hasDerivAt_id x).const_add 1).rpow_const (p := a + b - c)
      (.inl hx1.ne')).mul (hd 0 x (by linarith))
    refine h3.congr_deriv ?_
    have h4 : (1 + x) ^ (a + b - c) = (1 + x) ^ (a + b - c - 1) * (1 + x) := by
      rw [← Real.rpow_add_one hx1.ne']; ring_nf
    have h5 : x ^ (-c) * x ^ c = 1 := by rw [← Real.rpow_add hx0]; simp
    simp only [id, h4, hA]
    linear_combination -((1 + x) ^ (a + b - c - 1) * ((1 + x) * M 1 x + (a + b - c) * M 0 x)) * h5
  · have hx1 : 0 < 1 + x := by linarith
    have hx0 : 0 < x := by linarith
    have h3 : (1 + x)⁻¹ ≤ (1 + x) ^ (a + b - c - 1) * x ^ (-c) := by
      have h4 : (1 + x) ^ (a + b - c - 1) =
          (1 + x)⁻¹ * (1 + x) ^ (a + b - 2 * c) * (1 + x) ^ c := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hx1, ← Real.rpow_add hx1]; ring_nf
      have h5 : 1 ≤ (1 + x) ^ (a + b - 2 * c) := Real.one_le_rpow (by linarith) (by linarith)
      have h6 := one_le_rpow_ratio hx hc
      calc (1 + x)⁻¹ = (1 + x)⁻¹ * 1 * 1 := by ring
        _ ≤ (1 + x)⁻¹ * (1 + x) ^ (a + b - 2 * c) * (x ^ (-c) * (1 + x) ^ c) := by gcongr
        _ = _ := by rw [h4]; ring
    have h4 := h2 x hx
    calc (1 + x) ^ (a + b - c - 1) * x ^ (-c) * A x
        ≤ (1 + x) ^ (a + b - c - 1) * x ^ (-c) * A 1 := by gcongr
      _ ≤ (1 + x)⁻¹ * A 1 := mul_le_mul_of_nonpos_right h3 h1.le
      _ = _ := by ring

/-- No positive measure on `[0, ∞)` has the moments `(a)_k (b)_k / (c)_k` if `a + b ≤ 0 < c` and
`ab > 0`, that is, if `a` and `b` are both negative. For `-1 < a, b < 0` all these numbers are
positive, so this does not follow from their signs. -/
theorem HasHyperMoments.false_of_neg (h : HasHyperMoments ν T a b c) (hc : 0 < c) (hab : 0 < a * b)
    (hs : a + b ≤ 0) : False := by
  set M : ℕ → ℝ → ℝ := fun n x => ∫ ω, (-T ω) ^ n * Real.exp (x * -T ω) ∂ν with hM
  have hd : ∀ n x, -1 < x → HasDerivAt (M n) (M (n + 1) x) x := fun n x hx =>
    h.hasDerivAt_laplace hc n hx
  have hode : ∀ x, -1 < x →
      x * (1 + x) * M 2 x + (c + (a + b + 1) * x) * M 1 x + a * b * M 0 x = 0 :=
    fun x hx => h.ode hc hx
  have hpos : ∀ x, -1 < x → 0 < M 0 x := fun x hx => h.laplace_pos hc hx
  set p := a + b + 1 - c with hp
  set A : ℝ → ℝ := fun x => x ^ c * ((1 + x) ^ p * M 1 x) with hA
  have hd1 : ∀ x, -1 < x → HasDerivAt (fun x => (1 + x) ^ p * M 1 x)
      (1 * p * (1 + x) ^ (p - 1) * M 1 x + (1 + x) ^ p * M 2 x) x := fun x hx =>
    (((hasDerivAt_id x).const_add 1).rpow_const (.inl (by simp only [id]; linarith))).mul
      (hd 1 x hx)
  have hA1 : ∀ x, 0 < x →
      HasDerivAt A (-(a * b) * (x ^ (c - 1) * (1 + x) ^ (p - 1)) * M 0 x) x := by
    intro x hx
    have hx1 : 0 < 1 + x := by linarith
    have h1 := (Real.hasDerivAt_rpow_const (p := c) (.inl hx.ne')).mul (hd1 x (by linarith))
    refine h1.congr_deriv ?_
    have h2 : x ^ c = x ^ (c - 1) * x := by rw [← Real.rpow_add_one hx.ne']; ring_nf
    have h3 : (1 + x) ^ p = (1 + x) ^ (p - 1) * (1 + x) := by
      rw [← Real.rpow_add_one hx1.ne']; ring_nf
    rw [h2, h3]
    linear_combination x ^ (c - 1) * (1 + x) ^ (p - 1) * hode x (by linarith) +
      x ^ (c - 1) * (1 + x) ^ (p - 1) * x * M 1 x * hp
  obtain ⟨h1, h2⟩ := le_neg_of_deriv_neg (A := A) (by simp [hA, Real.zero_rpow hc.ne'])
    (fun x hx => ((Real.continuousAt_rpow_const _ _ (.inr hc.le)).mul
      (hd1 x (by linarith [mem_Ici.1 hx])).continuousAt).continuousWithinAt) hA1 fun x hx => by
        have h3 := hpos x (by linarith)
        have h4 : 0 < x ^ (c - 1) := Real.rpow_pos_of_pos hx _
        have h5 : 0 < (1 + x) ^ (p - 1) := Real.rpow_pos_of_pos (by linarith) _
        have h6 := mul_pos (mul_pos hab (mul_pos h4 h5)) h3
        linarith
  refine false_of_deriv_le (N := M 0) (N' := M 1) (neg_pos.2 h1) (fun x hx => hd 0 x (by linarith))
    (fun x hx => ?_) fun x hx => hpos x (by linarith)
  have hx1 : 0 < 1 + x := by linarith
  have hx0 : 0 < x := by linarith
  have h3 : (1 + x)⁻¹ ≤ x ^ (-c) * (1 + x) ^ (-p) := by
    have h4 : (1 + x) ^ (-p) = (1 + x)⁻¹ * (1 + x) ^ (-(a + b)) * (1 + x) ^ c := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx1, ← Real.rpow_add hx1, hp]; ring_nf
    have h5 : 1 ≤ (1 + x) ^ (-(a + b)) := Real.one_le_rpow (by linarith) (by linarith)
    have h6 := one_le_rpow_ratio hx hc
    calc (1 + x)⁻¹ = (1 + x)⁻¹ * 1 * 1 := by ring
      _ ≤ (1 + x)⁻¹ * (1 + x) ^ (-(a + b)) * (x ^ (-c) * (1 + x) ^ c) := by gcongr
      _ = _ := by rw [h4]; ring
  have h4 : M 1 x = x ^ (-c) * (1 + x) ^ (-p) * A x := by
    have h5 : x ^ (-c) * x ^ c = 1 := by rw [← Real.rpow_add hx0]; simp
    have h6 : (1 + x) ^ (-p) * (1 + x) ^ p = 1 := by rw [← Real.rpow_add hx1]; simp
    simp only [hA]
    linear_combination -(M 1 x) * h5 - (x ^ (-c) * x ^ c) * M 1 x * h6
  rw [h4]
  calc x ^ (-c) * (1 + x) ^ (-p) * A x ≤ x ^ (-c) * (1 + x) ^ (-p) * A 1 := by
        have := h2 x hx
        gcongr
    _ ≤ (1 + x)⁻¹ * A 1 := mul_le_mul_of_nonpos_right h3 h1.le
    _ = _ := by ring

end Main

end GindikinRank
