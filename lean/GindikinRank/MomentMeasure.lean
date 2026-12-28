/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.4, first question, in one variable:
for `0 < a ≤ c` and `0 < b` the numbers `(a)_k (b)_k / (c)_k` are the moments of a probability
measure on `[0, ∞)`. It is the law of a product of two independent variables, one with the gamma
law of shape `b` and one with the beta law of parameters `a` and `c - a` (or the constant `1` if
`a = c`).
-/
import GindikinRank.PivotGrowth
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Distributions.Gamma

namespace GindikinRank

open MeasureTheory ProbabilityTheory Set

/-- `ν` is a probability measure on `[0, ∞)` with the moments `m k`. -/
structure HasMoments (ν : Measure ℝ) (m : ℕ → ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  nonneg : ∀ᵐ t ∂ν, 0 ≤ t
  integrable : ∀ k : ℕ, Integrable (fun t => t ^ k) ν
  moment : ∀ k : ℕ, ∫ t, t ^ k ∂ν = m k

/-- A density `f` with `t^k f(t) = m_k g_k(t)` for probability densities `g_k`. -/
lemma hasMoments_withDensity {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ} {m : ℕ → ℝ} (hf : Measurable f)
    (hf0 : ∀ t, 0 ≤ f t) (hneg : ∀ t, t < 0 → f t = 0)
    (hg : ∀ k, ∫⁻ t, ENNReal.ofReal (g k t) = 1) (hgm : ∀ k, Measurable (g k)) (hm : ∀ k, 0 ≤ m k)
    (hm0 : m 0 = 1) (h : ∀ k t, t ^ k * f t = m k * g k t) :
    HasMoments (volume.withDensity fun t => ENNReal.ofReal (f t)) m := by
  have h0 : ∀ᵐ t ∂volume.withDensity fun t => ENNReal.ofReal (f t), 0 ≤ t := by
    rw [ae_withDensity_iff hf.ennreal_ofReal]
    refine .of_forall fun t ht => ?_
    by_contra! h1
    exact ht (by rw [hneg t h1, ENNReal.ofReal_zero])
  have hpow : ∀ k : ℕ, Measurable fun t : ℝ => t ^ k := fun k => measurable_id.pow_const k
  have h1 : ∀ k : ℕ, ∫⁻ t, ENNReal.ofReal (t ^ k)
      ∂volume.withDensity (fun t => ENNReal.ofReal (f t)) = ENNReal.ofReal (m k) := fun k => by
    rw [lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal
      (hpow k).ennreal_ofReal]
    have h2 : ∀ t, ((fun t => ENNReal.ofReal (f t)) * fun t => ENNReal.ofReal (t ^ k)) t =
        ENNReal.ofReal (m k) * ENNReal.ofReal (g k t) := fun t => by
      rw [← ENNReal.ofReal_mul (hm k), ← h k t, Pi.mul_apply, ← ENNReal.ofReal_mul (hf0 t),
        mul_comm]
    simp only [h2]
    rw [lintegral_const_mul _ (hgm k).ennreal_ofReal, hg k, mul_one]
  have h2 : ∀ k : ℕ, Integrable (fun t => t ^ k)
      (volume.withDensity fun t => ENNReal.ofReal (f t)) := fun k => by
    refine ⟨(hpow k).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (h0.mono fun t ht => pow_nonneg ht k), h1]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨?_⟩, h0, h2, fun k => ?_⟩
  · have := h1 0
    simpa [hm0] using this
  · rw [integral_eq_lintegral_of_nonneg_ae (h0.mono fun t ht => pow_nonneg ht k) (h2 k).1, h1,
      ENNReal.toReal_ofReal (hm k)]

lemma rising_pos {t : ℝ} (ht : 0 < t) (k : ℕ) : 0 < rising t k := by
  rw [rising_eq_prod]; exact Finset.prod_pos fun a _ => by positivity

lemma rising_mul_Gamma {t : ℝ} (ht : 0 < t) (k : ℕ) :
    rising t k * Real.Gamma t = Real.Gamma (t + k) := by
  induction k with
  | zero => simp [rising_eq_prod]
  | succ k ih =>
    have h1 : t + k ≠ 0 := by positivity
    rw [rising_eq_prod] at ih ⊢
    rw [Finset.prod_range_succ, mul_right_comm, ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one h1, mul_comm]

/-- The moments of the gamma law of shape `b` and rate `1` are `(b)_k`. -/
lemma hasMoments_gamma {b : ℝ} (hb : 0 < b) : HasMoments (gammaMeasure b 1) (rising b) := by
  have h0 : ∀ k : ℕ, 0 < b + k := fun k => by positivity
  refine hasMoments_withDensity (g := fun k => gammaPDFReal (b + k) 1) (measurable_gammaPDFReal b 1)
    (gammaPDFReal_nonneg hb one_pos) (fun t ht => ?_)
    (fun k => lintegral_gammaPDF_eq_one (h0 k) one_pos) (fun k => measurable_gammaPDFReal _ _)
    (fun k => (rising_pos hb k).le) (by simp [rising_eq_prod]) fun k t => ?_
  · rw [gammaPDFReal, ite_eq_right (not_le.2 ht)]
  · rw [gammaPDFReal, gammaPDFReal]
    split_ifs with ht
    · have h1 := Real.Gamma_pos_of_pos hb
      have h2 := rising_pos hb k
      rw [← rising_mul_Gamma hb k]
      simp only [Real.one_rpow]
      rcases ht.eq_or_lt with rfl | ht'
      · rcases k.eq_zero_or_pos with rfl | hk
        · simp [rising_eq_prod]
        · have h3 : (0 : ℝ) ^ (b + k - 1) = 0 := by
            have h4 : (1 : ℝ) ≤ k := by exact_mod_cast hk
            exact Real.zero_rpow (by linarith)
          simp [h3, hk.ne']
      · rw [show b + k - 1 = (b - 1) + k by ring, Real.rpow_add ht', Real.rpow_natCast]
        field_simp
    · simp

/-- The moments of the beta law with parameters `a` and `e` are `(a)_k / (a + e)_k`. -/
lemma hasMoments_beta {a e : ℝ} (ha : 0 < a) (he : 0 < e) :
    HasMoments (betaMeasure a e) fun k => rising a k / rising (a + e) k := by
  have h0 : ∀ k : ℕ, 0 < a + k := fun k => by positivity
  have h3 : ∀ {u : ℝ}, 0 < u → ∀ t, 0 ≤ betaPDFReal u e t := fun hu t => by
    by_cases ht : 0 < t ∧ t < 1
    · exact (betaPDFReal_pos ht.1 ht.2 hu he).le
    · rw [betaPDFReal, ite_eq_right ht]
  refine hasMoments_withDensity (g := fun k => betaPDFReal (a + k) e) (measurable_betaPDFReal a e)
    (h3 ha) (fun t ht => ?_)
    (fun k => lintegral_betaPDF_eq_one (h0 k) he) (fun k => measurable_betaPDFReal _ _)
    (fun k => (div_pos (rising_pos ha k) (rising_pos (by positivity) k)).le)
    (by simp [rising_eq_prod]) fun k t => ?_
  · rw [betaPDFReal, ite_eq_right fun h => absurd h.1 (not_lt.2 ht.le)]
  · rw [betaPDFReal, betaPDFReal]
    split_ifs with ht
    · have h1 := Real.Gamma_pos_of_pos ha
      have h2 := Real.Gamma_pos_of_pos he
      have h4 := Real.Gamma_pos_of_pos (add_pos ha he)
      have h5 := rising_pos ha k
      have h6 := rising_pos (add_pos ha he) k
      have h7 : a + k + e = a + e + k := by ring
      rw [beta, beta, h7, ← rising_mul_Gamma ha k, ← rising_mul_Gamma (add_pos ha he) k,
        show a + k - 1 = (a - 1) + k by ring, Real.rpow_add ht.1, Real.rpow_natCast]
      field_simp
    · simp

/-- The product of independent variables multiplies the moments. -/
lemma HasMoments.mul {ν₁ ν₂ : Measure ℝ} {m₁ m₂ : ℕ → ℝ} (h1 : HasMoments ν₁ m₁)
    (h2 : HasMoments ν₂ m₂) :
    HasMoments ((ν₁.prod ν₂).map fun q => q.1 * q.2) fun k => m₁ k * m₂ k := by
  have := h1.prob
  have := h2.prob
  have hm : Measurable fun q : ℝ × ℝ => q.1 * q.2 := measurable_fst.mul measurable_snd
  have hpow : ∀ k : ℕ, Measurable fun t : ℝ => t ^ k := fun k => measurable_id.pow_const k
  have h3 : ∀ k : ℕ, Integrable (fun q : ℝ × ℝ => q.1 ^ k * q.2 ^ k) (ν₁.prod ν₂) := fun k =>
    (h1.integrable k).mul_prod (h2.integrable k)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_,
    fun k => ?_, fun k => ?_⟩
  · rw [ae_map_iff hm.aemeasurable measurableSet_Ici]
    have h4 : ∀ᵐ q ∂ν₁.prod ν₂, 0 ≤ q.1 := Measure.quasiMeasurePreserving_fst.ae h1.nonneg
    have h5 : ∀ᵐ q ∂ν₁.prod ν₂, 0 ≤ q.2 := Measure.quasiMeasurePreserving_snd.ae h2.nonneg
    filter_upwards [h4, h5] with q h6 h7 using mul_nonneg h6 h7
  · rw [integrable_map_measure (hpow k).aestronglyMeasurable hm.aemeasurable]
    exact (h3 k).congr (.of_forall fun q => (mul_pow _ _ _).symm)
  · rw [integral_map hm.aemeasurable (hpow k).aestronglyMeasurable]
    simp only [mul_pow]
    rw [integral_prod_mul (fun t : ℝ => t ^ k) fun t : ℝ => t ^ k, h1.moment, h2.moment]

/-- For `0 < a ≤ c` and `0 < b` there is a probability measure on `[0, ∞)` with the moments
`(a)_k (b)_k / (c)_k`. -/
theorem exists_hasMoments {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    ∃ ν : Measure ℝ, HasMoments ν fun k => rising a k * rising b k / rising c k := by
  rcases hac.eq_or_lt with rfl | hac
  · have h1 : (fun k => rising a k * rising b k / rising a k) = rising b := funext fun k => by
      have := rising_pos ha k
      field_simp
    rw [h1]
    exact ⟨_, hasMoments_gamma hb⟩
  · have h1 : (fun k => rising a k * rising b k / rising c k) =
        fun k => rising b k * (rising a k / rising (a + (c - a)) k) := funext fun k => by
      rw [add_sub_cancel]; ring
    rw [h1]
    exact ⟨_, (hasMoments_gamma hb).mul (hasMoments_beta ha (sub_pos.2 hac))⟩

end GindikinRank
