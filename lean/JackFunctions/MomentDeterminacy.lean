/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3, for the proof of Corollary 12.4: a
law on the line with exponential moments is determined by its moments.

* `map_eq_of_moments`: two finite measures and two real variables with exponential moments near `0`
  and with the same moments have the same distribution.
* `integral_comp_mul_eq_zero`: if `∫ X^k ψ = 0` for all `k`, then `∫ h(X) ψ = 0`, for functions `ψ`
  that can change sign.
* `ae_eq_zero_of_integral_mul_mul_eq_zero`: a function on a product is zero if its integrals against
  products of continuous functions are zero.
-/
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

namespace JackFunctions

open MeasureTheory ProbabilityTheory Filter Topology

/-- A law with exponential moments near `0` is determined by its moments. -/
theorem map_eq_of_moments {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {Q : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure Q] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y Q)
    (hX0 : (0 : ℝ) ∈ interior (integrableExpSet X P))
    (hY0 : (0 : ℝ) ∈ interior (integrableExpSet Y Q))
    (h : ∀ n : ℕ, ∫ ω, X ω ^ n ∂P = ∫ ω, Y ω ^ n ∂Q) : P.map X = Q.map Y := by
  set S : Set ℂ := {z | z.re ∈ interior (integrableExpSet X P) ∩ interior (integrableExpSet Y Q)}
  have hS : Convex ℝ S := (convex_integrableExpSet.interior.inter
    convex_integrableExpSet.interior).linear_preimage Complex.reLm
  have h0 : ((0 : ℝ) : ℂ).re ∈ interior (integrableExpSet X P) := by simpa using hX0
  have h0' : ((0 : ℝ) : ℂ).re ∈ interior (integrableExpSet Y Q) := by simpa using hY0
  have h1 : AnalyticOnNhd ℂ (complexMGF X P) S := fun z hz => analyticAt_complexMGF hz.1
  have h2 : AnalyticOnNhd ℂ (complexMGF Y Q) S := fun z hz => analyticAt_complexMGF hz.2
  have hd : ∀ n : ℕ, iteratedDeriv n (complexMGF X P) ((0 : ℝ) : ℂ) =
      iteratedDeriv n (complexMGF Y Q) ((0 : ℝ) : ℂ) := fun n => by
    rw [iteratedDeriv_complexMGF h0, iteratedDeriv_complexMGF h0']
    have h3 := congrArg (fun x : ℝ => (x : ℂ)) (h n)
    simp only [← integral_complex_ofReal] at h3
    simpa using h3
  have h3 : complexMGF X P =ᶠ[𝓝 ((0 : ℝ) : ℂ)] complexMGF Y Q := by
    have h4 := (h1 _ ⟨h0, h0'⟩).hasFPowerSeriesAt
    have h5 := (h2 _ ⟨h0, h0'⟩).hasFPowerSeriesAt
    simp only [hd] at h4
    have h6 := h4.sub h5
    rw [sub_self] at h6
    exact h6.eventually_eq_zero.mono fun z hz => sub_eq_zero.1 hz
  have h4 := h1.eqOn_of_preconnected_of_eventuallyEq h2 hS.isPreconnected ⟨h0, h0'⟩ h3
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h5 : complexMGF X P (t * Complex.I) = complexMGF Y Q (t * Complex.I) :=
    h4 (by simpa [S] using ⟨hX0, hY0⟩)
  rwa [complexMGF_mul_I hX, complexMGF_mul_I hY] at h5

/-! ### Densities that can change sign -/

section Sign

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ψ u : Ω → ℝ}

/-- The measure with density `ψ⁺`. -/
noncomputable def posM (P : Measure Ω) (ψ : Ω → ℝ) : Measure Ω :=
  P.withDensity fun ω => ENNReal.ofReal (ψ ω)

lemma isFiniteMeasure_posM (hψ : Integrable ψ P) : IsFiniteMeasure (posM P ψ) :=
  isFiniteMeasure_withDensity_ofReal hψ.2

lemma integrable_posM (hψ : AEMeasurable ψ P) (hu : AEStronglyMeasurable u P)
    (h : Integrable (fun ω => u ω * ψ ω) P) : Integrable u (posM P ψ) := by
  rw [posM, integrable_withDensity_iff_integrable_smul₀' hψ.ennreal_ofReal (by simp)]
  refine h.mono ((hψ.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable).smul hu)
    (.of_forall fun ω => ?_)
  rw [ENNReal.toReal_ofReal', smul_eq_mul, norm_mul, norm_mul, mul_comm]
  gcongr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

lemma integral_posM (hψ : AEMeasurable ψ P) :
    ∫ ω, u ω ∂(posM P ψ) = ∫ ω, max (ψ ω) 0 * u ω ∂P := by
  rw [posM, integral_withDensity_eq_integral_toReal_smul₀ hψ.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]

lemma integrable_max_mul (hψ : AEMeasurable ψ P) (hu : AEStronglyMeasurable u P)
    (h : Integrable (fun ω => u ω * ψ ω) P) : Integrable (fun ω => max (ψ ω) 0 * u ω) P := by
  have h1 := integrable_posM hψ hu h
  rw [posM, integrable_withDensity_iff_integrable_smul₀' hψ.ennreal_ofReal (by simp)] at h1
  simpa only [ENNReal.toReal_ofReal', smul_eq_mul] using h1

/-- `∫ u ψ⁺ - ∫ u ψ⁻ = ∫ u ψ`. -/
lemma integral_posM_sub (hψ : AEMeasurable ψ P) (hu : AEStronglyMeasurable u P)
    (h : Integrable (fun ω => u ω * ψ ω) P) :
    ∫ ω, u ω ∂(posM P ψ) - ∫ ω, u ω ∂(posM P fun ω => -ψ ω) = ∫ ω, u ω * ψ ω ∂P := by
  have h' : Integrable (fun ω => u ω * -ψ ω) P :=
    h.neg.congr (.of_forall fun ω => neg_mul_eq_mul_neg _ _)
  rw [integral_posM hψ, integral_posM (ψ := fun ω => -ψ ω) hψ.neg,
    ← integral_sub (integrable_max_mul hψ hu h)
      (integrable_max_mul (ψ := fun ω => -ψ ω) hψ.neg hu h')]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  change max (ψ ω) 0 * u ω - max (-ψ ω) 0 * u ω = u ω * ψ ω
  rcases le_total 0 (ψ ω) with h1 | h1
  · rw [max_eq_left h1, max_eq_right (neg_nonpos.2 h1)]; ring
  · rw [max_eq_right h1, max_eq_left (neg_nonneg.2 h1)]; ring

/-- If `∫ X^k ψ = 0` for all `k` and `e^{t X} ψ` is integrable for `|t| < δ`, then `∫ h(X) ψ = 0`
for every measurable `h` for which the integral exists. -/
theorem integral_comp_mul_eq_zero {X : Ω → ℝ} (hX : Measurable X)
    (hψ : Integrable ψ P) {δ : ℝ} (hδ : 0 < δ)
    (hexp : ∀ t : ℝ, |t| < δ → Integrable (fun ω => Real.exp (t * X ω) * ψ ω) P)
    (hpow : ∀ k : ℕ, Integrable (fun ω => X ω ^ k * ψ ω) P)
    (h0 : ∀ k : ℕ, ∫ ω, X ω ^ k * ψ ω ∂P = 0) {h : ℝ → ℝ} (hh : Measurable h)
    (hi : Integrable (fun ω => h (X ω) * ψ ω) P) : ∫ ω, h (X ω) * ψ ω ∂P = 0 := by
  have hψ' := hψ.neg
  have hm := hψ.aemeasurable
  have := isFiniteMeasure_posM hψ
  have : IsFiniteMeasure (posM P fun ω => -ψ ω) := isFiniteMeasure_posM hψ'
  have hme : ∀ g : ℝ → ℝ, Measurable g → AEStronglyMeasurable (fun ω => g (X ω)) P :=
    fun g hg => (hg.comp hX).aestronglyMeasurable
  have hneg : ∀ v : Ω → ℝ, Integrable (fun ω => v ω * ψ ω) P →
      Integrable (fun ω => v ω * -ψ ω) P := fun v hv =>
      hv.neg.congr (.of_forall fun ω => neg_mul_eq_mul_neg _ _)
  have hint : ∀ χ : Ω → ℝ, AEMeasurable χ P →
      (∀ t : ℝ, |t| < δ → Integrable (fun ω => Real.exp (t * X ω) * χ ω) P) →
      (0 : ℝ) ∈ interior (integrableExpSet X (posM P χ)) := fun χ hχ h1 => by
    refine mem_interior.2 ⟨Set.Ioo (-δ) δ, fun t ht => ?_, isOpen_Ioo, by simpa using hδ⟩
    exact integrable_posM hχ (hme (fun x => Real.exp (t * x)) (by fun_prop))
      (h1 t (abs_lt.2 ht))
  have h1 : (posM P ψ).map X = (posM P fun ω => -ψ ω).map X := by
    refine map_eq_of_moments hX.aemeasurable hX.aemeasurable (hint ψ hm hexp)
      (hint _ hm.neg fun t ht => hneg _ (hexp t ht)) fun n => ?_
    rw [← sub_eq_zero, integral_posM_sub hm (hme (fun x => x ^ n) (by fun_prop)) (hpow n), h0]
  rw [← integral_posM_sub hm (hme h hh) hi, sub_eq_zero,
    ← integral_map hX.aemeasurable hh.aestronglyMeasurable, h1,
    integral_map hX.aemeasurable hh.aestronglyMeasurable]

end Sign

/-- A function on a product is zero if its integrals against products of bounded continuous
functions are zero. -/
theorem ae_eq_zero_of_integral_mul_mul_eq_zero {Z T : Type*} [TopologicalSpace Z]
    [TopologicalSpace T] [MeasurableSpace Z] [MeasurableSpace T] [BorelSpace Z] [BorelSpace T]
    [HasOuterApproxClosed Z] [HasOuterApproxClosed T] {P : Measure (Z × T)} {ψ : Z × T → ℝ}
    (hψ : Integrable ψ P)
    (h : ∀ (f : BoundedContinuousFunction Z ℝ) (g : BoundedContinuousFunction T ℝ),
      ∫ p, f p.1 * g p.2 * ψ p ∂P = 0) : ψ =ᵐ[P] 0 := by
  have hm := hψ.aemeasurable
  have := isFiniteMeasure_posM hψ
  have : IsFiniteMeasure (posM P fun ω => -ψ ω) := isFiniteMeasure_posM hψ.neg
  have h1 : posM P ψ = posM P fun ω => -ψ ω := by
    refine Measure.ext_of_integral_mul_boundedContinuousFunction fun f g => ?_
    have h2 : Measurable fun p : Z × T => f p.1 * g p.2 :=
      (f.continuous.measurable.comp measurable_fst).mul
        (g.continuous.measurable.comp measurable_snd)
    rw [← sub_eq_zero, integral_posM_sub hm h2.aestronglyMeasurable, h]
    refine hψ.bdd_mul (c := ‖f‖ * ‖g‖) h2.aestronglyMeasurable (.of_forall fun p => ?_)
    rw [norm_mul]
    exact mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  refine hψ.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => ?_
  have h2 : ∀ p, s.indicator (fun _ => (1 : ℝ)) p * ψ p = s.indicator ψ p := fun p => by
    by_cases hp : p ∈ s <;> simp [hp]
  have h3 : AEStronglyMeasurable (s.indicator fun _ => (1 : ℝ)) P :=
    (measurable_const.indicator hs).aestronglyMeasurable
  have h4 := integral_posM_sub hm h3 (by simpa only [h2] using hψ.indicator hs)
  rw [h1, sub_self] at h4
  simp only [h2] at h4
  rw [← integral_indicator hs, ← h4]

end JackFunctions
