/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3, for the measure at `s = j D`:
integration by parts for products of gamma laws.

If `G` and its derivative `∂_o G` along the coordinate `o` grow at most polynomially, then
`∫ (x_o ∂_o G + (a - x_o) G) dν = 0` for the product `ν` of gamma laws of shape `a > 0`
(`integral_byParts`).
-/
import GindikinRank.MomentMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Algebra.MvPolynomial.Eval

namespace JackFunctions

open Finset MeasureTheory ProbabilityTheory Filter Topology GindikinRank

variable {a : ℝ} {n : ℕ}

/-! ### One variable -/

/-- The gamma law through its density on `(0, ∞)`. -/
lemma gammaMeasure_eq (a : ℝ) : gammaMeasure a 1 = (volume.restrict (Set.Ioi 0)).withDensity
    fun x => ENNReal.ofReal (1 / Real.Gamma a * (x ^ (a - 1) * Real.exp (-x))) := by
  rw [gammaMeasure, ← withDensity_indicator measurableSet_Ioi]
  refine withDensity_congr_ae ?_
  have h2 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [h2] with x hx
  change ENNReal.ofReal (gammaPDFReal a 1 x) = _
  rw [gammaPDFReal]
  by_cases h : 0 < x
  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h), ite_eq_left h.le, Real.one_rpow, one_mul,
      mul_assoc]
  · rw [Set.indicator_of_notMem (by simpa using h),
      ite_eq_right fun h1 => h (lt_of_le_of_ne h1 (Ne.symm hx)), ENNReal.ofReal_zero]

lemma measurable_gammaDensity (a : ℝ) : Measurable fun x : ℝ =>
    ENNReal.ofReal (1 / Real.Gamma a * (x ^ (a - 1) * Real.exp (-x))) := by
  fun_prop

lemma toReal_gammaDensity (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    (ENNReal.ofReal (1 / Real.Gamma a * (x ^ (a - 1) * Real.exp (-x)))).toReal =
      1 / Real.Gamma a * (x ^ (a - 1) * Real.exp (-x)) := by
  have := Real.Gamma_pos_of_pos ha
  exact ENNReal.toReal_ofReal (by positivity)

lemma integral_gamma (ha : 0 < a) (φ : ℝ → ℝ) : ∫ x, φ x ∂(gammaMeasure a 1) =
    1 / Real.Gamma a * ∫ x in Set.Ioi 0, x ^ (a - 1) * Real.exp (-x) * φ x := by
  rw [gammaMeasure_eq a, integral_withDensity_eq_integral_toReal_smul (measurable_gammaDensity a)
    (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [toReal_gammaDensity ha hx, smul_eq_mul, mul_assoc]

lemma integrableOn_of_gamma (ha : 0 < a) {φ : ℝ → ℝ} (h : Integrable φ (gammaMeasure a 1)) :
    IntegrableOn (fun x => x ^ (a - 1) * Real.exp (-x) * φ x) (Set.Ioi 0) := by
  rw [gammaMeasure_eq a, integrable_withDensity_iff_integrable_smul' (measurable_gammaDensity a)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  refine (h.const_mul (Real.Gamma a)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have := (Real.Gamma_pos_of_pos ha).ne'
  rw [toReal_gammaDensity ha hx, smul_eq_mul]
  field_simp

lemma integrable_one_add_abs_pow (ha : 0 < a) (m : ℕ) :
    Integrable (fun x : ℝ => (1 + |x|) ^ m) (gammaMeasure a 1) := by
  have h1 : (fun x : ℝ => (1 + |x|) ^ m) = fun x => ∑ k ∈ range (m + 1),
      ((m.choose k : ℕ) : ℝ) * ‖x ^ (m - k)‖ := by
    funext x
    rw [add_pow]
    exact sum_congr rfl fun k _ => by
      rw [one_pow, one_mul, mul_comm, norm_pow, Real.norm_eq_abs]
  rw [h1]
  exact integrable_finsetSum _ fun k _ => (((hasMoments_gamma ha).integrable _).norm).const_mul _

/-- Integration by parts in one variable. -/
lemma integral_byParts_one (ha : 0 < a) {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) {C : ℝ}
    {m : ℕ} (h0 : ∀ t, |g t| ≤ C * (1 + |t|) ^ m) (h1 : ∀ t, |g' t| ≤ C * (1 + |t|) ^ m) :
    ∫ t, (t * g' t + (a - t) * g t) ∂(gammaMeasure a 1) = 0 := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hgm : Measurable g' := by
    have : g' = deriv g := funext fun t => (hg t).deriv.symm
    rw [this]; exact measurable_deriv g
  have hC : 0 ≤ C := by
    have h2 := (abs_nonneg _).trans (h0 0)
    simpa using h2
  have hb : ∀ {φ : ℝ → ℝ}, Measurable φ → (∀ t, |φ t| ≤ C * (1 + |t|) ^ m) →
      Integrable φ (gammaMeasure a 1) := fun hφ h =>
    ((integrable_one_add_abs_pow ha m).const_mul C).mono' hφ.aestronglyMeasurable (.of_forall h)
  have hb' : ∀ {φ : ℝ → ℝ}, Measurable φ → (∀ t, |φ t| ≤ C * (1 + |t|) ^ m) →
      Integrable (fun t => t * φ t) (gammaMeasure a 1) := fun {φ} hφ h =>
    ((integrable_one_add_abs_pow ha (m + 1)).const_mul C).mono'
      (measurable_id.mul hφ).aestronglyMeasurable (.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_mul, pow_succ, ← mul_assoc, mul_comm]
        exact mul_le_mul (h t) (by linarith) (abs_nonneg _) (by positivity))
  have hi : Integrable (fun t => t * g' t + (a - t) * g t) (gammaMeasure a 1) :=
    ((hb' hgm h1).add (((hb hgc.measurable h0).const_mul a).sub (hb' hgc.measurable h0))).congr
      (.of_forall fun t => by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have h2 := integrableOn_of_gamma ha hi
  have h3 := integrableOn_of_gamma ha (hb' hgc.measurable h0)
  set H : ℝ → ℝ := fun t => t ^ a * Real.exp (-t) * g t with hH
  have h4 : IntegrableOn H (Set.Ioi 0) := by
    refine h3.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht' : (0 : ℝ) < t := ht
    change t ^ (a - 1) * Real.exp (-t) * (t * g t) = t ^ a * Real.exp (-t) * g t
    rw [Real.rpow_sub_one ht'.ne']
    field_simp
  have h5 : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt H
      (t ^ (a - 1) * Real.exp (-t) * (t * g' t + (a - t) * g t)) t := fun t ht => by
    have ht' : (0 : ℝ) < t := ht
    have h6 := ((Real.hasDerivAt_rpow_const (p := a) (Or.inl ht'.ne')).mul
      ((hasDerivAt_neg t).exp)).mul (hg t)
    refine h6.congr_deriv ?_
    simp only [Pi.mul_apply]
    rw [Real.rpow_sub_one ht'.ne']
    field_simp
    ring
  rw [integral_gamma ha, integral_Ioi_of_hasDerivAt_of_tendsto (f := H) ?_ h5 h2
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi h5 h2 h4)]
  · simp [hH, Real.zero_rpow ha.ne']
  · refine ContinuousAt.continuousWithinAt ?_
    exact ((Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).mul (by fun_prop)).mul
      hgc.continuousAt

/-! ### Polynomial growth -/

/-- `H` grows at most polynomially. -/
def PolyBd (H : (Fin n → ℝ) → ℝ) : Prop := ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧
  ∀ x, |H x| ≤ C * (∏ i, (1 + |x i|)) ^ m

lemma one_le_prod (x : Fin n → ℝ) : 1 ≤ ∏ i, (1 + |x i|) :=
  Finset.one_le_prod₀ fun _ _ => le_add_of_nonneg_right (abs_nonneg _)

lemma PolyBd.mono {G H : (Fin n → ℝ) → ℝ} (hH : PolyBd H) (h : ∀ x, |G x| ≤ |H x|) : PolyBd G := by
  obtain ⟨C, m, hC, h1⟩ := hH
  exact ⟨C, m, hC, fun x => (h x).trans (h1 x)⟩

lemma polyBd_const (c : ℝ) : PolyBd fun _ : Fin n → ℝ => c := ⟨|c|, 0, abs_nonneg c, by simp⟩

lemma PolyBd.add {G H : (Fin n → ℝ) → ℝ} (hG : PolyBd G) (hH : PolyBd H) :
    PolyBd fun x => G x + H x := by
  obtain ⟨C, m, hC, h1⟩ := hG
  obtain ⟨C', m', hC', h2⟩ := hH
  refine ⟨C + C', m + m', add_nonneg hC hC', fun x => (abs_add_le _ _).trans ?_⟩
  have h3 := one_le_prod x
  rw [add_mul]
  exact add_le_add ((h1 x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3 (by omega)) hC))
    ((h2 x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3 (by omega)) hC'))

lemma PolyBd.mul {G H : (Fin n → ℝ) → ℝ} (hG : PolyBd G) (hH : PolyBd H) :
    PolyBd fun x => G x * H x := by
  obtain ⟨C, m, hC, h1⟩ := hG
  obtain ⟨C', m', hC', h2⟩ := hH
  refine ⟨C * C', m + m', mul_nonneg hC hC', fun x => ?_⟩
  have h3 := one_le_prod x
  rw [abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h1 x) (h2 x) (abs_nonneg _) (by positivity)

lemma PolyBd.sum {ι : Type*} (S : Finset ι) {G : ι → (Fin n → ℝ) → ℝ}
    (h : ∀ i ∈ S, PolyBd (G i)) : PolyBd fun x => ∑ i ∈ S, G i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using polyBd_const 0
  | insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma polyBd_coord (i : Fin n) : PolyBd fun x : Fin n → ℝ => x i :=
  ⟨1, 1, zero_le_one, fun x => by
    rw [one_mul, pow_one]
    rw [← mul_prod_erase univ (fun i => 1 + |x i|) (mem_univ i)]
    have h1 : 1 ≤ ∏ j ∈ univ.erase i, (1 + |x j|) :=
      Finset.one_le_prod₀ fun j _ => le_add_of_nonneg_right (abs_nonneg _)
    have h2 := abs_nonneg (x i)
    nlinarith⟩

lemma polyBd_eval (P : MvPolynomial (Fin n) ℝ) : PolyBd fun x => MvPolynomial.eval x P := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using polyBd_const c
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P i hP => simpa only [map_mul, MvPolynomial.eval_X] using hP.mul (polyBd_coord i)

/-! ### Products of gamma laws -/

/-- The product of `n` gamma laws of shape `a` and rate `1`. -/
noncomputable abbrev gammaPi (n : ℕ) (a : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => gammaMeasure a 1

lemma PolyBd.integrable (ha : 0 < a) {H : (Fin n → ℝ) → ℝ} (hH : PolyBd H) (hm : Measurable H) :
    Integrable H (gammaPi n a) := by
  have := (hasMoments_gamma ha).prob
  obtain ⟨C, m, hC, h1⟩ := hH
  have h2 : Integrable (fun x : Fin n → ℝ => ∏ i, (1 + |x i|) ^ m) (gammaPi n a) :=
    Integrable.fintype_prod (f := fun _ (t : ℝ) => (1 + |t|) ^ m)
      fun _ => integrable_one_add_abs_pow ha m
  refine (h2.const_mul C).mono' hm.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [prod_pow]
  exact h1 x

/-- To replace one coordinate by an independent copy preserves the product measure. -/
lemma measurePreserving_update (μ : Measure ℝ) [IsProbabilityMeasure μ] (o : Fin n) :
    MeasurePreserving (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 o p.2)
      ((Measure.pi fun _ : Fin n => μ).prod μ) (Measure.pi fun _ : Fin n => μ) := by
  classical
  have hm : Measurable fun p : (Fin n → ℝ) × ℝ => Function.update p.1 o p.2 := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i = o
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h1 : (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 o p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun i => if i = o then Set.univ else s i) ×ˢ s o := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_prod]
    constructor
    · refine fun h => ⟨fun i => ?_, by simpa using h o⟩
      by_cases hi : i = o
      · simp [hi]
      · simpa [hi] using h i
    · rintro ⟨h2, h3⟩ i
      by_cases hi : i = o
      · subst hi; simpa using h3
      · simpa [hi] using h2 i
  rw [h1, Measure.prod_prod, Measure.pi_pi, ← mul_prod_erase univ (fun i => μ (s i)) (mem_univ o),
    ← mul_prod_erase univ _ (mem_univ o), ite_eq_left rfl, measure_univ, one_mul, mul_comm]
  congr 1
  exact prod_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi)]

lemma prod_update_le (x : Fin n → ℝ) (o : Fin n) (t : ℝ) :
    ∏ i, (1 + |Function.update x o t i|) ≤ (1 + |t|) * ∏ i, (1 + |x i|) := by
  classical
  rw [← mul_prod_erase univ _ (mem_univ o), Function.update_self,
    prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)],
    ← mul_prod_erase univ (fun i => 1 + |x i|) (mem_univ o)]
  have h1 : 0 ≤ ∏ i ∈ univ.erase o, (1 + |x i|) := prod_nonneg fun i _ => by positivity
  have h2 : 0 ≤ |x o| := abs_nonneg _
  have h3 : 0 ≤ |t| := abs_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  nlinarith

/-- **Integration by parts** along the coordinate `o`. -/
theorem integral_byParts (ha : 0 < a) (o : Fin n) {G G' : (Fin n → ℝ) → ℝ} (hG : PolyBd G)
    (hG' : PolyBd G') (hm : Measurable G) (hm' : Measurable G')
    (h : ∀ x t, HasDerivAt (fun t => G (Function.update x o t)) (G' (Function.update x o t)) t) :
    ∫ x, (x o * G' x + (a - x o) * G x) ∂(gammaPi n a) = 0 := by
  have := (hasMoments_gamma ha).prob
  set H : (Fin n → ℝ) → ℝ := fun x => x o * G' x + (a - x o) * G x
  have hHm : Measurable H := ((measurable_pi_apply o).mul hm').add
    ((measurable_const.sub (measurable_pi_apply o)).mul hm)
  have hH : Integrable H (gammaPi n a) := by
    refine PolyBd.integrable ha (((polyBd_coord o).mul hG').add (PolyBd.mul ?_ hG)) hHm
    have h1 := (polyBd_const (n := n) a).add ((polyBd_const (-1)).mul (polyBd_coord o))
    exact h1.mono fun x => le_of_eq (congrArg _ (by ring))
  have hp : MeasurePreserving (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 o p.2)
      ((gammaPi n a).prod (gammaMeasure a 1)) (gammaPi n a) :=
    measurePreserving_update (gammaMeasure a 1) o
  have hi : Integrable (fun p : (Fin n → ℝ) × ℝ => H (Function.update p.1 o p.2))
      ((gammaPi n a).prod (gammaMeasure a 1)) := hp.integrable_comp_of_integrable hH
  have h1 : ∫ x, H x ∂(gammaPi n a) =
      ∫ p, H (Function.update p.1 o p.2) ∂((gammaPi n a).prod (gammaMeasure a 1)) := by
    have h2 := integral_map (μ := (gammaPi n a).prod (gammaMeasure a 1)) hp.aemeasurable
      (f := H) hHm.aestronglyMeasurable
    rwa [hp.map_eq] at h2
  rw [h1, integral_prod _ hi]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  obtain ⟨C, m, hC, h2⟩ := hG
  obtain ⟨C', m', hC', h3⟩ := hG'
  set b := ∏ i, (1 + |x i|)
  have hb : 1 ≤ b := one_le_prod x
  have h4 : ∀ {K : (Fin n → ℝ) → ℝ} {c : ℝ} {k : ℕ}, 0 ≤ c →
      (∀ x, |K x| ≤ c * (∏ i, (1 + |x i|)) ^ k) → k ≤ m + m' → c ≤ C + C' →
      ∀ t, |K (Function.update x o t)| ≤ (C + C') * b ^ (m + m') * (1 + |t|) ^ (m + m') :=
    fun {K c k} hc hK hk hcc t => by
      have h5 : 1 ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg _)
      have h6 : 1 ≤ (1 + |t|) * b := one_le_mul_of_one_le_of_one_le h5 hb
      calc _ ≤ c * (∏ i, (1 + |Function.update x o t i|)) ^ k := hK _
        _ ≤ c * ((1 + |t|) * b) ^ k := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (zero_le_one.trans (one_le_prod _)) (prod_update_le x o t) k) hc
        _ ≤ (C + C') * ((1 + |t|) * b) ^ (m + m') := mul_le_mul hcc
            (pow_le_pow_right₀ h6 hk) (by positivity) (by positivity)
        _ = _ := by rw [mul_pow]; ring
  have h5 := integral_byParts_one ha (h x)
    (h4 hC h2 (by omega) (by linarith)) (h4 hC' h3 (by omega) (by linarith))
  simpa [H] using h5

end JackFunctions
