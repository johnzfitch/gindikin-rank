/-
"The Barnes--Gindikin Symbol at Fractional Rank", Theorem 12.3: if every pivot is nonnegative, then
the measure exists.

The proof of Theorem 12.3 cites the theorem of Kerov, Okounkov and Olshanski. This file proves its
existence part (`harmonicRepresentation`): every nonnegative normalized harmonic function `φ` on the
Young graph with Jack edge multiplicities is the sequence of Jack moments of a probability measure
on the Thoma simplex. With `measure_eq_of_jackMoment_eq` the measure is unique. So for `r s > 0` and
`s ∈ W_∞(r, d)` there is exactly one measure `M_{r,s}` as in Theorem 12.3
(`existsUnique_isMomentMeasure`). The converse direction needs that the Jack functions are
nonnegative on the Thoma simplex (`JackPositive`). This is not proved here, and
`moment_iff_of_jackPositive` has it as a hypothesis.

The proof: `dim(μ, ν) / dim(ν)` is close to `P_μ` at the point `ω_ν` of `ν` for large `ν`
(`tendsto_relDim_sub_thomaEval`). The numbers `dim(ν) φ(ν)` with `|ν| = n` have sum `1`, so they are
the weights of a probability measure on the points `ω_ν`. The space of probability measures on the
Thoma simplex is compact, and a limit for `n → ∞` has the moments `φ`.
-/
import JackFunctions.FrobeniusCoordinates
import JackFunctions.ThomaMoments
import Mathlib.MeasureTheory.Measure.Prokhorov

namespace JackFunctions

open Finset MvPolynomial GindikinRank MeasureTheory Filter Topology

variable {α D r s : ℝ} {μ ν : YoungDiagram} {m n : ℕ} {f g : SymF}

/-! ### The limit of the relative dimensions -/

/-- The property that `relDim α ν m f - f(ω_ν)` tends to `0` for `|ν| → ∞`. -/
def RelLimit (α : ℝ) (m : ℕ) (f : SymF) : Prop :=
  Tendsto (fun ν => relDim α ν m f - thomaEval (1 / α) (frobPoint ν).1 f) cardTop (𝓝 0)

lemma exists_thomaEval_le (D : ℝ) (f : SymF) : ∃ C, ∀ ω : Thoma, |thomaEval D ω.1 f| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_thomaEval D f).continuousOn
  exact ⟨C, fun ω => hC ω (Set.mem_univ ω)⟩

lemma RelLimit.X_mul (hα : 0 < α) (h : RelLimit α m f) (k : ℕ) :
    RelLimit α (m + (k + 1)) (X k * f) := by
  rcases k with _ | j
  · refine Tendsto.congr' ?_ h
    filter_upwards [eventually_card_ge (m + 1)] with ν hν
    rw [zero_add, relDim_X_zero_mul hν, map_mul, thomaEval_X, thomaPow, ite_eq_left rfl, one_mul]
  · obtain ⟨C, -, hC⟩ := exists_relDim_le hα m f
    obtain ⟨C', hC'⟩ := exists_thomaEval_le (1 / α) (X (j + 1))
    have h1 := tendsto_relDim_X_mul hα (j + 1) m f
    have h2 : Tendsto (fun ν => relDim α ν m f * (trMoment α ν (j + 3) / (α * ν.card) ^ (j + 2) -
        thomaPow (1 / α) (frobPoint ν).1 (j + 1))) cardTop (𝓝 0) :=
      bdd_le_mul_tendsto_zero' C (by
        filter_upwards [eventually_card_ge m] with ν hν using hC ν hν)
        (tendsto_trMoment_sub_thomaPow hα j)
    have h3 : Tendsto (fun ν => thomaEval (1 / α) (frobPoint ν).1 (X (j + 1)) *
        (relDim α ν m f - thomaEval (1 / α) (frobPoint ν).1 f)) cardTop (𝓝 0) :=
      bdd_le_mul_tendsto_zero' C' (.of_forall fun ν => hC' _) h
    have h4 := (h1.add h2).add h3
    simp only [add_zero] at h4
    refine h4.congr fun ν => ?_
    rw [map_mul (thomaEval _ _), thomaEval_X, ← add_assoc m]
    ring_nf

lemma RelLimit.monomial_mul (hα : 0 < α) (a : ℕ →₀ ℕ) : ∀ {m : ℕ} {f : SymF}, RelLimit α m f →
    RelLimit α (m + Finsupp.weight (fun k : ℕ => k + 1) a) (monomial a 1 * f) := by
  induction a using Finsupp.induction_linear with
  | zero => intro m f h; simpa using h
  | add a b ha hb =>
    intro m f h
    have h1 := ha (hb h)
    rwa [← mul_assoc, monomial_mul_monomial, one_mul, add_assoc, add_comm (Finsupp.weight _ b),
      ← map_add] at h1
  | single k n =>
    induction n with
    | zero => intro m f h; simpa using h
    | succ n ih =>
      intro m f h
      have h1 := (ih h).X_mul hα k
      rw [← mul_assoc, X, monomial_mul_monomial, one_mul, ← Finsupp.single_add, add_comm 1 n,
        add_assoc] at h1
      convert h1 using 2
      simp only [Finsupp.weight_single, smul_eq_mul]
      ring_nf

/-- For `f` of degree `m` the number `[P_ν] (p_1^{|ν| - m} f) / dim(ν)` differs from the value of
`f` at the point of `ν` by a quantity that tends to `0` for `|ν| → ∞`. For `f = P_μ` the number is
`dim(μ, ν) / dim(ν)`. -/
theorem tendsto_relDim_sub_thomaEval (hα : 0 < α) (hf : f ∈ symDeg m) :
    Tendsto (fun ν => relDim α ν m f - thomaEval (1 / α) (frobPoint ν).1 f) cardTop (𝓝 0) := by
  have h1 : RelLimit α 0 1 := by
    simpa [RelLimit, relDim_one hα] using tendsto_const_nhds
  have h2 : ∀ a ∈ f.support, RelLimit α m (monomial a 1) := fun a ha => by
    have h3 := RelLimit.monomial_mul hα a h1
    rwa [zero_add, mul_one, hf (mem_support_iff.1 ha)] at h3
  have h3 := tendsto_finsetSum f.support fun a ha => (h2 a ha).const_mul (f.coeff a)
  simp only [mul_zero, sum_const_zero] at h3
  refine h3.congr fun ν => ?_
  have h4 : f = ∑ a ∈ f.support, f.coeff a • (monomial a 1 : SymF) := by
    conv_lhs => rw [f.as_sum]
    exact sum_congr rfl fun a _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  conv_rhs => rw [h4]
  simp only [map_sum, map_smul, smul_eq_mul, ← sum_sub_distrib, mul_sub]

/-! ### The existence of the measure -/

/-- The linear functional on `Λ` with the values `φ(μ)` at `P_μ` does not change if the argument is
multiplied by a power of `p_1`. -/
lemma exists_functional (hD : 0 < D) {φ : YoungDiagram → ℝ} (hφ : φ ∈ harmonicSet D) :
    ∃ Φ : SymF →ₗ[ℝ] ℝ, (∀ μ, Φ (jackFun (1 / D) μ) = φ μ) ∧
      ∀ (N : ℕ) (f : SymF), Φ (X 0 ^ N * f) = Φ f := by
  have hα : 0 < 1 / D := one_div_pos.2 hD
  set b := Module.Basis.mk (linearIndependent_jackFun hα) (span_jackFun hα).ge
  have hb : ∀ μ, b μ = jackFun (1 / D) μ := fun μ => Module.Basis.mk_apply _ _ μ
  have h1 : ∀ μ, b.constr ℝ φ (jackFun (1 / D) μ) = φ μ := fun μ => by
    rw [← hb, Module.Basis.constr_basis]
  have h2 : (b.constr ℝ φ).comp (LinearMap.mulLeft ℝ (X 0)) = b.constr ℝ φ := b.ext fun μ => by
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, hb, jack_pieri hα, map_sum, h1,
      ← hφ.2.2 μ]
    exact sum_congr rfl fun ν _ => by rw [map_smul, h1, smul_eq_mul]
  refine ⟨b.constr ℝ φ, h1, fun N => ?_⟩
  induction N with
  | zero => intro f; simp
  | succ N ih =>
    intro f
    rw [pow_succ', mul_assoc]
    exact (LinearMap.congr_fun h2 _).trans (ih f)

/-- **The existence part of the theorem of Kerov, Okounkov and Olshanski.** Every nonnegative
normalized harmonic function on the Young graph with Jack edge multiplicities is the sequence of
Jack moments of a probability measure on the Thoma simplex. -/
theorem harmonicRepresentation (hD : 0 < D) : HarmonicRepresentation D := by
  intro φ hφ
  have hα : 0 < 1 / D := one_div_pos.2 hD
  obtain ⟨Φ, h1, h2⟩ := exists_functional hD hφ
  set w : ℕ → YoungDiagram → ℝ := fun n ν => jackCoef (1 / D) ν (X 0 ^ n) * φ ν with hw
  have hw0 : ∀ n, ∀ ν ∈ diagN n, 0 ≤ w n ν := fun n ν hν => by
    refine mul_nonneg (div_pos ?_ (normSq_pos hα ν)).le (hφ.1 ν)
    rw [← mem_diagN.1 hν]
    exact zForm_pow_card_pos hα ν
  have h3 : ∀ {m n : ℕ} {f : SymF}, f ∈ symDeg m → m ≤ n →
      Φ f = ∑ ν ∈ diagN n, w n ν * relDim (1 / D) ν m f := fun {m n f} hf hmn => by
    have h4 : X 0 ^ (n - m) * f ∈ symDeg n := by
      have h5 := (mem_symDeg.1 (X_zero_pow_mem (n - m))).mul hf
      rwa [Nat.sub_add_cancel hmn] at h5
    rw [← h2 (n - m) f, eq_sum_jackCoef hα h4, map_sum]
    refine sum_congr rfl fun ν hν => ?_
    have h5 := (zForm_pow_card_pos hα ν).ne'
    simp only [map_smul, h1, relDim_apply, hw, jackCoef, mem_diagN.1 hν, smul_eq_mul]
    rw [mem_diagN.1 hν] at h5
    field_simp
  have hone : (1 : SymF) ∈ symDeg 0 := by simpa using X_zero_pow_mem 0
  have hΦ : Φ 1 = 1 := by rw [← jackFun_bot hα, h1, hφ.2.1]
  have hw1 : ∀ n, ∑ ν ∈ diagN n, w n ν = 1 := fun n => by
    rw [← hΦ, h3 hone (Nat.zero_le n)]
    exact sum_congr rfl fun ν _ => by rw [relDim_one hα, mul_one]
  set Mn : ℕ → Measure Thoma := fun n =>
    ∑ ν ∈ diagN n, ENNReal.ofReal (w n ν) • Measure.dirac (frobPoint ν) with hMn
  have hP : ∀ n, IsProbabilityMeasure (Mn n) := fun n => ⟨by
    simp only [hMn, Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (hw0 n), hw1, ENNReal.ofReal_one]⟩
  have hint : ∀ n (f : SymF), ∫ ω : Thoma, thomaEval D ω.1 f ∂Mn n =
      ∑ ν ∈ diagN n, w n ν * thomaEval D (frobPoint ν).1 f := fun n f => by
    rw [hMn, integral_finsetSum_measure fun ν _ =>
      (integrable_thomaEval D _ f).smul_measure ENNReal.ofReal_ne_top]
    refine sum_congr rfl fun ν hν => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw0 n ν hν), smul_eq_mul]
  have hlim : ∀ {m : ℕ} {f : SymF}, f ∈ symDeg m →
      Tendsto (fun n => ∫ ω : Thoma, thomaEval D ω.1 f ∂Mn n) atTop (𝓝 (Φ f)) :=
    fun {m f} hf => by
      refine Metric.tendsto_atTop.2 fun ε hε => ?_
      have h4 := tendsto_relDim_sub_thomaEval hα hf
      rw [one_div_one_div] at h4
      have h5 := (Metric.tendsto_nhds.1 h4) (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_comap.1 h5)
      refine ⟨max N m, fun n hn => ?_⟩
      rw [hint, h3 hf ((le_max_right _ _).trans hn), dist_comm, Real.dist_eq, ← sum_sub_distrib]
      refine lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν hν => ?_ :
        _ ≤ ∑ ν ∈ diagN n, w n ν * (ε / 2))) (by rw [← sum_mul, hw1]; linarith)
      have h6 := hN n ((le_max_left _ _).trans hn) ν (mem_diagN.1 hν)
      rw [Real.dist_eq, sub_zero] at h6
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 n ν hν)]
      exact mul_le_mul_of_nonneg_left h6.le (hw0 n ν hν)
  set PM : ℕ → ProbabilityMeasure Thoma := fun n => ⟨Mn n, hP n⟩
  obtain ⟨M, hM⟩ : ∃ M, Tendsto PM (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 M) := by
    obtain ⟨M, -, hM⟩ := isCompact_univ.ultrafilter_le_nhds ((Ultrafilter.of atTop).map PM)
      (by simp)
    exact ⟨M, hM⟩
  refine ⟨M, M.2, funext fun μ => ?_⟩
  have h4 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hM)
    (BoundedContinuousFunction.mkOfCompact (thomaMap D (jackFun (1 / D) μ)))
  have h5 := tendsto_nhds_unique h4 ((hlim (jackFun_mem hα μ)).mono_left (Ultrafilter.of_le _))
  rw [h1] at h5
  exact h5

/-! ### Theorem 12.3 -/

/-- **Theorem 12.3, existence and uniqueness of the measure.** Let `D > 0`, `r s > 0` and
`s ∈ W_∞(r, d)`. Then there is exactly one probability measure `M` on the Thoma simplex with
`E[ρ^{|λ|} P_λ(ω)] = π_λ(s)` for every partition `λ`. -/
theorem existsUnique_isMomentMeasure (hD : 0 < D) (hrs : 0 < r * s) (hs : s ∈ locusInf r D) :
    ∃! M : Measure Thoma, IsMomentMeasure r D s M := by
  obtain ⟨M, hM⟩ := exists_isMomentMeasure hD hrs (harmonicRepresentation hD) hs
  exact ⟨M, hM, fun M' hM' => isMomentMeasure_unique hD hrs hM' hM⟩

/-- **Theorem 12.3**, with one hypothesis that the paper cites from Kerov, Okounkov and Olshanski:
the Jack functions are nonnegative on the Thoma simplex. Only the direction from the measure to
`s ∈ W_∞(r, d)` uses it. -/
theorem moment_iff_of_jackPositive (hD : 0 < D) (hrs : 0 < r * s) (hpos : JackPositive D) :
    s ∈ locusInf r D ↔ ∃! M : Measure Thoma, IsMomentMeasure r D s M :=
  ⟨existsUnique_isMomentMeasure hD hrs, fun ⟨_, hM, _⟩ =>
    mem_locusInf_of_isMomentMeasure hrs hpos hM⟩

end JackFunctions
