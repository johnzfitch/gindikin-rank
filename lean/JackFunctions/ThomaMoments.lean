/-
"The Barnes--Gindikin Symbol at Fractional Rank", Theorem 12.3: the pivots are Jack moments of a
positive measure.

Theorem 12.3: for `r s > 0`, `s ∈ W_∞(r, d)` if and only if there is a probability measure `M` on
the Thoma simplex with `E[ρ^{|λ|} P_λ(ω)] = π_λ(s)` for all `λ`, where `ρ` is an independent gamma
variable of shape `r s`; `M` is then unique.

Proved here without hypotheses:
* the uniqueness of `M` (`isMomentMeasure_unique`);
* the identity says `∫ P_λ dM = π_λ(s) / (r s)_{|λ|}` (`isMomentMeasure_iff`);
* the whole theorem for `r = 1`, for `s = D`, for `r = -1/D` and for `s = -1`, where `M` is a
  point mass (`moment_rank_one`, `moment_spectral_step`, `moment_rank_dual`,
  `moment_spectral_neg_one`);
* the last sentence, the case `r s = 0` (`moment_of_mul_eq_zero`).

The equivalence for all `r` and `s` is proved from the theorem of Kerov, Okounkov and Olshanski,
which the paper cites, as the hypothesis `KOOBijection D` (`moment_iff_of_koo`). This hypothesis
is equivalent to two statements (`kooBijection_iff`): the positivity of the Jack functions on the
Thoma simplex, which is not proved in this library, and the existence of the measure, which is
proved in `HarmonicRepresentation.lean`.
-/
import JackFunctions.ThomaUniqueness
import GindikinRank.MomentMeasure
import GindikinRank.Duality
import GindikinRank.PivotSymmetry

namespace JackFunctions

open Finset MvPolynomial GindikinRank MeasureTheory ProbabilityTheory

variable {D r s : ℝ} {μ : YoungDiagram}

/-! ### The identity of Theorem 12.3 -/

/-- The identity of Theorem 12.3 for a measure `M` on the Thoma simplex: `M` is a probability
measure and `E[ρ^{|λ|} P_λ(ω)] = π_λ(s)` for every partition `λ`, where `ω` has the law `M` and
`ρ` is an independent gamma variable of shape `r s` and rate `1`. The law of `(ω, ρ)` is the
product measure. -/
def IsMomentMeasure (r D s : ℝ) (M : Measure Thoma) : Prop :=
  IsProbabilityMeasure M ∧ ∀ μ : YoungDiagram,
    ∫ p : Thoma × ℝ, p.2 ^ μ.card * thomaEval D p.1.1 (jackFun (1 / D) μ)
      ∂(M.prod (gammaMeasure (r * s) 1)) = pivot r D μ s

/-- The expectation in Theorem 12.3 exists. -/
theorem integrable_moment (M : Measure Thoma) [IsProbabilityMeasure M] {a : ℝ} (ha : 0 < a)
    (D : ℝ) (μ : YoungDiagram) :
    Integrable (fun p : Thoma × ℝ => p.2 ^ μ.card * thomaEval D p.1.1 (jackFun (1 / D) μ))
      (M.prod (gammaMeasure a 1)) := by
  have := (hasMoments_gamma ha).prob
  have h := (integrable_thomaEval D M (jackFun (1 / D) μ)).mul_prod
    ((hasMoments_gamma ha).integrable μ.card)
  exact h.congr (.of_forall fun p => mul_comm _ _)

/-- `E[ρ^{|λ|} P_λ(ω)] = (r s)_{|λ|} ∫ P_λ dM`, because `E ρ^m = (r s)_m`. -/
theorem integral_moment (M : Measure Thoma) [IsProbabilityMeasure M] {a : ℝ} (ha : 0 < a)
    (D : ℝ) (μ : YoungDiagram) :
    ∫ p : Thoma × ℝ, p.2 ^ μ.card * thomaEval D p.1.1 (jackFun (1 / D) μ)
      ∂(M.prod (gammaMeasure a 1)) = rising a μ.card * jackMoment D M μ := by
  have := (hasMoments_gamma ha).prob
  rw [← (hasMoments_gamma ha).moment μ.card, jackMoment, mul_comm, ← integral_prod_mul]
  exact integral_congr_ae (.of_forall fun p => mul_comm _ _)

/-- The identity of Theorem 12.3 says `∫ P_λ dM = φ(λ)` with `φ(λ) = π_λ(s) / (r s)_{|λ|}`. -/
theorem isMomentMeasure_iff (hrs : 0 < r * s) {M : Measure Thoma} :
    IsMomentMeasure r D s M ↔ IsProbabilityMeasure M ∧
      ∀ μ : YoungDiagram, jackMoment D M μ = pivot r D μ s / rising (r * s) μ.card := by
  refine and_congr_right fun hM => forall_congr' fun μ => ?_
  rw [integral_moment M hrs, eq_div_iff (rising_pos hrs _).ne', mul_comm]

/-- **Theorem 12.3, uniqueness.** There is at most one probability measure `M_{r,s}` on the
Thoma simplex with `E[ρ^{|λ|} P_λ(ω)] = π_λ(s)` for every partition `λ`. -/
theorem isMomentMeasure_unique (hD : 0 < D) (hrs : 0 < r * s) {M M' : Measure Thoma}
    (h : IsMomentMeasure r D s M) (h' : IsMomentMeasure r D s M') : M = M' := by
  rw [isMomentMeasure_iff hrs] at h h'
  have := h.1
  have := h'.1
  exact measure_eq_of_jackMoment_eq hD fun μ => (h.2 μ).trans (h'.2 μ).symm

/-- **Theorem 12.3, the last sentence.** If `r s = 0`, the identity holds with `ρ = 0`, for every
probability measure on the Thoma simplex. -/
theorem moment_of_mul_eq_zero (hD : 0 < D) (h : r * s = 0) (M : Measure Thoma)
    [IsProbabilityMeasure M] (μ : YoungDiagram) :
    ∫ ω : Thoma, (0 : ℝ) ^ μ.card * thomaEval D ω.1 (jackFun (1 / D) μ) ∂M = pivot r D μ s := by
  classical
  rw [pivot_of_mul_eq_zero h]
  split_ifs with h1
  · subst h1
    have h2 := jackMoment_bot hD M
    rw [jackMoment] at h2
    rw [show (⊥ : YoungDiagram).card = 0 from card_empty]
    simpa using h2
  · have h2 : μ.card ≠ 0 := fun h2 => h1 (YoungDiagram.ext (card_eq_zero.1 h2))
    simp [zero_pow h2]

/-! ### The theorem of Kerov, Okounkov and Olshanski as a hypothesis -/

/-- The nonnegative normalized harmonic functions on the Young graph with Jack edge
multiplicities: `φ ≥ 0`, `φ(∅) = 1` and `φ(μ) = ∑_ν κ(μ, ν) φ(ν)`, the sum over the diagrams
`ν ⊃ μ` with one more cell. -/
def harmonicSet (D : ℝ) : Set (YoungDiagram → ℝ) :=
  {φ | (∀ μ, 0 ≤ φ μ) ∧ φ ⊥ = 1 ∧ ∀ μ, ∑ ν ∈ covers μ, jackEdge (1 / D) μ ν * φ ν = φ μ}

/-- The theorem of Kerov, Okounkov and Olshanski in the form that the proof of Theorem 12.3
cites: `M ↦ ∫_Ω P_λ dM` is a bijection from the probability measures on the Thoma simplex to the
nonnegative normalized harmonic functions. The positivity of `∫_Ω P_λ dM` is not proved in this
library, the other parts are. -/
def KOOBijection (D : ℝ) : Prop :=
  Set.BijOn (jackMoment D) {M : Measure Thoma | IsProbabilityMeasure M} (harmonicSet D)

/-- The Jack functions are nonnegative on the Thoma simplex. This is not proved in this library. -/
def JackPositive (D : ℝ) : Prop :=
  ∀ (ω : Thoma) (μ : YoungDiagram), 0 ≤ thomaEval D ω.1 (jackFun (1 / D) μ)

/-- Every nonnegative normalized harmonic function is the sequence of Jack moments of a
probability measure on the Thoma simplex. This is proved in `HarmonicRepresentation.lean`
(`harmonicRepresentation`). -/
def HarmonicRepresentation (D : ℝ) : Prop :=
  ∀ φ ∈ harmonicSet D, ∃ M : Measure Thoma, IsProbabilityMeasure M ∧ jackMoment D M = φ

lemma jackMoment_dirac (D : ℝ) (ω : Thoma) (μ : YoungDiagram) :
    jackMoment D (Measure.dirac ω) μ = thomaEval D ω.1 (jackFun (1 / D) μ) :=
  integral_dirac _ _

/-- The theorem of Kerov, Okounkov and Olshanski is equivalent to the positivity of the Jack
functions on the Thoma simplex together with the existence of the measure. That the Jack
moments are harmonic and normalized, and that they determine the measure, is proved
(`jackMoment_harmonic`, `jackMoment_bot`, `measure_eq_of_jackMoment_eq`). -/
theorem kooBijection_iff (hD : 0 < D) :
    KOOBijection D ↔ JackPositive D ∧ HarmonicRepresentation D := by
  constructor
  · rintro ⟨h1, -, h3⟩
    refine ⟨fun ω μ => ?_, fun φ hφ => ?_⟩
    · have h4 := (h1 (show Measure.dirac ω ∈ {M : Measure Thoma | IsProbabilityMeasure M} from
        Measure.dirac.isProbabilityMeasure)).1 μ
      rwa [jackMoment_dirac] at h4
    · obtain ⟨M, hM, h4⟩ := h3 hφ
      exact ⟨M, hM, h4⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun M hM => ?_, fun M hM M' hM' h => ?_, fun φ hφ => ?_⟩
    · have : IsProbabilityMeasure M := hM
      exact ⟨fun μ => integral_nonneg fun ω => h1 ω μ, jackMoment_bot hD M,
        jackMoment_harmonic hD M⟩
    · have : IsProbabilityMeasure M := hM
      have : IsProbabilityMeasure M' := hM'
      exact measure_eq_of_jackMoment_eq hD fun μ => congrFun h μ
    · obtain ⟨M, hM, h4⟩ := h2 φ hφ
      exact ⟨M, hM, h4⟩

/-- Theorem 12.3, the direction that needs the positivity of the Jack functions: if the measure
exists, then every pivot is nonnegative. -/
theorem mem_locusInf_of_isMomentMeasure (hrs : 0 < r * s) (hpos : JackPositive D)
    {M : Measure Thoma} (h : IsMomentMeasure r D s M) : s ∈ locusInf r D := fun μ => by
  have := h.1
  rw [← h.2 μ, integral_moment M hrs]
  exact mul_nonneg (rising_pos hrs _).le (integral_nonneg fun ω => hpos ω μ)

/-- Theorem 12.3, the direction that needs the existence part of the theorem of Kerov, Okounkov
and Olshanski: if every pivot is nonnegative, then the measure exists. -/
theorem exists_isMomentMeasure (hD : 0 < D) (hrs : 0 < r * s) (hrep : HarmonicRepresentation D)
    (hs : s ∈ locusInf r D) : ∃ M : Measure Thoma, IsMomentMeasure r D s M := by
  obtain ⟨M, hM, h⟩ := hrep (fun μ => pivot r D μ s / rising (r * s) μ.card)
    ⟨fun μ => div_nonneg (hs μ) (rising_pos hrs _).le, normalized_pivot_bot r D s,
      normalized_pivot_harmonic hD hrs⟩
  exact ⟨M, (isMomentMeasure_iff hrs).2 ⟨hM, fun μ => congrFun h μ⟩⟩

/-- **Theorem 12.3**, from the theorem of Kerov, Okounkov and Olshanski as a hypothesis. Let
`D > 0` and `r s > 0`. Then `s ∈ W_∞(r, d)` if and only if there is a probability measure `M` on
the Thoma simplex with `E[ρ^{|λ|} P_λ(ω)] = π_λ(s)` for every partition `λ`, and `M` is then
unique. -/
theorem moment_iff_of_koo (hD : 0 < D) (hrs : 0 < r * s) (hK : KOOBijection D) :
    s ∈ locusInf r D ↔ ∃! M : Measure Thoma, IsMomentMeasure r D s M := by
  obtain ⟨hpos, hrep⟩ := (kooBijection_iff hD).1 hK
  refine ⟨fun hs => ?_, fun ⟨M, hM, _⟩ => mem_locusInf_of_isMomentMeasure hrs hpos hM⟩
  obtain ⟨M, hM⟩ := exists_isMomentMeasure hD hrs hrep hs
  exact ⟨M, hM, fun M' hM' => isMomentMeasure_unique hD hrs hM' hM⟩

/-! ### The cases where the measure is a point mass -/

/-- If the point mass at `ω₀` has the moments of Theorem 12.3 and `P_λ(ω₀) ≥ 0`, then both sides
of the equivalence of Theorem 12.3 hold, and the measure is unique. -/
theorem moment_of_dirac (hD : 0 < D) (hrs : 0 < r * s) (ω₀ : Thoma)
    (h0 : ∀ μ, 0 ≤ thomaEval D ω₀.1 (jackFun (1 / D) μ))
    (h : ∀ μ, rising (r * s) μ.card * thomaEval D ω₀.1 (jackFun (1 / D) μ) = pivot r D μ s) :
    s ∈ locusInf r D ∧ IsMomentMeasure r D s (Measure.dirac ω₀) ∧
      ∀ M : Measure Thoma, IsMomentMeasure r D s M → M = Measure.dirac ω₀ := by
  have h1 : IsMomentMeasure r D s (Measure.dirac ω₀) :=
    ⟨Measure.dirac.isProbabilityMeasure, fun μ => by
      rw [integral_moment _ hrs, jackMoment_dirac, h]⟩
  exact ⟨fun μ => by rw [← h]; exact mul_nonneg (rising_pos hrs _).le (h0 μ), h1,
    fun M hM => isMomentMeasure_unique hD hrs hM h1⟩

/-- The sequence `(1, 0, 0, …)`. -/
def unitSeq (i : ℕ) : ℝ := if i = 0 then 1 else 0

lemma unitSeq_nonneg (i : ℕ) : 0 ≤ unitSeq i := by
  unfold unitSeq; split_ifs <;> norm_num

lemma antitone_unitSeq : Antitone unitSeq := fun i j hij => by
  unfold unitSeq
  split_ifs with h1 h2 <;> first | omega | norm_num

lemma sum_unitSeq_le (N : ℕ) : ∑ i ∈ range N, unitSeq i ≤ 1 := by
  simp only [unitSeq, sum_ite_eq']
  split_ifs <;> norm_num

lemma tsum_unitSeq_pow (k : ℕ) : ∑' i, unitSeq i ^ (k + 1) = 1 := by
  rw [tsum_eq_single 0 fun i hi => by rw [unitSeq, ite_eq_right hi, zero_pow k.succ_ne_zero]]
  simp [unitSeq]

/-- The point `u = (1, 0, 0, …)`, `v = 0` of the Thoma simplex. -/
def rowPoint : Thoma :=
  ⟨(unitSeq, 0), antitone_unitSeq, fun _ _ _ => le_rfl, unitSeq_nonneg, fun _ => le_rfl,
    fun N => by simpa using sum_unitSeq_le N⟩

/-- The point `u = 0`, `v = (1, 0, 0, …)` of the Thoma simplex. -/
def colPoint : Thoma :=
  ⟨(0, unitSeq), fun _ _ _ => le_rfl, antitone_unitSeq, fun _ => le_rfl, unitSeq_nonneg,
    fun N => by simpa using sum_unitSeq_le N⟩

/-- At `u = (1, 0, 0, …)`, `v = 0` a symmetric function has its value at one variable `x_1 = 1`. -/
lemma thomaEval_rowPoint (D : ℝ) (f : SymF) : thomaEval D rowPoint.1 f = evalC 1 f := by
  have h : thomaEval D rowPoint.1 = evalC 1 := algHom_ext fun k => by
    rw [thomaEval_X, evalC_X, thomaPow]
    split_ifs with hk
    · rfl
    · change ∑' i, unitSeq i ^ (k + 1) + (-D) ^ k * ∑' i : ℕ, (0 : ℝ) ^ (k + 1) = 1
      rw [tsum_unitSeq_pow]
      simp
  exact DFunLike.congr_fun h f

lemma aeval_scale {f : SymF} {n : ℕ} (hf : f ∈ symDeg n) (t : ℝ) (x : ℕ → ℝ) :
    aeval (fun k => t ^ (k + 1) * x k) f = t ^ n * aeval x f := by
  rw [aeval_def, eval₂_eq, aeval_def, eval₂_eq, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have h1 : Finsupp.weight (fun k : ℕ => k + 1) d = n := hf (mem_support_iff.1 hd)
  have h2 : ∏ i ∈ d.support, (t ^ (i + 1) * x i) ^ d i =
      t ^ n * ∏ i ∈ d.support, x i ^ d i := by
    simp only [mul_pow, prod_mul_distrib, ← pow_mul, prod_pow_eq_pow_sum]
    congr 2
    rw [← h1, Finsupp.weight_apply, Finsupp.sum]
    exact sum_congr rfl fun i _ => by simp [mul_comm]
  rw [h2]
  ring

/-- At `u = 0`, `v = (1, 0, 0, …)` a symmetric function of degree `n` has the value
`(-D)^n f(1^r)` with `r = -1/D`. -/
lemma thomaEval_colPoint (hD : 0 < D) {f : SymF} {n : ℕ} (hf : f ∈ symDeg n) :
    thomaEval D colPoint.1 f = (-D) ^ n * evalC (-1 / D) f := by
  rw [evalC, ← aeval_scale hf, thomaEval]
  refine congrArg (fun x : ℕ → ℝ => aeval x f) (funext fun k => ?_)
  have h1 : (-D) ^ (k + 1) * (-1 / D) = (-D) ^ k := by
    rw [pow_succ]
    field_simp
  rw [h1, thomaPow]
  split_ifs with hk
  · rw [hk, pow_zero]
  · change ∑' i : ℕ, (0 : ℝ) ^ (k + 1) + (-D) ^ k * ∑' i, unitSeq i ^ (k + 1) = (-D) ^ k
    rw [tsum_unitSeq_pow]
    simp

lemma evalC_one_of_two_rows (hD : 0 < D) (h : 1 < μ.colLen 0) :
    evalC 1 (jackFun (1 / D) μ) = 0 := by
  rw [evalC, jackFun_eval_const hD, prod_eq_zero ((μ.mem_cells (1, 0)).2
    (YoungDiagram.mem_iff_lt_colLen.2 h)) (by simp), zero_div]

/-- `(s)_{|λ|} P_λ(1) = π_λ(s)` at rank `1`. -/
lemma rising_mul_evalC_one (hD : 0 < D) (s : ℝ) (μ : YoungDiagram) :
    rising s μ.card * evalC 1 (jackFun (1 / D) μ) = pivot 1 D μ s := by
  rw [pivot_eq hD]
  change _ = evalC 1 (jackFun (1 / D) μ) * _
  rcases le_or_gt (μ.colLen 0) 1 with h | h
  · have h1 := sum_rowLen h
    rw [sum_range_one] at h1
    rw [cellPoly_eq_rows h, prod_range_one, h1]
    simp [mul_comm]
  · rw [evalC_one_of_two_rows hD h, mul_zero, zero_mul]

lemma evalC_one_nonneg (hD : 0 < D) (μ : YoungDiagram) : 0 ≤ evalC 1 (jackFun (1 / D) μ) := by
  rcases le_or_gt (μ.colLen 0) 1 with h | h
  · rw [evalC, jackFun_eval_const hD]
    refine div_nonneg (prod_nonneg fun c hc => ?_) (hook_pos hD μ).le
    have h1 : c.1 < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.1
      (μ.up_left_mem le_rfl (Nat.zero_le c.2) ((μ.mem_cells c).1 hc))
    have h2 : c.1 = 0 := by omega
    have h3 : 0 ≤ (c.2 : ℝ) / D := by positivity
    rw [h2, Nat.cast_zero]
    linarith
  · rw [evalC_one_of_two_rows hD h]

lemma evalC_dual_of_two_cols (hD : 0 < D) (h : 1 < μ.rowLen 0) :
    evalC (-1 / D) (jackFun (1 / D) μ) = 0 := by
  rw [evalC, jackFun_eval_const hD, prod_eq_zero ((μ.mem_cells (0, 1)).2
    (YoungDiagram.mem_iff_lt_rowLen.2 h)) (by push_cast; ring), zero_div]

lemma cellPoly_of_one_col (hD : 0 < D) (h : μ.rowLen 0 ≤ 1) (s : ℝ) :
    cellPoly D μ s = rising (-1 / D * s) μ.card * (-D) ^ μ.card := by
  have h1 : μ.transpose.colLen 0 ≤ 1 := by rwa [YoungDiagram.colLen_transpose]
  have h2 := sum_rowLen h1
  rw [sum_range_one, YoungDiagram.card_transpose] at h2
  have h3 := cellPoly_transpose hD μ s
  rw [cellPoly_eq_rows h1, prod_range_one, h2, Nat.cast_zero, zero_mul, sub_zero] at h3
  have h4 : (-1 / D) ^ μ.card * (-D) ^ μ.card = 1 := by
    rw [← mul_pow, show -1 / D * -D = 1 by field_simp, one_pow]
  rw [show -1 / D * s = -s / D by ring, h3, mul_right_comm, h4, one_mul]

/-- `(r s)_{|λ|} (-D)^{|λ|} P_λ(1^r) = π_λ(s)` at rank `r = -1/D`. -/
lemma rising_mul_evalC_dual (hD : 0 < D) (s : ℝ) (μ : YoungDiagram) :
    rising (-1 / D * s) μ.card * ((-D) ^ μ.card * evalC (-1 / D) (jackFun (1 / D) μ)) =
      pivot (-1 / D) D μ s := by
  rw [pivot_eq hD]
  change _ = evalC (-1 / D) (jackFun (1 / D) μ) * _
  rcases le_or_gt (μ.rowLen 0) 1 with h | h
  · rw [cellPoly_of_one_col hD h]
    ring
  · rw [evalC_dual_of_two_cols hD h, mul_zero, mul_zero, zero_mul]

lemma evalC_dual_nonneg (hD : 0 < D) (μ : YoungDiagram) :
    0 ≤ (-D) ^ μ.card * evalC (-1 / D) (jackFun (1 / D) μ) := by
  rcases le_or_gt (μ.rowLen 0) 1 with h | h
  · rw [evalC, jackFun_eval_const hD, ← mul_div_assoc, YoungDiagram.card, ← prod_const,
      ← prod_mul_distrib]
    refine div_nonneg (prod_nonneg fun c hc => ?_) (hook_pos hD μ).le
    have h1 : c.2 < μ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.1
      (μ.up_left_mem (Nat.zero_le c.1) le_rfl ((μ.mem_cells c).1 hc))
    have h2 : c.2 = 0 := by omega
    have h3 : -D * (-1 / D + ((0 : ℕ) : ℝ) / D - c.1) = 1 + D * c.1 := by
      field_simp
      ring
    rw [h2, h3]
    positivity
  · rw [evalC_dual_of_two_cols hD h, mul_zero]

/-- **Theorem 12.3 at rank `r = 1`.** For `s > 0` every pivot is nonnegative, the measure
`M_{1,s}` is the point mass at `u = (1, 0, 0, …)`, `v = 0`, and it is unique. -/
theorem moment_rank_one (hD : 0 < D) (hs : 0 < s) :
    s ∈ locusInf 1 D ∧ IsMomentMeasure 1 D s (Measure.dirac rowPoint) ∧
      ∀ M : Measure Thoma, IsMomentMeasure 1 D s M → M = Measure.dirac rowPoint :=
  moment_of_dirac hD (by rwa [one_mul]) rowPoint
    (fun μ => by rw [thomaEval_rowPoint]; exact evalC_one_nonneg hD μ)
    fun μ => by rw [thomaEval_rowPoint, one_mul, rising_mul_evalC_one hD]

/-- **Theorem 12.3 at `s = D`.** For `r > 0` every pivot is nonnegative, the measure `M_{r,D}` is
the point mass at `u = (1, 0, 0, …)`, `v = 0`, and it is unique. -/
theorem moment_spectral_step (hD : 0 < D) (hr : 0 < r) :
    D ∈ locusInf r D ∧ IsMomentMeasure r D D (Measure.dirac rowPoint) ∧
      ∀ M : Measure Thoma, IsMomentMeasure r D D M → M = Measure.dirac rowPoint :=
  moment_of_dirac hD (mul_pos hr hD) rowPoint
    (fun μ => by rw [thomaEval_rowPoint]; exact evalC_one_nonneg hD μ)
    fun μ => by
      rw [thomaEval_rowPoint, rising_mul_evalC_one hD, pivot_symm hD r D, div_self hD.ne']

/-- **Theorem 12.3 at rank `r = -1/D`.** For `s < 0` every pivot is nonnegative, the measure is
the point mass at `u = 0`, `v = (1, 0, 0, …)`, and it is unique. -/
theorem moment_rank_dual (hD : 0 < D) (hs : s < 0) :
    s ∈ locusInf (-1 / D) D ∧ IsMomentMeasure (-1 / D) D s (Measure.dirac colPoint) ∧
      ∀ M : Measure Thoma, IsMomentMeasure (-1 / D) D s M → M = Measure.dirac colPoint :=
  moment_of_dirac hD (mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by norm_num) hD) hs) colPoint
    (fun μ => by
      rw [thomaEval_colPoint hD (jackFun_mem (one_div_pos.2 hD) μ)]
      exact evalC_dual_nonneg hD μ)
    fun μ => by
      rw [thomaEval_colPoint hD (jackFun_mem (one_div_pos.2 hD) μ), rising_mul_evalC_dual hD]

/-- **Theorem 12.3 at `s = -1`.** For `r < 0` every pivot is nonnegative, the measure is the
point mass at `u = 0`, `v = (1, 0, 0, …)`, and it is unique. -/
theorem moment_spectral_neg_one (hD : 0 < D) (hr : r < 0) :
    -1 ∈ locusInf r D ∧ IsMomentMeasure r D (-1) (Measure.dirac colPoint) ∧
      ∀ M : Measure Thoma, IsMomentMeasure r D (-1) M → M = Measure.dirac colPoint :=
  moment_of_dirac hD (by linarith) colPoint
    (fun μ => by
      rw [thomaEval_colPoint hD (jackFun_mem (one_div_pos.2 hD) μ)]
      exact evalC_dual_nonneg hD μ)
    fun μ => by
      rw [thomaEval_colPoint hD (jackFun_mem (one_div_pos.2 hD) μ), pivot_symm hD r (-1),
        ← rising_mul_evalC_dual hD, show r * -1 = -1 / D * (r * D) by field_simp]

end JackFunctions
