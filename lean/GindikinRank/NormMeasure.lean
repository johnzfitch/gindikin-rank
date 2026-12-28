/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.4, the first question: is there a
positive measure on `ℂⁿ`, or on a space fibered over it, for which the norm of Theorem 12.2 is an
`L²` norm?

What this file proves.
For `n = 1` and `r, s > 0` such a measure exists if and only if `min(rD, s) ≤ D`, that is `r ≤ 1` or
`s ≤ D` (`exists_normMeasure_one_iff`). Whether `r` is an integer plays no role. The next file,
`GindikinRank.NormMeasureLocus`, treats the other values of `r` for `n = 1`, and `n ≥ 2` for large
`r`.

The idea. If the norm is an `L²` norm, then the squares `|P_λ|²` have the integrals `π_λ(s)`. For
`n = 1` these are the moments `(rD)_m (s)_m / (D)_m` of `|x|²`, and `GindikinRank.MomentProblem` and
`GindikinRank.MomentMeasure` say when they are moments of a positive measure.
-/
import GindikinRank.Blocks
import GindikinRank.EntireKernel
import GindikinRank.MomentMeasure
import GindikinRank.MomentProblem
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.L2Space

namespace GindikinRank

open Finset Filter MeasureTheory Topology

universe u

variable {r D s : ℝ} {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]

instance (r D s : ℝ) (n : ℕ) : Countable (Modes r D s n) := by
  have h1 : Function.Injective fun μ : Modes r D s n => μ.1.cells :=
    fun μ ν h => Subtype.ext (YoungDiagram.ext h)
  exact h1.countable

section Def

variable [hD : Fact (0 < D)]

/-- The norm of Theorem 12.2 is the `L²` norm of the positive measure `ν` on `Ω`, for the functions
pulled back along the map `p : Ω → ℂⁿ`: every function `f` of the space is square integrable, and
`∫ |f(p(ω))|² dν = ‖f‖²`. For `Ω = ℂⁿ` and `p = id` this is a measure on `ℂⁿ`; in general it is a
measure on a space that is mapped (fibered) over `ℂⁿ`. The map `p` need not be measurable. -/
def IsNormMeasure (r D s : ℝ) (n : ℕ) [Fact (0 < D)] (ν : Measure Ω) (p : Ω → Fin n → ℂ) : Prop :=
  ∀ f : JackSpace r D s n, MemLp (fun ω => toFun f (p ω)) 2 ν ∧
    ∫ ω, ‖toFun f (p ω)‖ ^ 2 ∂ν = ‖f‖ ^ 2

/-- The element of the space that stands for `P_μ`. -/
lemma exists_toFun_eq_jack (μ : Modes r D s n) :
    ∃ f : JackSpace r D s n, toFun f = jack D n μ.1 ∧ ‖f‖ ^ 2 = pivot r D μ.1 s := by
  classical
  refine ⟨lp.single 2 μ ((Real.sqrt (pivot r D μ.1 s) : ℝ) : ℂ), funext fun x => ?_, ?_⟩
  · refine (hasSum_evalVec hD.out x _).unique ?_
    refine (hasSum_ite_eq μ (jack D n μ.1 x)).congr_fun fun ν => ?_
    rw [lp.coeFn_single]
    split_ifs with h
    · subst h
      have := sqrt_pivot_ne_zero ν
      rw [Pi.single_eq_same, unitJack]
      field_simp
    · rw [Pi.single_eq_of_ne h, zero_mul]
  · rw [lp.norm_single (by norm_num), Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt μ.2.2.le]

/-- Under such a measure the integral of `|P_μ|²` is `π_μ(s)`. -/
theorem IsNormMeasure.integral_jack {ν : Measure Ω} {p : Ω → Fin n → ℂ}
    (h : IsNormMeasure r D s n ν p) (μ : Modes r D s n) :
    Integrable (fun ω => ‖jack D n μ.1 (p ω)‖ ^ 2) ν ∧
      ∫ ω, ‖jack D n μ.1 (p ω)‖ ^ 2 ∂ν = pivot r D μ.1 s := by
  obtain ⟨f, h1, h2⟩ := exists_toFun_eq_jack μ
  obtain ⟨h3, h4⟩ := h f
  rw [h1] at h3
  rw [h1, h2] at h4
  refine ⟨?_, h4⟩
  have h5 := h3.integrable_norm_pow (by norm_num)
  simpa using h5

/-- If the polynomials `P_μ` of the space are orthogonal in `L²(ν)` and the integral of `|P_μ|²` is
`π_μ(s)`, then the norm of the space is the `L²` norm. -/
theorem isNormMeasure_of_orthogonal {ν : Measure Ω} {p : Ω → Fin n → ℂ}
    (h1 : ∀ μ : Modes r D s n, MemLp (fun ω => jack D n μ.1 (p ω)) 2 ν)
    (h2 : ∀ μ κ : Modes r D s n, μ ≠ κ →
      ∫ ω, starRingEnd ℂ (jack D n μ.1 (p ω)) * jack D n κ.1 (p ω) ∂ν = 0)
    (h3 : ∀ μ : Modes r D s n, ∫ ω, ‖jack D n μ.1 (p ω)‖ ^ 2 ∂ν = pivot r D μ.1 s) :
    IsNormMeasure r D s n ν p := by
  classical
  have h4 : ∀ μ : Modes r D s n, MemLp (fun ω => unitJack r D s n (p ω) μ) 2 ν := fun μ => by
    have h5 := (h1 μ).const_mul ((Real.sqrt (pivot r D μ.1 s) : ℝ) : ℂ)⁻¹
    refine MemLp.ae_eq (.of_forall fun ω => ?_) h5
    simp only [unitJack]
    ring
  set v : Modes r D s n → Lp ℂ 2 ν := fun μ => (h4 μ).toLp _ with hv
  have hin : ∀ μ κ, inner ℂ (v μ) (v κ) =
      ∫ ω, starRingEnd ℂ (unitJack r D s n (p ω) μ) * unitJack r D s n (p ω) κ ∂ν := fun μ κ => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(h4 μ).coeFn_toLp, (h4 κ).coeFn_toLp] with ω h6 h7
    rw [hv, h6, h7]
    simp [mul_comm]
  have hon : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro μ κ
    rw [hin]
    split_ifs with h
    · subst h
      have h5 : ∀ ω, starRingEnd ℂ (unitJack r D s n (p ω) μ) * unitJack r D s n (p ω) μ =
          ((‖jack D n μ.1 (p ω)‖ ^ 2 / pivot r D μ.1 s : ℝ) : ℂ) := fun ω => by
        rw [Complex.conj_mul', ← norm_unitJack_sq]; push_cast; rfl
      simp only [h5]
      rw [integral_complex_ofReal, integral_div, h3, div_self μ.2.2.ne', Complex.ofReal_one]
    · have h5 : ∀ ω, starRingEnd ℂ (unitJack r D s n (p ω) μ) * unitJack r D s n (p ω) κ =
          ((Real.sqrt (pivot r D μ.1 s) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (pivot r D κ.1 s) : ℝ) : ℂ)⁻¹ *
            (starRingEnd ℂ (jack D n μ.1 (p ω)) * jack D n κ.1 (p ω)) := fun ω => by
        rw [unitJack, unitJack, map_div₀, Complex.conj_ofReal]; ring
      simp only [h5]
      rw [integral_const_mul, h2 μ κ h, mul_zero]
  intro f
  set V := hon.orthogonalFamily with hV
  set F := V.linearIsometry f with hF
  have hs : HasSum (fun μ => f μ • v μ) F := V.hasSum_linearIsometry f
  -- a subsequence of the partial sums converges almost everywhere
  have h5 : (F : Ω → ℂ) =ᵐ[ν] fun ω => toFun f (p ω) := by
    obtain ⟨S, hS⟩ := exists_seq_tendsto (atTop : Filter (Finset (Modes r D s n)))
    have h6 : TendstoInMeasure ν (fun k => ((∑ μ ∈ S k, f μ • v μ : Lp ℂ 2 ν) : Ω → ℂ)) atTop F :=
      tendstoInMeasure_of_tendsto_Lp (hs.comp hS)
    obtain ⟨k, hk, h7⟩ := h6.exists_seq_tendsto_ae
    have h8 : ∀ᵐ ω ∂ν, ∀ j, ((∑ μ ∈ S j, f μ • v μ : Lp ℂ 2 ν) : Ω → ℂ) ω =
        ∑ μ ∈ S j, f μ * unitJack r D s n (p ω) μ := by
      rw [ae_all_iff]
      intro j
      have h9 : ∀ᵐ ω ∂ν, ∀ μ, (v μ : Ω → ℂ) ω = unitJack r D s n (p ω) μ :=
        ae_all_iff.2 fun μ => (h4 μ).coeFn_toLp
      have h10 : ∀ᵐ ω ∂ν, ∀ μ, ((f μ • v μ : Lp ℂ 2 ν) : Ω → ℂ) ω = f μ • (v μ : Ω → ℂ) ω :=
        ae_all_iff.2 fun μ => Lp.coeFn_smul _ _
      filter_upwards [Lp.coeFn_finsetSum (S j) fun μ => f μ • v μ, h9, h10] with ω e1 e2 e3
      rw [e1, Finset.sum_apply]
      exact sum_congr rfl fun μ _ => by rw [e3, e2, smul_eq_mul]
    filter_upwards [h7, h8] with ω h9 h10
    refine tendsto_nhds_unique h9 ?_
    have h11 := (hasSum_evalVec hD.out (p ω) f).comp (hS.comp hk.tendsto_atTop)
    refine h11.congr fun j => ?_
    simp only [Function.comp, h10]
  have h6 : MemLp (fun ω => toFun f (p ω)) 2 ν := (memLp_congr_ae h5).1 (Lp.memLp F)
  refine ⟨h6, ?_⟩
  have h7 : ‖F‖ ^ 2 = ∫ ω, ‖(F : Ω → ℂ) ω‖ ^ 2 ∂ν := by
    have h9 : ((‖F‖ : ℝ) : ℂ) ^ 2 = inner ℂ F F := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) F).symm
    have h10 : ∀ ω, inner ℂ ((F : Ω → ℂ) ω) ((F : Ω → ℂ) ω) =
        ((‖(F : Ω → ℂ) ω‖ ^ 2 : ℝ) : ℂ) := fun ω => by
      rw [RCLike.inner_apply, Complex.mul_conj']; push_cast; rfl
    rw [L2.inner_def] at h9
    simp only [h10] at h9
    rw [integral_complex_ofReal] at h9
    exact_mod_cast h9
  rw [← V.linearIsometry.norm_map f, ← hF, h7]
  exact integral_congr_ae (h5.mono fun ω h => by simp only [h])

end Def

/-! ### Rotation invariant measures on `ℂ` -/

/-- The rotation invariant measure on `ℂ¹` for which `|x|²` has the law `ν`. -/
noncomputable def circleMeasure (ν : Measure ℝ) : Measure (Fin 1 → ℂ) :=
  (ν.prod (AddCircle.haarAddCircle (T := 1))).map fun q _ =>
    (Real.sqrt q.1 : ℂ) * AddCircle.toCircle q.2

lemma measurable_circleMap : Measurable fun (q : ℝ × UnitAddCircle) (_ : Fin 1) =>
    (Real.sqrt q.1 : ℂ) * (AddCircle.toCircle q.2 : ℂ) :=
  Measurable.of_eval fun _ =>
    (Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp measurable_fst)).mul
      ((continuous_subtype_val.comp AddCircle.continuous_toCircle).measurable.comp measurable_snd)

/-- The measure `circleMeasure ν` realizes the norm for `n = 1` if the moments of `ν` are the
pivots of the rows of the space. -/
theorem isNormMeasure_circleMeasure [hD : Fact (0 < D)] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h0 : ∀ᵐ t ∂ν, 0 ≤ t) (h : ∀ m : ℕ, 0 < pivot r D (block 1 m) s →
      Integrable (fun t => t ^ m) ν ∧ ∫ t, t ^ m ∂ν = pivot r D (block 1 m) s) :
    IsNormMeasure r D s 1 (circleMeasure ν) id := by
  set γ : Measure UnitAddCircle := AddCircle.haarAddCircle
  have hmap := measurable_circleMap.aemeasurable (μ := ν.prod γ)
  have h1 : ∀ (μ : Modes r D s 1) (x : Fin 1 → ℂ), jack D 1 μ.1 x = x 0 ^ μ.1.rowLen 0 :=
    fun μ x => by
      conv_lhs => rw [eq_block_one μ.2.1, jack_block hD.out]
      simp
  have hc : ∀ m : ℕ, Continuous fun x : Fin 1 → ℂ => x 0 ^ m := fun m =>
    (continuous_apply 0).pow m
  have h2 : ∀ μ : Modes r D s 1, Integrable (fun t => t ^ μ.1.rowLen 0) ν ∧
      ∫ t, t ^ μ.1.rowLen 0 ∂ν = pivot r D μ.1 s := fun μ => by
    have h3 := μ.2.2
    rw [eq_block_one μ.2.1] at h3
    have h4 := h _ h3
    rwa [← eq_block_one μ.2.1] at h4
  have h0' : ∀ᵐ q ∂ν.prod γ, 0 ≤ q.1 := Measure.quasiMeasurePreserving_fst.ae h0
  have hn : ∀ (m : ℕ) (q : ℝ × UnitAddCircle), 0 ≤ q.1 →
      ‖((Real.sqrt q.1 : ℂ) * (AddCircle.toCircle q.2 : ℂ)) ^ m‖ ^ 2 = q.1 ^ m := fun m q hq => by
    rw [norm_pow, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hq]
  have h3 : ∀ μ : Modes r D s 1, Integrable (fun q : ℝ × UnitAddCircle => q.1 ^ μ.1.rowLen 0)
      (ν.prod γ) := fun μ => (h2 μ).1.comp_fst γ
  refine isNormMeasure_of_orthogonal (fun μ => ?_) (fun μ κ hne => ?_) fun μ => ?_
  · simp only [h1, id]
    rw [circleMeasure, memLp_map_measure_iff (hc _).aestronglyMeasurable hmap,
      memLp_two_iff_integrable_sq_norm
        ((hc _).measurable.comp measurable_circleMap).aestronglyMeasurable]
    refine (h3 μ).congr ?_
    filter_upwards [h0'] with q hq using (hn _ q hq).symm
  · simp only [h1, id]
    have hm : Continuous fun x : Fin 1 → ℂ =>
        starRingEnd ℂ (x 0 ^ μ.1.rowLen 0) * x 0 ^ κ.1.rowLen 0 :=
      (Complex.continuous_conj.comp (hc _)).mul (hc _)
    refine (integral_map hmap hm.aestronglyMeasurable).trans ?_
    have h4 : μ.1.rowLen 0 ≠ κ.1.rowLen 0 := fun h4 => hne (Subtype.ext (by
      rw [eq_block_one μ.2.1, eq_block_one κ.2.1, h4]))
    set j := μ.1.rowLen 0
    set k := κ.1.rowLen 0
    have h5 : ∀ q : ℝ × UnitAddCircle,
        starRingEnd ℂ (((Real.sqrt q.1 : ℂ) * (AddCircle.toCircle q.2 : ℂ)) ^ j) *
          ((Real.sqrt q.1 : ℂ) * (AddCircle.toCircle q.2 : ℂ)) ^ k =
        ((Real.sqrt q.1 : ℂ) ^ (j + k)) * fourier ((k : ℤ) - j) q.2 := fun q => by
      have h6 : (AddCircle.toCircle q.2 : ℂ) * starRingEnd ℂ (AddCircle.toCircle q.2 : ℂ) = 1 := by
        rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
      have h7 : fourier ((k : ℤ) - j) q.2 = (AddCircle.toCircle q.2 : ℂ) ^ k *
          starRingEnd ℂ (AddCircle.toCircle q.2 : ℂ) ^ j := by
        rw [sub_eq_add_neg, fourier_add, fourier_neg, fourier_apply, fourier_apply,
          AddCircle.toCircle_zsmul, AddCircle.toCircle_zsmul, zpow_natCast, zpow_natCast,
          Circle.coe_pow, Circle.coe_pow, map_pow]
      rw [h7, map_pow, map_mul, Complex.conj_ofReal]
      ring
    simp only [h5]
    rw [integral_prod_mul (fun t : ℝ => (Real.sqrt t : ℂ) ^ (j + k))
      fun θ : UnitAddCircle => fourier ((k : ℤ) - j) θ]
    have h8 := congrFun (fourierCoeff_fourier (T := 1) ((k : ℤ) - j)) 0
    rw [fourierCoeff, Pi.single_eq_of_ne (by omega)] at h8
    simp only [neg_zero, fourier_zero, one_smul] at h8
    rw [h8, mul_zero]
  · simp only [h1, id]
    have hm : Continuous fun x : Fin 1 → ℂ => ‖x 0 ^ μ.1.rowLen 0‖ ^ 2 := (hc _).norm.pow 2
    refine (integral_map hmap hm.aestronglyMeasurable).trans ?_
    rw [← (h2 μ).2]
    have h4 : ∫ q, ‖((Real.sqrt q.1 : ℂ) * (AddCircle.toCircle q.2 : ℂ)) ^ μ.1.rowLen 0‖ ^ 2
        ∂ν.prod γ = ∫ q, (q.1 ^ μ.1.rowLen 0) * (1 : ℝ) ∂ν.prod γ := by
      refine integral_congr_ae ?_
      filter_upwards [h0'] with q hq
      rw [hn _ q hq, mul_one]
    rw [h4, integral_prod_mul (fun t : ℝ => t ^ μ.1.rowLen 0) fun _ : UnitAddCircle => (1 : ℝ)]
    simp

/-! ### The answer for `n = 1` -/

/-- The first question of Section 12.4 for `n = 1`, the negative part, in a strong form: if `r > 1`
and `s > D`, there is no positive measure on any space `Ω` and no map `p : Ω → ℂ` for which the
integrals of `|P_{(m)}(p)|² = |p|^{2m}` are the pivots `π_{(m)}(s)`. -/
theorem no_normMeasure_one (hD : 0 < D) (hr : 1 < r) (hs : D < s) (ν : Measure Ω)
    (p : Ω → Fin 1 → ℂ) : ¬ ∀ m : ℕ, Integrable (fun ω => ‖jack D 1 (block 1 m) (p ω)‖ ^ 2) ν ∧
      ∫ ω, ‖jack D 1 (block 1 m) (p ω)‖ ^ 2 ∂ν = pivot r D (block 1 m) s := by
  intro h
  have h1 : ∀ (m : ℕ) ω, ‖jack D 1 (block 1 m) (p ω)‖ ^ 2 = (‖p ω 0‖ ^ 2) ^ m := fun m ω => by
    rw [jack_block hD, norm_pow, ← pow_mul, ← pow_mul, mul_comm]; simp
  simp only [h1, pivot_row hD] at h
  have hrD : D < r * D := by nlinarith
  have hs0 : 0 < s := hD.trans hs
  refine HasHyperMoments.false_of_lt (ν := ν) (T := fun ω => ‖p ω 0‖ ^ 2) (a := r * D) (b := s)
    (c := D) ⟨fun ω => sq_nonneg _, fun k => (h k).1, fun k => ?_, fun k => ?_⟩ hD hrD hs
  · rw [(h k).2]
    exact div_pos (mul_pos (rising_pos (hD.trans hrD) k) (rising_pos hs0 k)) (rising_pos hD k)
  · rw [(h k).2, (h (k + 1)).2]
    have h2 := rising_pos hD k
    have h3 : D + k ≠ 0 := by positivity
    simp only [rising_eq_prod, prod_range_succ] at h2 ⊢
    field_simp

/-- The positive part: for `0 < r`, `0 < s` and `min(rD, s) ≤ D` there is a rotation invariant
probability measure on `ℂ` whose `L²` norm is the norm of Theorem 12.2. -/
theorem exists_normMeasure_one [hD : Fact (0 < D)] (hr : 0 < r) (hs : 0 < s)
    (h : min (r * D) s ≤ D) :
    ∃ ν : Measure ℝ, HasMoments ν (fun m => pivot r D (block 1 m) s) ∧
      IsNormMeasure r D s 1 (circleMeasure ν) id := by
  have hD' := hD.out
  have h1 : ∃ ν : Measure ℝ, HasMoments ν fun m => pivot r D (block 1 m) s := by
    simp only [pivot_row hD']
    rcases min_le_iff.1 h with h | h
    · exact exists_hasMoments (mul_pos hr hD') hs h
    · obtain ⟨ν, hν⟩ := exists_hasMoments hs (mul_pos hr hD') h
      refine ⟨ν, ?_⟩
      convert hν using 1
      funext k
      ring
  obtain ⟨ν, hν⟩ := h1
  have := hν.prob
  exact ⟨ν, hν, isNormMeasure_circleMeasure hν.nonneg fun m _ => ⟨hν.integrable m, hν.moment m⟩⟩

/-- For `r, s > 0` every row has a positive pivot. -/
lemma pivot_row_pos (hD : 0 < D) (hr : 0 < r) (hs : 0 < s) (m : ℕ) :
    0 < pivot r D (block 1 m) s := by
  rw [pivot_row hD]
  exact div_pos (mul_pos (rising_pos (mul_pos hr hD) m) (rising_pos hs m)) (rising_pos hD m)

/-- A measure on `ℂⁿ` gives one on a space in any universe. -/
lemma exists_lift [Fact (0 < D)] {ν : Measure (Fin n → ℂ)} (h : IsNormMeasure r D s n ν id) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (ν : Measure Ω) (p : Ω → Fin n → ℂ),
      IsNormMeasure r D s n ν p := by
  refine ⟨ULift.{u} (Fin n → ℂ), inferInstance, ν.map ULift.up, ULift.down, fun f => ?_⟩
  have h1 : MeasurableEmbedding (ULift.up : (Fin n → ℂ) → ULift.{u} (Fin n → ℂ)) :=
    MeasurableEquiv.ulift.symm.measurableEmbedding
  obtain ⟨h2, h3⟩ := h f
  exact ⟨h1.memLp_map_measure_iff.2 h2, by rw [h1.integral_map]; exact h3⟩

/-- The first question of Section 12.4 for `n = 1` and `r, s > 0`. The following are equivalent:
there is a positive measure on `ℂ` for which the norm of Theorem 12.2 is an `L²` norm; there is one
on some space mapped to `ℂ`; `min(rD, s) ≤ D`, that is, `r ≤ 1` or `s ≤ D`. So for `r > 1`, integral
or not, there is no such measure as soon as `s > D`. -/
theorem exists_normMeasure_one_iff [hD : Fact (0 < D)] (hr : 0 < r) (hs : 0 < s) :
    List.TFAE [∃ ν : Measure (Fin 1 → ℂ), IsNormMeasure r D s 1 ν id,
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (ν : Measure Ω) (p : Ω → Fin 1 → ℂ),
        IsNormMeasure r D s 1 ν p, min (r * D) s ≤ D] := by
  tfae_have 3 → 1 := fun h => by
    obtain ⟨ν, -, h1⟩ := exists_normMeasure_one hr hs h
    exact ⟨_, h1⟩
  tfae_have 1 → 2 := fun ⟨ν, h⟩ => exists_lift h
  tfae_have 2 → 3 := fun ⟨Ω, _, ν, p, h⟩ => by
    by_contra! h1
    have h2 := lt_min_iff.1 h1
    refine no_normMeasure_one hD.out ?_ h2.2 ν p fun m =>
      h.integral_jack ⟨block 1 m, colLen_block_le 1 m, pivot_row_pos hD.out hr hs m⟩
    have h3 := h2.1
    have h4 := hD.out
    by_contra! h5
    nlinarith
  tfae_finish

end GindikinRank
