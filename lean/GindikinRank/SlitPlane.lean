/-
"The Barnes--Gindikin Symbol at Fractional Rank", Lemma 7.6 and Proposition 7.7, eq. (45): the
continuation of `F_h` to the slit plane `ℂ ∖ (-∞, 0]` and its expansion for `|a| → ∞`, uniform on
the sectors `|arg a| ≤ π - δ`.

The proof uses the kernels `z²e^{-βz}/((1 - e^{-z})(1 - e^{-hz}))` for all `β` together. They give
`F_h(s + β)` in powers of `1/s`, uniformly for bounded `β`, and the case `β = 0` is eq. (45). The
continuation is by rotation of the path of integration (`GindikinRank.Rotation`), which replaces the
reference to Ruijsenaars in the paper.
-/
import GindikinRank.BarnesFactor
import GindikinRank.Expansion
import GindikinRank.Rotation

namespace GindikinRank

open Finset Filter Topology MeasureTheory Complex

variable {h B : ℝ} {β a s : ℂ}

/-! ### The kernels -/

/-- The remainder `κ_β` of the generating function, divided by `z³`. -/
noncomputable def kapE (h : ℝ) (β z : ℂ) : ℂ :=
  (genE h β z - (coeffE h β 0 + coeffE h β 1 * z + coeffE h β 2 * z ^ 2)) / z ^ 3

lemma ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := fun h => by
  rw [h] at hz; exact lt_irrefl _ hz

lemma kapE_expansion (hh : 0 < h) {σ : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B) (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ β : ℂ, ‖β‖ ≤ B → ∀ z : ℂ, 0 < z.re → σ * ‖z‖ ≤ z.re →
      ‖kapE h β z - ∑ n ∈ range N, coeffE h β (n + 3) * z ^ n‖ ≤
        M * ‖z‖ ^ N * Real.exp (B * ‖z‖) := by
  obtain ⟨M, hM, h1⟩ := genE_expansion hh hσ hB (N := N + 3) (by omega)
  refine ⟨M, hM, fun β hβ z hz hz' => ?_⟩
  have hz0 := ne_zero_of_re_pos hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have h2 : kapE h β z - ∑ n ∈ range N, coeffE h β (n + 3) * z ^ n =
      (genE h β z - ∑ m ∈ range (N + 3), coeffE h β m * z ^ m) / z ^ 3 := by
    have h3 : ∑ m ∈ range (N + 3), coeffE h β m * z ^ m = z ^ 3 *
        ∑ n ∈ range N, coeffE h β (n + 3) * z ^ n +
          (coeffE h β 0 + coeffE h β 1 * z + coeffE h β 2 * z ^ 2) := by
      rw [sum_range_succ', sum_range_succ', sum_range_succ', mul_sum]
      simp only [pow_zero, mul_one, zero_add, pow_one, Nat.reduceAdd]
      rw [sum_congr rfl fun n _ => by
        rw [show coeffE h β (n + 1 + 1 + 1) * z ^ (n + 1 + 1 + 1) =
          z ^ 3 * (coeffE h β (n + 3) * z ^ n) by ring]]
      ring
    rw [h3, kapE]
    field_simp
    ring
  rw [h2, norm_div, norm_pow, div_le_iff₀ (by positivity)]
  refine (h1 β hβ z hz hz').trans (le_of_eq ?_)
  ring

lemma differentiableOn_kapE (hh : 0 < h) (β : ℂ) :
    DifferentiableOn ℂ (kapE h β) {z | 0 < z.re} := by
  have h1 : DifferentiableOn ℂ (fun z => phiFun (h * z)) {z | 0 < z.re} :=
    differentiableOn_phiFun.comp (by fun_prop) fun z hz => by
      rw [Set.mem_ofPred_eq, re_ofReal_mul]; exact mul_pos hh hz
  refine DifferentiableOn.div (DifferentiableOn.sub ?_ (by fun_prop)) (by fun_prop) fun z hz =>
    pow_ne_zero _ (ne_zero_of_re_pos hz)
  exact ((differentiableOn_phiFun.mul h1).mul (by fun_prop)).const_mul _

lemma rayBound_kapE (hh : 0 < h) (hB : 0 ≤ B) (hβ : ‖β‖ ≤ B) : RayBound (kapE h β) B where
  diff := differentiableOn_kapE hh β
  bound σ hσ := by
    obtain ⟨M, hM, h1⟩ := kapE_expansion hh hσ hB 0
    refine ⟨M, hM, fun z hz hz' => ?_⟩
    simpa using h1 β hβ z hz hz'
  nonneg := hB

/-- The kernel of `u(t) u(ht) e^{-βt}`. -/
noncomputable def kernelE (h : ℝ) (β : ℂ) : Kernel where
  c₂ := coeffE h β 0
  c₁ := coeffE h β 1
  c₀ := coeffE h β 2
  κ t := kapE h β t

lemma kernelE_good (hh : 0 < h) (hB : 0 ≤ B) (hβ : ‖β‖ ≤ B) : (kernelE h β).Good B where
  cont := (differentiableOn_kapE hh β).continuousOn.comp continuous_ofReal.continuousOn
    fun t ht => by rw [Set.mem_ofPred_eq, ofReal_re]; exact ht
  bdd := by
    obtain ⟨M, -, h1⟩ := (rayBound_kapE hh hB hβ).bound 1 one_pos
    refine ⟨M, fun t ht => ?_⟩
    have ht' : (0 : ℝ) < t := ht
    have h2 := h1 t (by rwa [ofReal_re]) (by
      rw [one_mul, norm_real, Real.norm_of_nonneg ht'.le, ofReal_re])
    rwa [norm_real, Real.norm_of_nonneg ht'.le] at h2
  nonneg := hB

lemma kernelE_fn (hh : 0 < h) (β : ℂ) {t : ℝ} (ht : 0 < t) :
    (kernelE h β).fn t = (geo t * geo (h * t) : ℝ) * exp (-(β * t)) := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have h1 : (kernelE h β).fn t = genE h β t / t ^ 2 := by
    rw [Kernel.fn, kernelE]
    simp only [kapE]
    field_simp
    ring
  have h2 : ∀ x : ℝ, 0 < x → phiFun x = x * (geo x : ℝ) := fun x _ => by
    rw [phiFun, geo, div_eq_mul_inv]; push_cast; rfl
  have h3 := h2 (h * t) (mul_pos hh ht)
  push_cast at h3
  rw [h1, genE, h2 t ht, h3]
  push_cast
  field_simp

/-- `F_h(s + β)` through the kernel at `β`, for `Re s > |β|`. -/
lemma barnesF_add (hh : 0 < h) (hs : ‖β‖ < s.re) :
    barnesF h (s + β) = (kernelE h β).logGamma s := by
  have hg := kernelE_good hh (norm_nonneg β) le_rfl
  have hs' : 0 < (s + β).re := by
    have := (abs_le.1 (abs_re_le_norm β)).1
    rw [add_re]; linarith
  refine ((hasDerivAt_doubleZeta hh hs').unique ((Kernel.hasDerivAt_zeta hg
    hs).congr_of_eventuallyEq ((cont_doubleZeta hh hs').eventuallyEq_zero
      (Kernel.cont_zeta hg hs) fun z hz => ?_)))
  rw [doubleZeta, Kernel.zeta_eq (kernelTwo_good hh) hs' hz, Kernel.zeta_eq hg hs hz]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [damp]
  rw [kernelTwo_fn hh ht, kernelE_fn hh β ht, mul_assoc, ← exp_add]
  congr 3; ring

/-- The part of the expansion of `F_h(s + β)` that grows with `s`. -/
noncomputable def mainE (h : ℝ) (β s : ℂ) : ℂ :=
  coeffE h β 0 * (s ^ 2 * (3 / 4 - log s / 2)) + coeffE h β 1 * (s * log s - s) -
    coeffE h β 2 * log s

lemma barnesF_add_eq (hh : 0 < h) (hB : 0 ≤ B) (hβ : ‖β‖ ≤ B) (hs : B < s.re) :
    barnesF h (s + β) = mainE h β s + slitInt (kapE h β) s := by
  rw [barnesF_add hh (hβ.trans_lt hs), Kernel.logGamma,
    slitInt_eq_mellin (rayBound_kapE hh hB hβ) hs]
  rfl

lemma differentiableAt_mainE (h : ℝ) (β : ℂ) (hs : s ∈ slitPlane) :
    DifferentiableAt ℂ (mainE h β) s := by
  have h2 : DifferentiableAt ℂ log s := differentiableAt_log hs
  unfold mainE
  fun_prop

/-! ### The continuation of `F_h` -/

/-- The continuation of `F_h` to the slit plane. -/
noncomputable def barnesFs (h : ℝ) (a : ℂ) : ℂ := mainE h 0 a + slitInt (kapE h 0) a

lemma mem_slitRegion_zero (ha : a ∈ slitPlane) : a ∈ slitRegion 0 :=
  ⟨ha, mul_pos (norm_pos_iff.2 (slitPlane_ne_zero ha)) (cos_half_arg_pos ha)⟩

/-- Lemma 7.6, continuation: `F_h` continues analytically to `ℂ ∖ (-∞, 0]`. -/
theorem differentiableAt_barnesFs (hh : 0 < h) (ha : a ∈ slitPlane) :
    DifferentiableAt ℂ (barnesFs h) a :=
  (differentiableAt_mainE h 0 ha).add (differentiableAt_slitInt
    (rayBound_kapE hh le_rfl (by simp)) (mem_slitRegion_zero ha))

/-- The continuation agrees with `F_h` for `Re a > 0`. -/
theorem barnesFs_eq (hh : 0 < h) (ha : 0 < a.re) : barnesFs h a = barnesF h a := by
  have := barnesF_add_eq (β := 0) hh le_rfl (by simp) ha
  rw [add_zero] at this
  rw [this, barnesFs]

lemma isPreconnected_slitPlane : IsPreconnected slitPlane :=
  (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected

/-- The continuation is a logarithm of the Barnes factor on the slit plane. -/
theorem exp_barnesFs (hh : 0 < h) (ha : a ∈ slitPlane) : exp (barnesFs h a) = barnesB h a := by
  have h1 : Set.EqOn (fun a => barnesE h a * exp (barnesFs h a)) (fun _ => 1) slitPlane := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (z₀ := 1)
      (DifferentiableOn.analyticOnNhd (fun a ha => ?_) isOpen_slitPlane)
      (fun _ _ => analyticAt_const) isPreconnected_slitPlane (by simp) ?_
    · exact ((differentiable_barnesE hh a).mul
        (differentiableAt_barnesFs hh ha).cexp).differentiableWithinAt
    · filter_upwards [(isOpen_right 0).mem_nhds (x := (1 : ℂ)) (by simp [Set.mem_ofPred_eq])]
        with b hb
      rw [barnesE_eq_exp hh hb, barnesFs_eq hh hb, ← exp_add]
      simp
  have h2 := h1 ha
  simp only at h2
  rw [barnesB]
  exact eq_inv_of_mul_eq_one_right h2

/-! ### Expansions -/

lemma abs_arg_lt_pi (ha : a ∈ slitPlane) : |arg a| < Real.pi :=
  abs_lt.2 ⟨neg_pi_lt_arg a, lt_of_le_of_ne (arg_le_pi a) (mem_slitPlane_iff_arg.1 ha).1⟩

lemma mem_slitPlane_of_abs_arg (ha : a ≠ 0) (h1 : |arg a| < Real.pi) : a ∈ slitPlane :=
  mem_slitPlane_iff_arg.2 ⟨((le_abs_self _).trans_lt h1).ne, ha⟩

/-- If `|a| cos(arg(a)/2) > |β|`, then `a + β` is off `(-∞, 0]`. -/
lemma add_mem_slitPlane (hβ : ‖β‖ ≤ B) (ha : a ∈ slitRegion B) : a + β ∈ slitPlane := by
  by_contra h1
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h1
  have h2 : (a + β) * halfDir a = ((a + β).re : ℂ) * halfDir a := by
    congr 1
    exact Complex.ext (by simp) (by simpa using h1.2)
  have h3 : ((a + β) * halfDir a).re ≤ 0 := by
    rw [h2, re_ofReal_mul, halfDir_re]
    exact mul_nonpos_of_nonpos_of_nonneg h1.1 (cos_half_arg_pos ha.1).le
  have h4 : -‖β‖ ≤ (β * halfDir a).re := by
    have := (abs_le.1 (abs_re_le_norm (β * halfDir a))).1
    rwa [norm_mul, norm_halfDir, mul_one] at this
  rw [add_mul, add_re, mul_halfDir_re] at h3
  linarith [ha.2]

/-- `F_h(s + β)` on the slit plane through the kernel at `β`, for `|s| cos(arg(s)/2) > B ≥ |β|`. -/
theorem barnesFs_add (hh : 0 < h) (hB : 0 ≤ B) (hβ : ‖β‖ ≤ B) (hs : s ∈ slitRegion B) :
    barnesFs h (s + β) = mainE h β s + slitInt (kapE h β) s := by
  have hs0 : s ≠ 0 := slitPlane_ne_zero hs.1
  have hn : 0 < ‖s‖ := norm_pos_iff.2 hs0
  have hπ : |arg s| < Real.pi := abs_arg_lt_pi hs.1
  have hcos : Real.cos (arg s / 2) = Real.cos (|arg s| / 2) := by
    rw [← Real.cos_abs (arg s / 2), abs_div, abs_two]
  -- a half-strip around `log s` in the logarithmic coordinate
  obtain ⟨ε, hε, h1, h2⟩ : ∃ ε > 0, |arg s| + ε < Real.pi ∧
      B < Real.exp (Real.log ‖s‖ - ε) * Real.cos ((|arg s| + ε) / 2) := by
    have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |arg s| + ε < Real.pi := by
      have : Tendsto (fun ε : ℝ => |arg s| + ε) (𝓝[>] 0) (𝓝 (|arg s| + 0)) :=
        ((continuous_const.add continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [add_zero] at this
      exact this.eventually (gt_mem_nhds hπ)
    have e2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        B < Real.exp (Real.log ‖s‖ - ε) * Real.cos ((|arg s| + ε) / 2) := by
      have h3 : Continuous fun ε : ℝ =>
        Real.exp (Real.log ‖s‖ - ε) * Real.cos ((|arg s| + ε) / 2) := by fun_prop
      have : Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 _) := (h3.tendsto 0).mono_left nhdsWithin_le_nhds
      refine this.eventually (lt_mem_nhds ?_)
      rw [sub_zero, add_zero, Real.exp_log hn, ← hcos]
      exact hs.2
    obtain ⟨ε, ⟨h3, h4⟩, h5⟩ := ((eventually_mem_nhdsWithin.and e1).and e2).exists
    exact ⟨ε, h3, h4, h5⟩
  set Z : Set ℂ := {ζ | Real.log ‖s‖ - ε < ζ.re} ∩
    ({ζ | -(|arg s| + ε) < ζ.im} ∩ {ζ | ζ.im < |arg s| + ε}) with hZ
  have hZc : Convex ℝ Z := (convex_halfSpace_re_gt _).inter
    ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  have hZo : IsOpen Z := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))
  have hZm : ∀ ζ ∈ Z, exp ζ ∈ slitRegion B := fun ζ hζ => by
    obtain ⟨g1, g2, g3⟩ := hζ
    rw [Set.mem_ofPred_eq] at g1 g2 g3
    have g4 : arg (exp ζ) = ζ.im := by
      rw [arg_exp, toIocMod_eq_self]
      exact ⟨by linarith, by linarith⟩
    have g5 : |ζ.im| ≤ |arg s| + ε := abs_le.2 ⟨g2.le, g3.le⟩
    refine ⟨mem_slitPlane_of_abs_arg (exp_ne_zero ζ) (by rw [g4]; linarith), h2.trans_le ?_⟩
    rw [g4, norm_exp, ← Real.cos_abs (ζ.im / 2), abs_div, abs_two]
    have g6 : 0 ≤ Real.cos ((|arg s| + ε) / 2) := by
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, by linarith⟩
      linarith [abs_nonneg (arg s), Real.pi_pos]
    refine mul_le_mul (Real.exp_le_exp.2 g1.le) (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) (by linarith)) g6 (Real.exp_pos _).le
  have hZs : log s ∈ Z := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [Set.mem_ofPred_eq]
    · rw [log_re]; linarith
    · rw [log_im]; linarith [neg_abs_le (arg s)]
    · rw [log_im]; linarith [le_abs_self (arg s)]
  -- a real point of the half-strip
  set x₀ : ℝ := max (Real.log ‖s‖) (Real.log (B + 1)) with hx₀
  have hZx : (x₀ : ℂ) ∈ Z := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [Set.mem_ofPred_eq]
    · rw [ofReal_re]; linarith [le_max_left (Real.log ‖s‖) (Real.log (B + 1))]
    · rw [ofReal_im]; linarith [abs_nonneg (arg s)]
    · rw [ofReal_im]; linarith [abs_nonneg (arg s)]
  have key : Set.EqOn (fun ζ => barnesFs h (exp ζ + β))
      (fun ζ => mainE h β (exp ζ) + slitInt (kapE h β) (exp ζ)) Z := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (z₀ := (x₀ : ℂ))
      (DifferentiableOn.analyticOnNhd (fun ζ hζ => ?_) hZo)
      (DifferentiableOn.analyticOnNhd (fun ζ hζ => ?_) hZo) hZc.isPreconnected hZx ?_
    · exact (DifferentiableAt.comp (g := barnesFs h) (f := fun ζ => exp ζ + β) ζ
        (differentiableAt_barnesFs hh (add_mem_slitPlane hβ (hZm ζ hζ)))
        (by fun_prop)).differentiableWithinAt
    · exact (DifferentiableAt.comp (g := fun a => mainE h β a + slitInt (kapE h β) a) (f := exp) ζ
        ((differentiableAt_mainE h β (hZm ζ hζ).1).add (differentiableAt_slitInt
          (rayBound_kapE hh hB hβ) (hZm ζ hζ))) (by fun_prop)).differentiableWithinAt
    · have e1 : B < (exp (x₀ : ℂ)).re := by
        rw [← ofReal_exp, ofReal_re]
        have : Real.exp (Real.log (B + 1)) ≤ Real.exp x₀ := Real.exp_le_exp.2 (le_max_right _ _)
        rw [Real.exp_log (by linarith)] at this
        linarith
      have e2 : ∀ᶠ ζ in 𝓝 (x₀ : ℂ), B < (exp ζ).re :=
        (isOpen_lt continuous_const (by fun_prop)).mem_nhds e1
      filter_upwards [e2] with ζ hζ
      have e3 : 0 < (exp ζ + β).re := by
        have := (abs_le.1 (abs_re_le_norm β)).1
        rw [add_re]; linarith
      rw [barnesFs_eq hh e3, barnesF_add_eq hh hB hβ hζ]
  have := key hZs
  simp only [exp_log hs0] at this
  exact this

/-- The expansion of `F_h(s + β)` for `|s| → ∞`, uniform for `|β| ≤ B` and on the sector
`cos(arg(s)/2) ≥ σ`. -/
theorem barnesFs_add_expansion (hh : 0 < h) {σ : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B) (N : ℕ) :
    ∃ C R : ℝ, 0 < R ∧ ∀ β : ℂ, ‖β‖ ≤ B → ∀ s ∈ slitPlane, σ ≤ Real.cos (arg s / 2) → R ≤ ‖s‖ →
      ‖barnesFs h (s + β) - (mainE h β s +
        ∑ n ∈ range N, coeffE h β (n + 3) * n.factorial / s ^ (n + 1))‖ ≤ C / ‖s‖ ^ (N + 1) := by
  obtain ⟨M, hM, h1⟩ := kapE_expansion hh hσ hB N
  refine ⟨M * N.factorial / (σ / 2) ^ (N + 1), 2 * (B + 1) / σ, by positivity,
    fun β hβ s hs hσs hR => ?_⟩
  rw [div_le_iff₀ hσ] at hR
  have hn : 0 < ‖s‖ := norm_pos_iff.2 (slitPlane_ne_zero hs)
  have h2 : B < σ * ‖s‖ := by nlinarith
  have h3 : s ∈ slitRegion B := ⟨hs, h2.trans_le (by rw [mul_comm]; gcongr)⟩
  rw [barnesFs_add hh hB hβ h3, add_sub_add_left_eq_sub]
  refine (slitInt_expansion (rayBound_kapE hh hB hβ) hM (h1 β hβ) hs hσs h2).trans ?_
  have h4 : σ / 2 * ‖s‖ ≤ σ * ‖s‖ - B := by nlinarith
  rw [div_div, ← mul_pow]
  gcongr

end GindikinRank
