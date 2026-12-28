/-
"The Barnes--Gindikin Symbol at Fractional Rank", Definition 2.1: the Mellin transforms
`∫₀^∞ t^{z-1} κ(t) e^{-at} dt` of a continuous `κ` with `|κ(t)| ≤ M e^{ct}`, as functions of `z` and
of `a`, `Re a > c`, and the value `Γ(z) a^{-z}` for `κ = 1` and complex `a` with positive real part.

This is the analysis behind the continuation of the Barnes double zeta function in
`GindikinRank.DoubleZeta`.
-/
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

namespace GindikinRank

open Set Filter Topology MeasureTheory Complex

variable {κ : ℝ → ℂ} {M c : ℝ} {a z : ℂ}

/-- The function `κ(t) e^{-at}`. -/
noncomputable def damp (κ : ℝ → ℂ) (a : ℂ) (t : ℝ) : ℂ := κ t * exp (-(a * t))

lemma norm_exp_neg_mul (a : ℂ) (t : ℝ) : ‖exp (-(a * t))‖ = Real.exp (-a.re * t) := by
  rw [norm_exp]; simp

lemma continuousOn_damp (hκ : ContinuousOn κ (Ioi 0)) (a : ℂ) : ContinuousOn (damp κ a) (Ioi 0) :=
  hκ.mul (by fun_prop)

lemma norm_damp_le (hM : ∀ t ∈ Ioi (0 : ℝ), ‖κ t‖ ≤ M * Real.exp (c * t)) (a : ℂ) {t : ℝ}
    (ht : 0 < t) :
    ‖damp κ a t‖ ≤ M * Real.exp (-(a.re - c) * t) := by
  rw [damp, norm_mul, norm_exp_neg_mul]
  refine (mul_le_mul_of_nonneg_right (hM t ht) (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma bound_nonneg (hM : ∀ t ∈ Ioi (0 : ℝ), ‖κ t‖ ≤ M * Real.exp (c * t)) : 0 ≤ M :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hM 1 (mem_Ioi.2 one_pos))) (Real.exp_pos _)

lemma damp_isBigO_top (hM : ∀ t ∈ Ioi (0 : ℝ), ‖κ t‖ ≤ M * Real.exp (c * t)) (a : ℂ) :
    damp κ a =O[atTop] fun t => Real.exp (-(a.re - c) * t) := by
  refine Asymptotics.IsBigO.of_bound M ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact norm_damp_le hM a ht

lemma damp_isBigO_zero (hM : ∀ t ∈ Ioi (0 : ℝ), ‖κ t‖ ≤ M * Real.exp (c * t)) (ha : c < a.re) :
    damp κ a =O[𝓝[>] 0] fun t : ℝ => t ^ (-(0 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound M ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
  refine (norm_damp_le hM a ht).trans (mul_le_of_le_one_right (bound_nonneg hM) ?_)
  rw [Real.exp_le_one_iff]
  have := mul_pos (sub_pos.2 ha) (mem_Ioi.1 ht)
  linarith

/-- The Mellin transform of `κ(t) e^{-at}` converges for `Re a > c`, `Re z > 0`. -/
lemma mellinConvergent_damp (hκ : ContinuousOn κ (Ioi 0))
    (hM : ∀ t ∈ Ioi (0 : ℝ), ‖κ t‖ ≤ M * Real.exp (c * t)) (ha : c < a.re) (hz : 0 < z.re) :
    MellinConvergent (damp κ a) z :=
  mellinConvergent_of_isBigO_rpow_exp (sub_pos.2 ha)
    ((continuousOn_damp hκ a).locallyIntegrableOn measurableSet_Ioi) (damp_isBigO_top hM a)
    (damp_isBigO_zero hM ha) hz

/-- The Mellin transform of `κ(t) e^{-at}` is analytic in `z` for `Re z > 0`. -/
lemma differentiableAt_mellin_damp (hκ : ContinuousOn κ (Ioi 0))
    (hM : ∀ t ∈ Ioi (0 : ℝ), ‖κ t‖ ≤ M * Real.exp (c * t)) (ha : c < a.re) (hz : 0 < z.re) :
    DifferentiableAt ℂ (mellin (damp κ a)) z :=
  mellin_differentiableAt_of_isBigO_rpow_exp (sub_pos.2 ha)
    ((continuousOn_damp hκ a).locallyIntegrableOn measurableSet_Ioi) (damp_isBigO_top hM a)
    (damp_isBigO_zero hM ha) hz

/-- The Mellin transform of `κ(t) e^{-at}` is analytic in `a` for `Re a > c`. -/
lemma differentiableAt_mellin_damp_param (hκ : ContinuousOn κ (Ioi 0))
    (hM : ∀ t ∈ Ioi (0 : ℝ), ‖κ t‖ ≤ M * Real.exp (c * t)) (ha : c < a.re) (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun a => mellin (damp κ a) z) a := by
  have hae : ∀ b : ℂ, AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (z - 1) • damp κ b t)
      (volume.restrict (Ioi 0)) := fun b => by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    simp only [smul_eq_mul]
    refine ContinuousOn.mul (fun t ht => ?_) (continuousOn_damp hκ b)
    exact ((continuousAt_cpow_const (ofReal_mem_slitPlane.2 ht)).comp
      continuous_ofReal.continuousAt).continuousWithinAt
  -- the dominating function
  have hM0 := bound_nonneg hM
  set δ := (a.re - c) / 2 with hδ
  have hδ0 : 0 < δ := half_pos (sub_pos.2 ha)
  have hdom : IntegrableOn (fun t : ℝ => t ^ z.re * (M * Real.exp (-δ * t))) (Ioi 0) := by
    have h1 := (mellinConvergent_damp (κ := fun _ => (M : ℂ)) (M := M) (c := 0) (a := δ)
      (z := z + 1) continuousOn_const (fun t _ => by
        rw [norm_real, Real.norm_of_nonneg hM0]; simp) (by simpa using hδ0)
      (by rw [add_re, one_re]; linarith)).norm
    refine IntegrableOn.congr_fun h1 (fun t ht => ?_) measurableSet_Ioi
    simp only [damp, norm_smul, norm_mul, norm_exp_neg_mul, norm_real, ofReal_re]
    rw [norm_cpow_eq_rpow_re_of_pos ht, add_sub_cancel_right, Real.norm_of_nonneg hM0]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (a : ℂ) (t : ℝ) => (t : ℂ) ^ (z - 1) • damp κ a t)
    (F' := fun (a : ℂ) (t : ℝ) => (t : ℂ) ^ (z - 1) • (damp κ a t * -t))
    (bound := fun t => t ^ z.re * (M * Real.exp (-δ * t)))
    (Metric.ball_mem_nhds a hδ0) (Eventually.of_forall hae)
    (mellinConvergent_damp hκ hM ha hz) ?_ ?_ hdom ?_).2.differentiableAt
  · have := (hae a).mul ((continuous_ofReal.neg.aestronglyMeasurable :
      AEStronglyMeasurable (fun t : ℝ => -(t : ℂ)) (volume.restrict (Ioi 0))))
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp [mul_assoc]
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht b hb => ?_)
    have h2 : (0 : ℝ) < t := ht
    have h3 : δ ≤ b.re - c := by
      have h4 := (abs_re_le_norm (b - a)).trans_lt (by simpa [dist_eq_norm] using hb)
      rw [sub_re, abs_lt] at h4
      linarith
    rw [norm_smul, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg h2.le,
      norm_cpow_eq_rpow_re_of_pos h2, sub_re, one_re]
    have h4 : t ^ z.re = t ^ (z.re - 1) * t := by
      rw [Real.rpow_sub_one h2.ne', div_mul_cancel₀ _ h2.ne']
    rw [h4]
    have h5 : ‖damp κ b t‖ ≤ M * Real.exp (-δ * t) :=
      (norm_damp_le hM b h2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (by nlinarith)) hM0)
    calc t ^ (z.re - 1) * (‖damp κ b t‖ * t)
        ≤ t ^ (z.re - 1) * ((M * Real.exp (-δ * t)) * t) := by gcongr
      _ = _ := by ring
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t _ b _ => ?_)
    have h1 : HasDerivAt (fun b : ℂ => exp (-(b * t))) (exp (-(b * t)) * -t) b := by
      have := ((hasDerivAt_id b).mul_const (t : ℂ)).neg.cexp
      simpa using this
    have h2 := (h1.const_mul (κ t)).const_smul ((t : ℂ) ^ (z - 1))
    simp only [damp, mul_assoc] at h2 ⊢
    exact h2

lemma isPreconnected_right (x : ℝ) : IsPreconnected {z : ℂ | x < z.re} :=
  (convex_halfSpace_re_gt x).isPreconnected

lemma isOpen_right (x : ℝ) : IsOpen {z : ℂ | x < z.re} := isOpen_lt continuous_const continuous_re

/-- Two functions that are analytic for `Re a > 0` and agree for real `a > 0` agree. -/
lemma eqOn_right_of_real {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {a | 0 < a.re})
    (hg : DifferentiableOn ℂ g {a | 0 < a.re}) (h : ∀ x : ℝ, 0 < x → f x = g x) :
    EqOn f g {a | 0 < a.re} := by
  refine (hf.analyticOnNhd (isOpen_right 0)).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd (isOpen_right 0)) (isPreconnected_right 0) (z₀ := 1) (by simp) ?_
  rw [frequently_nhdsWithin_iff]
  have h6 : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h7 : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h7
    exact_mod_cast (continuous_ofReal.tendsto 1).comp h7
  refine h6.frequently (Eventually.frequently (Eventually.of_forall fun n => ⟨h _ ?_, ?_⟩))
  · positivity
  · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [mem_compl_iff, mem_singleton_iff]
    intro h8
    have h9 : (1 + 1 / ((n : ℝ) + 1) : ℝ) = 1 := by exact_mod_cast h8
    linarith

/-- The integral of `t^{z-1} e^{-at}` is `a^{-z} Γ(z)`, for complex `a` with `Re a > 0`. -/
lemma mellin_exp (ha : 0 < a.re) (hz : 0 < z.re) :
    mellin (damp (fun _ => 1) a) z = a ^ (-z) * Gamma z := by
  refine eqOn_right_of_real (f := fun a => mellin (damp (fun _ => 1) a) z)
    (g := fun a => a ^ (-z) * Gamma z) (fun b hb => ?_) (fun b hb => ?_) (fun x hx => ?_) ha
  · exact (differentiableAt_mellin_damp_param (M := 1) (c := 0) continuousOn_const (by simp) hb
      hz).differentiableWithinAt
  · exact ((differentiableAt_id.cpow_const (mem_slitPlane_iff.2 (.inl hb))).mul_const
      _).differentiableWithinAt
  · have h1 := integral_cpow_mul_exp_neg_mul_Ioi hz hx
    rw [mellin]
    simp only [damp, one_mul, smul_eq_mul]
    rw [h1, one_div, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne),
      cpow_neg]

end GindikinRank
