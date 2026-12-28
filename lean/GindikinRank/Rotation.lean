/-
"The Barnes--Gindikin Symbol at Fractional Rank", Lemma 7.6: Laplace integrals along rays.

Let `κ` be analytic for `Re z > 0` and `|κ(z)| ≤ M e^{c|z|}` on every sector `Re z ≥ σ|z|` with
`σ > 0`.
The integral of `κ(z) e^{-az}` along the ray through `w`,
`rayInt κ w a = ∫₀^∞ κ(wt) e^{-awt} w dt`, converges for `Re w > 0`, `Re(aw) > c|w|`, and it does
not depend on `w`. With `w` in the direction `-arg(a)/2` it continues `∫₀^∞ κ(t) e^{-at} dt` from
`Re a > c` to the set of all `a` off `(-∞, 0]` with `|a| cos(arg(a)/2) > c`, and it is estimated
uniformly on sectors. The paper cites Ruijsenaars for this continuation.
-/
import GindikinRank.Laplace
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace GindikinRank

open Set Filter Topology MeasureTheory Complex Metric

/-- An integral over `t > 0` of a function that is analytic in a parameter and dominated is analytic
in the parameter. -/
lemma differentiableAt_integral {f : ℂ → ℝ → ℂ} {x₀ : ℂ} {ε : ℝ} (hε : 0 < ε) {g : ℝ → ℝ}
    (hf : ∀ t ∈ Ioi (0 : ℝ), DifferentiableOn ℂ (fun x => f x t) (ball x₀ ε))
    (hm : ∀ x ∈ ball x₀ ε, ContinuousOn (f x) (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) (hb : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ ball x₀ ε, ‖f x t‖ ≤ g t) :
    DifferentiableAt ℂ (fun x => ∫ t in Ioi (0 : ℝ), f x t) x₀ := by
  have hx₀ : x₀ ∈ ball x₀ ε := mem_ball_self hε
  have hms : ∀ x ∈ ball x₀ ε, AEStronglyMeasurable (f x) (volume.restrict (Ioi 0)) :=
    fun x hx => (hm x hx).aestronglyMeasurable measurableSet_Ioi
  have hd : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ ball x₀ ε, HasDerivAt (fun x => f x t)
      (deriv (fun x => f x t) x) x := fun t ht x hx =>
    ((hf t ht).differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f)
    (F' := fun x t => deriv (fun x => f x t) x) (bound := fun t => g t / (ε / 4))
    (ball_mem_nhds x₀ (half_pos hε)) ?_ ?_ ?_ ?_ (hg.div_const _) ?_).2.differentiableAt
  · filter_upwards [ball_mem_nhds x₀ hε] with x hx using hms x hx
  · refine hg.mono' (hms x₀ hx₀) ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t ht => hb t ht x₀ hx₀))
  · -- the derivative is a limit of difference quotients
    set u : ℕ → ℂ := fun n => ((ε / 2 / (n + 1) : ℝ) : ℂ) with hu
    have hu1 : ∀ n, x₀ + u n ∈ ball x₀ ε := fun n => by
      have h1 : 0 ≤ ε / 2 / ((n : ℝ) + 1) := by positivity
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hu, norm_real, Real.norm_of_nonneg h1]
      refine (div_le_self (half_pos hε).le ?_).trans_lt (half_lt_self hε)
      linarith [n.cast_nonneg (α := ℝ)]
    have hu2 : Tendsto u atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ε / 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (ε / 2 * 0)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
      have h2 := (continuous_ofReal.tendsto _).comp h1
      rw [mul_zero, ofReal_zero] at h2
      refine h2.congr fun n => ?_
      simp only [Function.comp_apply, hu]
      rw [mul_one_div]
    have hu3 : ∀ n, u n ≠ 0 := fun n => ofReal_ne_zero.2 (by positivity)
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n t => (u n)⁻¹ • (f (x₀ + u n) t - f x₀ t))
      (fun n => AEStronglyMeasurable.const_smul ((hms _ (hu1 n)).sub (hms x₀ hx₀)) (u n)⁻¹) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have h3 := (hd t ht x₀ hx₀).tendsto_slope_zero
    exact h3.comp (tendsto_nhdsWithin_iff.2 ⟨hu2, Eventually.of_forall hu3⟩)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht x hx => ?_)
    have h1 : closedBall x (ε / 4) ⊆ ball x₀ ε := fun y hy => by
      rw [mem_ball] at hx ⊢
      rw [mem_closedBall] at hy
      linarith [dist_triangle y x x₀]
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      (((hf t ht).mono h1).diffContOnCl_ball subset_rfl) fun y hy => ?_
    exact hb t ht y (h1 (sphere_subset_closedBall hy))
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht x hx => ?_)
    exact hd t ht x (ball_subset_ball (half_le_self hε.le) hx)

/-- `κ` is analytic for `Re z > 0`, with `|κ(z)| ≤ M e^{c|z|}` on every sector `Re z ≥ σ|z|`. -/
structure RayBound (κ : ℂ → ℂ) (c : ℝ) : Prop where
  diff : DifferentiableOn ℂ κ {z | 0 < z.re}
  bound : ∀ σ : ℝ, 0 < σ → ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 0 < z.re → σ * ‖z‖ ≤ z.re →
    ‖κ z‖ ≤ M * Real.exp (c * ‖z‖)
  nonneg : 0 ≤ c

/-- The integral of `κ(z) e^{-az}` along the ray through `w`. -/
noncomputable def rayInt (κ : ℂ → ℂ) (w a : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), κ (w * t) * w * exp (-(a * w * t))

/-- The directions `w` for which the integral converges. -/
def rayCone (c : ℝ) (a : ℂ) : Set ℂ := {w | 0 < w.re ∧ c * ‖w‖ < (a * w).re}

variable {κ : ℂ → ℂ} {c : ℝ} {a w : ℂ}

lemma convex_rayCone (hc : 0 ≤ c) (a : ℂ) : Convex ℝ (rayCone c a) := by
  intro x hx y hy α β hα hβ hαβ
  have h1 : (α • x + β • y).re = α * x.re + β * y.re := by simp
  have h2 : (a * (α • x + β • y)).re = α * (a * x).re + β * (a * y).re := by
    simp only [mul_add, add_re, real_smul, mul_left_comm a, re_ofReal_mul]
  have h3 : ‖α • x + β • y‖ ≤ α * ‖x‖ + β * ‖y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
  have h4 : c * ‖α • x + β • y‖ ≤ α * (c * ‖x‖) + β * (c * ‖y‖) := by
    refine (mul_le_mul_of_nonneg_left h3 hc).trans (le_of_eq (by ring))
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  rcases hα.eq_or_lt with h5 | h5
  · have h6 : β = 1 := by linarith
    subst h5 h6
    simpa using ⟨hy1, hy2⟩
  · constructor
    · rw [h1]; nlinarith [mul_nonneg hβ hy1.le, mul_pos h5 hx1]
    · rw [h2]
      refine h4.trans_lt ?_
      nlinarith [mul_lt_mul_of_pos_left hx2 h5, mul_le_mul_of_nonneg_left hy2.le hβ]

lemma isOpen_rayCone (c : ℝ) (a : ℂ) : IsOpen (rayCone c a) :=
  (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt (f := fun w : ℂ => c * ‖w‖) (g := fun w : ℂ => (a * w).re) (by fun_prop)
      (by fun_prop))

lemma rayInt_continuousOn (hκ : RayBound κ c) (hw : 0 < w.re) (a : ℂ) :
    ContinuousOn (fun t : ℝ => κ (w * t) * w * exp (-(a * w * t))) (Ioi 0) := by
  refine ((hκ.diff.continuousOn.comp (by fun_prop) fun t ht => ?_).mul continuousOn_const).mul
    (by fun_prop)
  rw [mem_ofPred_eq, re_mul_ofReal]
  exact mul_pos hw ht

/-- The estimate of the integrand. -/
lemma norm_ray_le {M σ : ℝ} (hM : ∀ z : ℂ, 0 < z.re → σ * ‖z‖ ≤ z.re →
    ‖κ z‖ ≤ M * Real.exp (c * ‖z‖)) (hw : 0 < w.re) (hσ : σ * ‖w‖ ≤ w.re) (a : ℂ) {t : ℝ}
    (ht : 0 < t) : ‖κ (w * t) * w * exp (-(a * w * t))‖ ≤
      M * ‖w‖ * Real.exp (-((a * w).re - c * ‖w‖) * t) := by
  have h1 : ‖w * t‖ = ‖w‖ * t := by rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
  have h2 := hM (w * t) (by rw [re_mul_ofReal]; positivity) (by
    rw [re_mul_ofReal, h1, ← mul_assoc]; gcongr)
  have h3 : (-(a * w * t)).re = -((a * w).re * t) := by rw [neg_re, re_mul_ofReal]
  rw [norm_mul, norm_mul, norm_exp, h3]
  calc ‖κ (w * t)‖ * ‖w‖ * Real.exp (-((a * w).re * t))
      ≤ M * Real.exp (c * ‖w * t‖) * ‖w‖ * Real.exp (-((a * w).re * t)) := by gcongr
    _ = M * ‖w‖ * (Real.exp (c * ‖w * t‖) * Real.exp (-((a * w).re * t))) := by ring
    _ = _ := by rw [← Real.exp_add, h1]; congr 2; ring

/-- `rayInt κ w a` is analytic in `w` on the cone. -/
lemma differentiableOn_rayInt_dir (hκ : RayBound κ c) (a : ℂ) :
    DifferentiableOn ℂ (fun w => rayInt κ w a) (rayCone c a) := by
  intro w₀ hw₀
  refine DifferentiableAt.differentiableWithinAt ?_
  -- a ball on which the estimates are uniform
  have hn : 0 < ‖w₀‖ := norm_pos_iff.2 fun h => by have := hw₀.1; rw [h] at this; simp at this
  set σ := w₀.re / (2 * ‖w₀‖) with hσ
  have hσ0 : 0 < σ := div_pos hw₀.1 (by positivity)
  set η := ((a * w₀).re - c * ‖w₀‖) / 2 with hη
  have hη0 : 0 < η := half_pos (sub_pos.2 hw₀.2)
  have h1 : ∀ᶠ w in 𝓝 w₀, 0 < w.re ∧ σ * ‖w‖ < w.re ∧ η < (a * w).re - c * ‖w‖ ∧
      ‖w‖ < ‖w₀‖ + 1 := by
    have e1 : ∀ᶠ w in 𝓝 w₀, 0 < w.re :=
      (isOpen_lt continuous_const continuous_re).mem_nhds hw₀.1
    have e2 : ∀ᶠ w in 𝓝 w₀, σ * ‖w‖ < w.re :=
      (isOpen_lt (by fun_prop) continuous_re).mem_nhds (by
        rw [mem_ofPred_eq, hσ]
        have : w₀.re / (2 * ‖w₀‖) * ‖w₀‖ = w₀.re / 2 := by field_simp
        rw [this]; linarith [hw₀.1])
    have e3 : ∀ᶠ w in 𝓝 w₀, η < (a * w).re - c * ‖w‖ :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by
        rw [mem_ofPred_eq]; exact half_lt_self (sub_pos.2 hw₀.2))
    have e4 : ∀ᶠ w in 𝓝 w₀, ‖w‖ < ‖w₀‖ + 1 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by
        rw [mem_ofPred_eq]; linarith)
    filter_upwards [e1, e2, e3, e4] with w g1 g2 g3 g4 using ⟨g1, g2, g3, g4⟩
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨M, hM0, hM⟩ := hκ.bound σ hσ0
  refine differentiableAt_integral hε (g := fun t => M * (‖w₀‖ + 1) * Real.exp (-η * t))
    (fun t ht => ?_) (fun w hw => rayInt_continuousOn hκ (h2 w hw).1 a)
    ((integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _) fun t ht w hw => ?_
  · refine DifferentiableOn.mul (DifferentiableOn.mul (hκ.diff.comp (by fun_prop) fun w hw => ?_)
      differentiableOn_id) (by fun_prop)
    rw [mem_ofPred_eq, re_mul_ofReal]
    exact mul_pos (h2 w hw).1 ht
  · obtain ⟨g1, g2, g3, g4⟩ := h2 w hw
    refine (norm_ray_le hM g1 g2.le a ht).trans ?_
    have ht' : (0 : ℝ) < t := ht
    gcongr

lemma rayInt_scale (κ : ℂ → ℂ) (w a : ℂ) {b : ℝ} (hb : 0 < b) :
    rayInt κ (b * w) a = rayInt κ w a := by
  have h1 := integral_comp_mul_left_Ioi
    (fun t : ℝ => κ (w * t) * w * exp (-(a * w * t))) 0 hb
  rw [mul_zero] at h1
  rw [rayInt, rayInt, ← smul_right_injective ℂ (inv_ne_zero hb.ne') |>.eq_iff, ← h1,
    ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have h2 : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  simp only [real_smul]
  push_cast
  rw [show (b : ℂ) * w * t = w * (b * t) by ring, show a * (b * w) * t = a * w * (b * t) by ring]
  field_simp

/-- The integral does not depend on the direction. -/
theorem rayInt_eq (hκ : RayBound κ c) {w w' : ℂ} (hw : w ∈ rayCone c a) (hw' : w' ∈ rayCone c a) :
    rayInt κ w a = rayInt κ w' a := by
  have hd := differentiableOn_rayInt_dir hκ a
  have h1 : ∀ x ∈ rayCone c a, deriv (fun w => rayInt κ w a) x = 0 := fun x hx => by
    have hx0 : x ≠ 0 := fun h => by have := hx.1; rw [h] at this; simp at this
    have h2 := (hd.differentiableAt ((isOpen_rayCone c a).mem_nhds hx)).hasDerivAt
    have h3 : HasDerivAt (fun b : ℂ => b * x) (1 * x) 1 := (hasDerivAt_id 1).mul_const x
    have h4 : HasDerivAt (fun b : ℂ => rayInt κ (b * x) a)
        (deriv (fun w => rayInt κ w a) x * (1 * x)) 1 :=
      HasDerivAt.comp (h := fun b : ℂ => b * x) (h₂ := fun w => rayInt κ w a) 1
        (by rwa [one_mul]) h3
    have h5 : HasDerivAt (fun b : ℝ => rayInt κ (b * x) a)
        (deriv (fun w => rayInt κ w a) x * (1 * x)) 1 := h4.comp_ofReal
    have h6 : (fun b : ℝ => rayInt κ (b * x) a) =ᶠ[𝓝 1] fun _ => rayInt κ x a := by
      filter_upwards [lt_mem_nhds one_pos] with b hb using rayInt_scale κ x a hb
    have h7 := h5.unique ((hasDerivAt_const (1 : ℝ) (rayInt κ x a)).congr_of_eventuallyEq h6)
    rw [one_mul] at h7
    exact (mul_eq_zero.1 h7).resolve_right hx0
  refine (isOpen_rayCone c a).is_const_of_deriv_eq_zero
    (convex_rayCone hκ.nonneg a).isPreconnected hd h1 hw hw'

/-- `rayInt κ w a` is analytic in `a`. -/
lemma differentiableAt_rayInt (hκ : RayBound κ c) (hw : w ∈ rayCone c a) :
    DifferentiableAt ℂ (rayInt κ w) a := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 fun h => by have := hw.1; rw [h] at this; simp at this
  set η := ((a * w).re - c * ‖w‖) / 2 with hη
  have hη0 : 0 < η := half_pos (sub_pos.2 hw.2)
  have h1 : ∀ᶠ b in 𝓝 a, η < (b * w).re - c * ‖w‖ :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by
      rw [mem_ofPred_eq]; exact half_lt_self (sub_pos.2 hw.2))
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨M, hM0, hM⟩ := hκ.bound (w.re / ‖w‖) (div_pos hw.1 hn)
  refine differentiableAt_integral hε (g := fun t => M * ‖w‖ * Real.exp (-η * t))
    (fun t _ => by fun_prop) (fun b _ => rayInt_continuousOn hκ hw.1 b)
    ((integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _) fun t ht b hb => ?_
  refine (norm_ray_le hM hw.1 (le_of_eq (by field_simp)) b ht).trans ?_
  have ht' : (0 : ℝ) < t := ht
  have h3 := h2 b hb
  gcongr

/-! ### The continuation to the slit plane -/

/-- The direction `e^{-i arg(a)/2}`. -/
noncomputable def halfDir (a : ℂ) : ℂ := exp (-(arg a / 2 : ℝ) * I)

lemma norm_halfDir (a : ℂ) : ‖halfDir a‖ = 1 := by
  rw [halfDir, ← ofReal_neg, norm_exp_ofReal_mul_I]

lemma halfDir_re (a : ℂ) : (halfDir a).re = Real.cos (arg a / 2) := by
  rw [halfDir, ← ofReal_neg, exp_ofReal_mul_I_re, Real.cos_neg]

lemma mul_halfDir_re (a : ℂ) : (a * halfDir a).re = ‖a‖ * Real.cos (arg a / 2) := by
  have h1 : a * halfDir a = ‖a‖ * exp ((arg a / 2 : ℝ) * I) := by
    calc a * halfDir a = ‖a‖ * exp (arg a * I) * halfDir a := by rw [norm_mul_exp_arg_mul_I]
      _ = _ := by rw [halfDir, mul_assoc, ← exp_add]; congr 2; push_cast; ring
  rw [h1, re_ofReal_mul, exp_ofReal_mul_I_re]

lemma cos_half_arg_pos (ha : a ∈ slitPlane) : 0 < Real.cos (arg a / 2) := by
  have h1 := neg_pi_lt_arg a
  have h2 := lt_of_le_of_ne (arg_le_pi a) (mem_slitPlane_iff_arg.1 ha).1
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- The points `a` off `(-∞, 0]` with `|a| cos(arg(a)/2) > c`. -/
def slitRegion (c : ℝ) : Set ℂ := {a | a ∈ slitPlane ∧ c < ‖a‖ * Real.cos (arg a / 2)}

lemma halfDir_mem (ha : a ∈ slitRegion c) : halfDir a ∈ rayCone c a := by
  refine ⟨?_, ?_⟩
  · rw [halfDir_re]; exact cos_half_arg_pos ha.1
  · rw [norm_halfDir, mul_one, mul_halfDir_re]; exact ha.2

/-- The continuation of `∫₀^∞ κ(t) e^{-at} dt` in `a`. -/
noncomputable def slitInt (κ : ℂ → ℂ) (a : ℂ) : ℂ := rayInt κ (halfDir a) a

/-- `slitInt κ` is analytic on `slitRegion c`. -/
theorem differentiableAt_slitInt (hκ : RayBound κ c) (ha : a ∈ slitRegion c) :
    DifferentiableAt ℂ (slitInt κ) a := by
  have h1 := halfDir_mem ha
  refine (differentiableAt_rayInt hκ h1).congr_of_eventuallyEq ?_
  have e1 : ∀ᶠ b in 𝓝 a, halfDir a ∈ rayCone c b := by
    have : ∀ᶠ b in 𝓝 a, c * ‖halfDir a‖ < (b * halfDir a).re :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds h1.2
    filter_upwards [this] with b hb using ⟨h1.1, hb⟩
  have e2 : ∀ᶠ b in 𝓝 a, b ∈ slitRegion c := by
    have h3 : ∀ᶠ b in 𝓝 a, b ∈ slitPlane := isOpen_slitPlane.mem_nhds ha.1
    refine h3.and ?_
    have h2 : ContinuousAt (fun b : ℂ => ‖b‖ * Real.cos (arg b / 2)) a :=
      continuous_norm.continuousAt.mul (Real.continuous_cos.continuousAt.comp
        ((continuousAt_arg ha.1).div_const 2))
    exact h2.eventually (lt_mem_nhds ha.2)
  filter_upwards [e1, e2] with b h2 h3
  exact rayInt_eq hκ (halfDir_mem h3) h2

/-- For `Re a > c` the function `slitInt κ` is the integral over the positive real axis. -/
theorem slitInt_eq_mellin (hκ : RayBound κ c) (ha : c < a.re) :
    slitInt κ a = mellin (damp (fun t => κ t) a) 1 := by
  have ha0 : 0 < a.re := hκ.nonneg.trans_lt ha
  have h1 : a ∈ slitPlane := .inl ha0
  have h2 : (1 : ℂ) ∈ rayCone c a := ⟨by simp, by simpa using ha⟩
  have h3 : a ∈ slitRegion c := by
    refine ⟨h1, ?_⟩
    have h4 := cos_half_arg_pos h1
    -- `Re a = |a| cos(arg a) ≤ |a| cos(arg(a)/2)`
    refine ha.trans_le ?_
    have h5 : a.re = ‖a‖ * Real.cos (arg a) := by
      rw [← norm_mul_cos_arg]
    rw [h5]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
    have h6 : Real.cos (arg a) = 2 * Real.cos (arg a / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; congr 1; ring
    rw [h6]
    nlinarith [Real.cos_le_one (arg a / 2)]
  rw [slitInt, rayInt_eq hκ (halfDir_mem h3) h2, rayInt, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp [damp]

/-- The integral of the monomial `z^n` along a ray. -/
lemma rayInt_pow (n : ℕ) (hw : 0 < w.re) (hw' : 0 < (a * w).re) :
    IntegrableOn (fun t : ℝ => (w * t) ^ n * w * exp (-(a * w * t))) (Ioi 0) ∧
      rayInt (fun z => z ^ n) w a = n.factorial / a ^ (n + 1) := by
  have hz : 0 < ((n : ℂ) + 1).re := by
    rw [add_re, natCast_re, one_re]; positivity
  have h1 := mellin_exp hw' hz
  have h2 := mellinConvergent_damp (κ := fun _ => 1) (M := 1) (c := 0) continuousOn_const
    (by simp) hw' hz
  have h3 : ∀ t ∈ Ioi (0 : ℝ), (w ^ (n + 1)) • ((t : ℂ) ^ ((n : ℂ) + 1 - 1) •
      damp (fun _ => 1) (a * w) t) = (w * t) ^ n * w * exp (-(a * w * t)) := fun t _ => by
    simp only [damp, add_sub_cancel_right, cpow_natCast, smul_eq_mul]; ring
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have ha0 : a ≠ 0 := fun h => by rw [h] at hw'; simp at hw'
  constructor
  · exact IntegrableOn.congr_fun (h2.smul (w ^ (n + 1))) h3 measurableSet_Ioi
  · rw [rayInt, ← setIntegral_congr_fun measurableSet_Ioi h3, integral_smul]
    rw [mellin] at h1
    rw [h1, Gamma_nat_eq_factorial, smul_eq_mul, cpow_neg]
    have h4 : (a * w) ^ ((n : ℂ) + 1) = (a * w) ^ (n + 1) := by exact_mod_cast cpow_natCast _ _
    rw [h4, mul_pow]
    field_simp

/-- If `κ(z) = ∑_{n < N} k_n z^n + O(|z|^N e^{c|z|})` on the sector `Re z ≥ σ|z|`, then
`slitInt κ a = ∑_{n < N} n! k_n a^{-n-1}` up to `M N!/(σ|a| - c)^{N+1}`. -/
theorem slitInt_expansion (hκ : RayBound κ c) {N : ℕ} {k : ℕ → ℂ} {M σ : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z : ℂ, 0 < z.re → σ * ‖z‖ ≤ z.re →
      ‖κ z - ∑ n ∈ Finset.range N, k n * z ^ n‖ ≤ M * ‖z‖ ^ N * Real.exp (c * ‖z‖))
    (ha : a ∈ slitPlane) (hσ : σ ≤ Real.cos (arg a / 2)) (hc : c < σ * ‖a‖) :
    ‖slitInt κ a - ∑ n ∈ Finset.range N, k n * n.factorial / a ^ (n + 1)‖ ≤
      M * N.factorial / (σ * ‖a‖ - c) ^ (N + 1) := by
  have hr : a ∈ slitRegion c := ⟨ha, hc.trans_le (by rw [mul_comm]; gcongr)⟩
  have hw := halfDir_mem hr
  have hw1 := norm_halfDir a
  set w := halfDir a with hwd
  have hw' : 0 < (a * w).re := (mul_nonneg hκ.nonneg (norm_nonneg w)).trans_lt hw.2
  set η := σ * ‖a‖ - c with hη
  have hη0 : 0 < η := sub_pos.2 hc
  have hη1 : η ≤ (a * w).re - c := by
    rw [hη, hwd, mul_halfDir_re, mul_comm σ]; gcongr
  -- the integrals of the terms
  have h1 : IntegrableOn (fun t : ℝ => κ (w * t) * w * exp (-(a * w * t))) (Ioi 0) := by
    obtain ⟨M', hM'0, hM'⟩ := hκ.bound w.re hw.1
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (a := -((a * w).re - c * ‖w‖))
      (by linarith [hw.2]) 0).const_mul (M' * ‖w‖))
      ((rayInt_continuousOn hκ hw.1 a).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
    exact norm_ray_le hM' hw.1 (by rw [hw1, mul_one]) a ht
  have h2 : ∀ n ∈ Finset.range N, IntegrableOn (fun t : ℝ => k n * ((w * t) ^ n * w *
      exp (-(a * w * t)))) (Ioi 0) := fun n _ => (rayInt_pow n hw.1 hw').1.const_mul _
  have h3 : slitInt κ a - ∑ n ∈ Finset.range N, k n * n.factorial / a ^ (n + 1) =
      ∫ t in Ioi (0 : ℝ), (κ (w * t) - ∑ n ∈ Finset.range N, k n * (w * t) ^ n) * w *
        exp (-(a * w * t)) := by
    have h4 : ∑ n ∈ Finset.range N, k n * n.factorial / a ^ (n + 1) =
        ∫ t in Ioi (0 : ℝ), ∑ n ∈ Finset.range N, k n * ((w * t) ^ n * w *
          exp (-(a * w * t))) := by
      rw [integral_finsetSum _ h2]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_const_mul, mul_div_assoc, ← (rayInt_pow n hw.1 hw').2, rayInt]
    rw [h4, slitInt, rayInt, ← integral_sub h1 (integrable_finsetSum _ h2)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [sub_mul, Finset.sum_mul, mul_assoc]
  rw [h3]
  -- the bound of the remainder
  have hz : 0 < (N : ℝ) + 1 := by positivity
  have h5 := Real.integral_rpow_mul_exp_neg_mul_Ioi hz hη0
  have h6 : IntegrableOn (fun t : ℝ => t ^ ((N : ℝ) + 1 - 1) * Real.exp (-(η * t))) (Ioi 0) := by
    by_contra h7
    rw [integral_undef h7] at h5
    have : 0 < (1 / η) ^ ((N : ℝ) + 1) * Real.Gamma ((N : ℝ) + 1) :=
      mul_pos (by positivity) (Real.Gamma_pos_of_pos hz)
    linarith
  refine (norm_integral_le_of_norm_le (h6.const_mul M)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))).trans
    (le_of_eq ?_)
  · have ht' : (0 : ℝ) < t := ht
    have g1 : ‖w * t‖ = t := by rw [norm_mul, hw1, one_mul, norm_real, Real.norm_of_nonneg ht'.le]
    have g2 := hM (w * t) (by rw [re_mul_ofReal]; exact mul_pos hw.1 ht') (by
      rw [re_mul_ofReal, g1, hwd, halfDir_re]; gcongr)
    rw [g1] at g2
    rw [norm_mul, norm_mul, hw1, mul_one, norm_exp, neg_re, re_mul_ofReal, add_sub_cancel_right,
      Real.rpow_natCast]
    calc ‖κ (w * t) - ∑ n ∈ Finset.range N, k n * (w * t) ^ n‖ * Real.exp (-((a * w).re * t))
        ≤ M * t ^ N * Real.exp (c * t) * Real.exp (-((a * w).re * t)) := by gcongr
      _ = M * (t ^ N * Real.exp (-(((a * w).re - c) * t))) := by
          rw [mul_assoc, ← Real.exp_add, mul_assoc]; congr 3; ring
      _ ≤ M * (t ^ N * Real.exp (-(η * t))) := by gcongr
  · rw [integral_const_mul, h5, Real.Gamma_nat_eq_factorial]
    have h7 : (1 / η) ^ ((N : ℝ) + 1) = (1 / η) ^ (N + 1) := by exact_mod_cast Real.rpow_natCast _ _
    rw [h7, one_div, inv_pow]
    field_simp

end GindikinRank
