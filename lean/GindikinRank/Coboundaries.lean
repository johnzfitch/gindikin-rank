/-
"The Barnes--Gindikin Symbol at Fractional Rank", Proposition 7.5 (fundamental coboundaries vanish
on a finer rank lattice), with the remarks on the Fourier modes that follow it.

`log |z|` is taken in the extended reals, with `log 0 = -∞`, so that the growth along a ray that
contains zeros has the meaning of the paper. All the functions of `r` that occur are of the form
`a + b e^{iβr} + c e^{-iβr}`, and the growth is computed once for this form.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Order.LiminfLimsup

namespace GindikinRank

open Complex Filter Topology

/-! ### Growth along rays and exponential type -/

/-- `log |z|` in the extended reals, with `log 0 = -∞`. -/
noncomputable def logNorm (z : ℂ) : EReal := ENNReal.log ‖z‖ₑ

/-- The growth `limsup_{R → ∞} R⁻¹ log |f(R e^{iθ})|` along the ray of angle `θ`. -/
noncomputable def rayGrowth (f : ℂ → ℂ) (θ : ℝ) : EReal :=
  limsup (fun R : ℝ => logNorm (f (R * exp (θ * I))) / (R : EReal)) atTop

/-- The exponential type `limsup_{r → ∞} |r|⁻¹ log |f(r)|`. -/
noncomputable def expType (f : ℂ → ℂ) : EReal :=
  limsup (fun r : ℂ => logNorm (f r) / (‖r‖ : EReal)) (Bornology.cobounded ℂ)

lemma logNorm_zero : logNorm 0 = ⊥ := by simp [logNorm]

lemma logNorm_of_ne {z : ℂ} (hz : z ≠ 0) : logNorm z = (Real.log ‖z‖ : ℝ) := by
  rw [logNorm, ← ofReal_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hz)]

lemma logNorm_le {z : ℂ} {t : ℝ} (hz : ‖z‖ ≤ Real.exp t) : logNorm z ≤ t := by
  rcases eq_or_ne z 0 with rfl | h1
  · rw [logNorm_zero]; exact bot_le
  · rw [logNorm_of_ne h1, EReal.coe_le_coe_iff]
    exact (Real.log_le_iff_le_exp (norm_pos_iff.2 h1)).2 hz

lemma le_logNorm {z : ℂ} {t : ℝ} (hz : Real.exp t ≤ ‖z‖) : (t : EReal) ≤ logNorm z := by
  have h1 : 0 < ‖z‖ := (Real.exp_pos t).trans_le hz
  rw [logNorm_of_ne (norm_pos_iff.1 h1), EReal.coe_le_coe_iff]
  exact (Real.le_log_iff_exp_le h1).2 hz

/-- If `f(x) = u(x) g(x)`, `|u(x)| = e^{λ x}` and `g → c ≠ 0`, then `x⁻¹ log |f(x)| → λ`. -/
lemma tendsto_logNorm {f g u : ℝ → ℂ} {l : ℝ} {c : ℂ} (hc : c ≠ 0) (h1 : ∀ x, f x = u x * g x)
    (h2 : ∀ x, ‖u x‖ = Real.exp (l * x)) (h3 : Tendsto g atTop (𝓝 c)) :
    Tendsto (fun x : ℝ => logNorm (f x) / (x : EReal)) atTop (𝓝 (l : EReal)) := by
  have h4 : Tendsto (fun x : ℝ => l + Real.log ‖g x‖ / x) atTop (𝓝 (l + 0)) := by
    refine tendsto_const_nhds.add (Tendsto.div_atTop (a := Real.log ‖c‖) ?_ tendsto_id)
    exact (Real.continuousAt_log (norm_ne_zero_iff.2 hc)).tendsto.comp h3.norm
  rw [add_zero] at h4
  refine ((continuous_coe_real_ereal.tendsto l).comp h4).congr' ?_
  filter_upwards [h3.eventually_ne hc, eventually_gt_atTop 0] with x h5 h6
  have h7 : u x ≠ 0 := norm_ne_zero_iff.1 (by rw [h2]; exact Real.exp_ne_zero _)
  rw [Function.comp_apply, logNorm_of_ne (by rw [h1]; exact mul_ne_zero h7 h5), ← EReal.coe_div,
    h1, norm_mul, h2, Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.2 h5), Real.log_exp]
  congr 1
  field_simp

/-- A bounded function with period `T > 0` that is zero at `0` and not identically zero has growth
`0`, and `x⁻¹ log |f(x)|` has no limit. -/
lemma growth_periodic {f : ℝ → ℂ} {T C : ℝ} (hT : 0 < T) (h1 : Function.Periodic f T)
    (h2 : ∀ x, ‖f x‖ ≤ C) (h3 : f 0 = 0) (h4 : ∃ x, f x ≠ 0) :
    limsup (fun x : ℝ => logNorm (f x) / (x : EReal)) atTop = 0 ∧
      ¬ ∃ l : EReal, Tendsto (fun x : ℝ => logNorm (f x) / (x : EReal)) atTop (𝓝 l) := by
  obtain ⟨x₀, h4⟩ := h4
  have h5 : Tendsto (fun n : ℕ => x₀ + n * T) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hT)
  have h6 : Tendsto (fun n : ℕ => (n : ℝ) * T) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hT
  have h7 : Tendsto (fun n : ℕ => logNorm (f (x₀ + n * T)) / ((x₀ + n * T : ℝ) : EReal)) atTop
      (𝓝 0) := by
    have h8 : Tendsto (fun n : ℕ => Real.log ‖f x₀‖ / (x₀ + n * T)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h5
    refine ((continuous_coe_real_ereal.tendsto 0).comp h8).congr fun n => ?_
    rw [h1.nat_mul n x₀, logNorm_of_ne h4]
    rfl
  have h8 : ∃ᶠ x : ℝ in atTop, logNorm (f x) / (x : EReal) = ⊥ := by
    refine h6.frequently (Eventually.frequently ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h9 := h1.nat_mul n 0
    rw [zero_add, h3] at h9
    rw [h9, logNorm_zero]
    exact EReal.bot_div_of_pos_ne_top (by exact_mod_cast (by positivity : (0 : ℝ) < n * T))
      (EReal.coe_ne_top _)
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · · have h9 : Tendsto (fun x : ℝ => ((Real.log (max C 1) / x : ℝ) : EReal)) atTop (𝓝 0) :=
        (continuous_coe_real_ereal.tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id)
      rw [← h9.limsup_eq]
      refine limsup_le_limsup ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [EReal.coe_div]
      refine EReal.div_le_div_right_of_nonneg (by exact_mod_cast hx.le) (logNorm_le ?_)
      rw [Real.exp_log (by positivity)]
      exact (h2 x).trans (le_max_left _ _)
  · rw [← h7.limsup_eq]
    exact h5.limsup_comp_le_limsup (u := fun x : ℝ => logNorm (f x) / (x : EReal))
  · rintro ⟨l, hl⟩
    have h9 : l = 0 := tendsto_nhds_unique (hl.comp h5) h7
    subst h9
    exact h8 ((hl.eventually_ne (EReal.bot_lt_zero.ne')).mono fun x hx => hx)

/-! ### Trigonometric polynomials of degree one -/

/-- The function `a + b e^{iβr} + c e^{-iβr}`. -/
noncomputable def trig (a b c : ℂ) (β : ℝ) (r : ℂ) : ℂ :=
  a + b * exp (β * r * I) + c * exp (-(β * r * I))

variable {a b c : ℂ} {β θ : ℝ}

lemma norm_exp_mul_I (z : ℂ) : ‖exp (z * I)‖ = Real.exp (-z.im) := by
  rw [norm_exp]; simp

lemma ray_im (θ R : ℝ) : ((R : ℂ) * exp (θ * I)).im = R * Real.sin θ := by
  rw [im_ofReal_mul, exp_ofReal_mul_I_im]

/-- The growth on a ray in the upper half-plane. -/
lemma trig_ray_pos (hβ : 0 < β) (hc : c ≠ 0) (hθ : 0 < Real.sin θ) :
    Tendsto (fun R : ℝ => logNorm (trig a b c β (R * exp (θ * I))) / (R : EReal)) atTop
      (𝓝 ((β * Real.sin θ : ℝ) : EReal)) := by
  have h1 : ∀ R : ℝ, ‖exp (β * (R * exp (θ * I)) * I)‖ = Real.exp (-(β * Real.sin θ * R)) :=
    fun R => by rw [norm_exp_mul_I, im_ofReal_mul, ray_im]; congr 1; ring
  have h2 : Tendsto (fun R : ℝ => exp (β * (R * exp (θ * I)) * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [h1]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (mul_pos hβ hθ))
  refine tendsto_logNorm (u := fun R => exp (-(β * (R * exp (θ * I)) * I)))
    (g := fun R => a * exp (β * (R * exp (θ * I)) * I) +
      b * (exp (β * (R * exp (θ * I)) * I) * exp (β * (R * exp (θ * I)) * I)) + c) hc
    (fun R => ?_) (fun R => ?_) ?_
  · have h3 := exp_ne_zero (β * (R * exp (θ * I)) * I)
    rw [trig, exp_neg]
    field_simp
  · rw [exp_neg, norm_inv, h1, Real.exp_neg, inv_inv]
  · simpa using ((h2.const_mul a).add ((h2.mul h2).const_mul b)).add_const c

lemma trig_neg (a b c : ℂ) (β : ℝ) (r : ℂ) : trig a b c β (-r) = trig a c b β r := by
  have h1 : (β : ℂ) * -r * I = -(β * r * I) := by ring
  rw [trig, trig, h1, neg_neg]
  ring

/-- The growth on a ray in the lower half-plane. -/
lemma trig_ray_neg (hβ : 0 < β) (hb : b ≠ 0) (hθ : Real.sin θ < 0) :
    Tendsto (fun R : ℝ => logNorm (trig a b c β (R * exp (θ * I))) / (R : EReal)) atTop
      (𝓝 ((β * -Real.sin θ : ℝ) : EReal)) := by
  have h1 := trig_ray_pos (a := a) (b := c) (θ := θ + Real.pi) hβ hb
    (by rw [Real.sin_add_pi]; linarith)
  rw [Real.sin_add_pi] at h1
  refine h1.congr fun R => ?_
  have h2 : (R : ℂ) * exp ((θ + Real.pi : ℝ) * I) = -(R * exp (θ * I)) := by
    push_cast
    rw [add_mul, exp_add, exp_pi_mul_I]; ring
  rw [h2, trig_neg]

/-- The growth on the rays off the real axis. -/
lemma trig_ray (hβ : 0 < β) (hb : b ≠ 0) (hc : c ≠ 0) (hθ : Real.sin θ ≠ 0) :
    Tendsto (fun R : ℝ => logNorm (trig a b c β (R * exp (θ * I))) / (R : EReal)) atTop
      (𝓝 ((β * |Real.sin θ| : ℝ) : EReal)) := by
  rcases lt_or_gt_of_ne hθ with h1 | h1
  · rw [abs_of_neg h1]; exact trig_ray_neg hβ hb h1
  · rw [abs_of_pos h1]; exact trig_ray_pos hβ hc h1

lemma norm_trig_le (a b c : ℂ) (hβ : 0 < β) (r : ℂ) :
    ‖trig a b c β r‖ ≤ (‖a‖ + ‖b‖ + ‖c‖) * Real.exp (β * |r.im|) := by
  have h1 : ‖exp (β * r * I)‖ ≤ Real.exp (β * |r.im|) := by
    rw [norm_exp_mul_I, im_ofReal_mul, Real.exp_le_exp, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) hβ.le
  have h2 : ‖exp (-(β * r * I))‖ ≤ Real.exp (β * |r.im|) := by
    rw [← neg_mul, norm_exp_mul_I, neg_im, neg_neg, im_ofReal_mul, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hβ.le
  have h3 : 1 ≤ Real.exp (β * |r.im|) := Real.one_le_exp (by positivity)
  calc ‖trig a b c β r‖ ≤ ‖a‖ + ‖b‖ * ‖exp (β * r * I)‖ + ‖c‖ * ‖exp (-(β * r * I))‖ := by
        rw [trig, ← norm_mul, ← norm_mul]
        exact norm_add₃_le
    _ ≤ ‖a‖ * Real.exp (β * |r.im|) + ‖b‖ * Real.exp (β * |r.im|) +
          ‖c‖ * Real.exp (β * |r.im|) := by
        gcongr
        exact le_mul_of_one_le_right (norm_nonneg _) h3
    _ = _ := by ring

/-- The exponential type of `a + b e^{iβr} + c e^{-iβr}` is `β` if `(b, c) ≠ (0, 0)`. -/
lemma trig_expType (hβ : 0 < β) (h : b ≠ 0 ∨ c ≠ 0) :
    expType (trig a b c β) = (β : EReal) := by
  have key : ∀ θ : ℝ, Tendsto (fun R : ℝ => (R : ℂ) * exp (θ * I)) atTop
      (Bornology.cobounded ℂ) := fun θ => by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_abs_atTop_atTop.congr fun R => ?_
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs]
  have low : ∀ θ : ℝ, Tendsto (fun R : ℝ => logNorm (trig a b c β (R * exp (θ * I))) /
      (R : EReal)) atTop (𝓝 (β : EReal)) → (β : EReal) ≤ expType (trig a b c β) := fun θ h1 => by
    rw [← h1.limsup_eq]
    refine le_trans (le_of_eq (limsup_congr ?_)) ((key θ).limsup_comp_le_limsup
      (u := fun r : ℂ => logNorm (trig a b c β r) / (‖r‖ : EReal)))
    filter_upwards [eventually_gt_atTop 0] with R hR
    simp only [Function.comp_apply]
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hR.le]
  refine le_antisymm ?_ ?_
  · set C := max (‖a‖ + ‖b‖ + ‖c‖) 1
    have h1 : Tendsto (fun r : ℂ => ((Real.log C / ‖r‖ + β : ℝ) : EReal))
        (Bornology.cobounded ℂ) (𝓝 β) := by
      refine (continuous_coe_real_ereal.tendsto β).comp ?_
      have := (tendsto_const_nhds (x := Real.log C)).div_atTop
        (tendsto_norm_cobounded_atTop (E := ℂ))
      simpa using this.add_const β
    rw [← h1.limsup_eq]
    refine limsup_le_limsup ?_
    have h2 : ∀ᶠ r : ℂ in Bornology.cobounded ℂ, 0 < ‖r‖ :=
      tendsto_norm_cobounded_atTop.eventually_gt_atTop 0
    filter_upwards [h2] with r hr
    have h3 : Real.log C / ‖r‖ + β = (Real.log C + β * ‖r‖) / ‖r‖ := by field_simp
    rw [h3, EReal.coe_div]
    refine EReal.div_le_div_right_of_nonneg (by exact_mod_cast hr.le) (logNorm_le ?_)
    rw [Real.exp_add, Real.exp_log (by positivity)]
    refine (norm_trig_le a b c hβ r).trans ?_
    gcongr
    · exact le_max_left _ _
    · exact abs_im_le_norm r
  · rcases h with h | h
    · refine low (-(Real.pi / 2)) ?_
      have := trig_ray_neg (a := a) (c := c) (θ := -(Real.pi / 2)) hβ h (by simp)
      simpa using this
    · refine low (Real.pi / 2) ?_
      have := trig_ray_pos (a := a) (b := b) (θ := Real.pi / 2) hβ h (by simp)
      simpa using this

lemma trig_exists_ne (hβ : 0 < β) (hb : b ≠ 0) : ∃ x : ℝ, trig a b c β x ≠ 0 := by
  by_contra h
  push Not at h
  have hβ' : (β : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ.ne'
  have h1 := h 0
  have h2 := h (Real.pi / β)
  have h3 := h (Real.pi / 2 / β)
  have h4 : (β : ℂ) * ((Real.pi / β : ℝ) : ℂ) * I = Real.pi * I := by push_cast; field_simp
  have h5 : (β : ℂ) * ((Real.pi / 2 / β : ℝ) : ℂ) * I = Real.pi / 2 * I := by
    push_cast; field_simp
  rw [trig] at h1 h2 h3
  rw [h4, exp_neg, exp_pi_mul_I] at h2
  rw [h5, exp_neg, exp_pi_div_two_mul_I, inv_I] at h3
  norm_num at h1 h2
  have h6 : b + c = 0 := by linear_combination (h1 - h2) / 2
  have h7 : a = 0 := by linear_combination (h1 + h2) / 2
  have h8 : I * (b - c) = 0 := by linear_combination h3 - h7
  have h9 := (mul_eq_zero.1 h8).resolve_left I_ne_zero
  exact hb (by linear_combination (h6 + h9) / 2)

/-- On the two real rays the function `a + b e^{iβr} + c e^{-iβr}`, if it is zero at `0` and
`b ≠ 0`, is bounded, has infinitely many zeros and growth `0`, and the ordinary limit does not
exist. -/
lemma trig_real (hβ : 0 < β) (hb : b ≠ 0) (h0 : a + b + c = 0) (hθ : Real.sin θ = 0) :
    (∃ C : ℝ, ∀ R : ℝ, ‖trig a b c β (R * exp (θ * I))‖ ≤ C) ∧
      (∀ n : ℕ, trig a b c β ((n * (2 * Real.pi / β) : ℝ) * exp (θ * I)) = 0) ∧
      rayGrowth (trig a b c β) θ = 0 ∧
      ¬ ∃ l : EReal, Tendsto (fun R : ℝ => logNorm (trig a b c β (R * exp (θ * I))) / (R : EReal))
        atTop (𝓝 l) := by
  have hβ' : (β : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ.ne'
  obtain ⟨e, he, he'⟩ : ∃ e : ℝ, exp (θ * I) = e ∧ (e = 1 ∨ e = -1) := by
    refine ⟨Real.cos θ, ?_, ?_⟩
    · rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, hθ]; simp
    · have := Real.sin_sq_add_cos_sq θ
      rw [hθ] at this
      exact sq_eq_one_iff.1 (by linarith)
  have h1 : Function.Periodic (fun R : ℝ => trig a b c β (R * exp (θ * I)))
      (2 * Real.pi / β) := fun R => by
    have h2 : ∀ x : ℝ, trig a b c β ((x + 2 * Real.pi / β : ℝ) : ℂ) = trig a b c β x :=
      fun x => by
        have h3 : (β : ℂ) * ((x + 2 * Real.pi / β : ℝ) : ℂ) * I =
            β * x * I + 2 * Real.pi * I := by push_cast; field_simp
        rw [trig, h3, neg_add, exp_add, exp_add, exp_neg (2 * Real.pi * I), exp_two_pi_mul_I]
        simp [trig]
    simp only [he]
    rcases he' with rfl | rfl
    · simpa using h2 R
    · have h3 := h2 (-(R + 2 * Real.pi / β))
      have h4 : -(R + 2 * Real.pi / β) + 2 * Real.pi / β = -R := by ring
      rw [h4] at h3
      rw [← ofReal_mul, ← ofReal_mul, mul_neg_one, mul_neg_one, h3]
  have h2 : ∀ R : ℝ, ‖trig a b c β (R * exp (θ * I))‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := fun R => by
    have := norm_trig_le a b c hβ (R * exp (θ * I))
    rwa [ray_im, hθ, mul_zero, abs_zero, mul_zero, Real.exp_zero, mul_one] at this
  have h3 : trig a b c β ((0 : ℝ) * exp (θ * I)) = 0 := by simpa [trig] using h0
  obtain ⟨x, hx⟩ := trig_exists_ne (a := a) (c := c) hβ hb
  obtain ⟨h4, h5⟩ := growth_periodic (by positivity) h1 h2 h3 ⟨e * x, by
    rw [he, ofReal_mul, mul_right_comm, ← ofReal_mul]
    rcases he' with rfl | rfl <;> simpa using hx⟩
  refine ⟨⟨_, h2⟩, fun n => ?_, h4, h5⟩
  have := h1.nat_mul n 0
  simp only [zero_add] at this
  rw [this, h3]

/-! ### Proposition 7.5 -/

/-- The coboundary `ψ(s) - ψ(s - rh)` of a profile `ψ` at the step `h`. -/
def cob (h : ℝ) (ψ : ℂ → ℂ) (r s : ℂ) : ℂ := ψ s - ψ (s - r * h)

/-- The deformation `E_cos` of Proposition 7.5, with the profile `cos(2πqs)`, at the step `p/q`. -/
noncomputable def cosCob (p q : ℕ) : ℂ → ℂ → ℂ :=
  cob ((p : ℝ) / q) fun s => cos (2 * Real.pi * q * s)

/-- The deformation `E_sin` of Proposition 7.5, with the profile `sin(2πqs)`, at the step `p/q`. -/
noncomputable def sinCob (p q : ℕ) : ℂ → ℂ → ℂ :=
  cob ((p : ℝ) / q) fun s => sin (2 * Real.pi * q * s)

/-- The coboundary of the `n`-th Fourier mode `e^{2πinqs}` at the step `p/q`. -/
noncomputable def modeCob (n : ℤ) (p q : ℕ) : ℂ → ℂ → ℂ :=
  cob ((p : ℝ) / q) fun s => exp (2 * Real.pi * I * n * q * s)

/-- Proposition 7.5, eq. (41), for the two profiles at any step `h`. -/
theorem cob_factor (q : ℕ) (h : ℝ) (r s : ℂ) :
    cob h (fun s => cos (2 * Real.pi * q * s)) r s =
        -2 * sin (Real.pi * q * r * h) * sin (Real.pi * q * (2 * s - r * h)) ∧
      cob h (fun s => sin (2 * Real.pi * q * s)) r s =
        2 * sin (Real.pi * q * r * h) * cos (Real.pi * q * (2 * s - r * h)) := by
  have h1 : (2 * Real.pi * q * s + 2 * Real.pi * q * (s - r * h)) / 2 =
      Real.pi * q * (2 * s - r * h) := by ring
  have h2 : (2 * Real.pi * q * s - 2 * Real.pi * q * (s - r * h)) / 2 = Real.pi * q * r * h := by
    ring
  constructor
  · rw [cob, cos_sub_cos, h1, h2]; ring
  · rw [cob, sin_sub_sin, h1, h2]

/-- Proposition 7.5, eq. (42), for any step `h`. -/
theorem cob_invariant (q : ℕ) (h : ℝ) (r s : ℂ) :
    cob h (fun s => cos (2 * Real.pi * q * s)) r s ^ 2 +
      cob h (fun s => sin (2 * Real.pi * q * s)) r s ^ 2 = 4 * sin (Real.pi * q * r * h) ^ 2 := by
  rw [(cob_factor q h r s).1, (cob_factor q h r s).2]
  linear_combination 4 * sin (Real.pi * q * r * h) ^ 2 *
    sin_sq_add_cos_sq (Real.pi * q * (2 * s - r * h) : ℂ)

section Step

variable {p q : ℕ}

lemma step_mul (hq : 0 < q) (r : ℂ) :
    (Real.pi : ℂ) * q * r * ((p : ℝ) / q : ℝ) = Real.pi * (p * r) := by
  have : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  push_cast
  field_simp

lemma sin_envelope (hp : 0 < p) (hq : 0 < q) (r : ℂ) :
    sin (Real.pi * q * r * ((p : ℝ) / q : ℝ)) = 0 ↔ ∃ m : ℤ, r = m / p := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [step_mul hq, sin_eq_zero_iff]
  refine exists_congr fun m => ⟨fun h1 => ?_, fun h1 => ?_⟩
  · rw [mul_comm (m : ℂ)] at h1
    rw [← mul_left_cancel₀ hpi h1]; field_simp
  · rw [h1]; field_simp

/-- Proposition 7.5 (i): `E_cos(r, s) = 0` for every `s` exactly when `r ∈ (1/p)ℤ`, and the same for
`E_sin`. -/
theorem cob_eq_zero_iff (hp : 0 < p) (hq : 0 < q) (r : ℂ) :
    ((∀ s, cosCob p q r s = 0) ↔ ∃ m : ℤ, r = m / p) ∧
      ((∀ s, sinCob p q r s = 0) ↔ ∃ m : ℤ, r = m / p) := by
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [← sin_envelope hp hq]
  constructor
  · constructor
    · intro h1
      have h2 := h1 ((1 / (2 * q) + r * ((p : ℝ) / q : ℝ)) / 2)
      rw [cosCob, (cob_factor _ _ _ _).1] at h2
      have h3 : (Real.pi : ℂ) * q * (2 * ((1 / (2 * q) + r * ((p : ℝ) / q : ℝ)) / 2) -
          r * ((p : ℝ) / q : ℝ)) = Real.pi / 2 := by field_simp; ring
      rw [h3, sin_pi_div_two, mul_one] at h2
      simpa using h2
    · intro h1 s
      rw [cosCob, (cob_factor _ _ _ _).1, h1]; ring
  · constructor
    · intro h1
      have h2 := h1 (r * ((p : ℝ) / q : ℝ) / 2)
      rw [sinCob, (cob_factor _ _ _ _).2] at h2
      have h3 : (Real.pi : ℂ) * q * (2 * (r * ((p : ℝ) / q : ℝ) / 2) - r * ((p : ℝ) / q : ℝ)) =
          0 := by ring
      rw [h3, cos_zero, mul_one] at h2
      simpa using h2
    · intro h1 s
      rw [sinCob, (cob_factor _ _ _ _).2, h1]; ring

lemma cosCob_eq_trig (hq : 0 < q) (s : ℂ) : (fun r => cosCob p q r s) =
    trig (cos (2 * Real.pi * q * s)) (-(exp (-(2 * Real.pi * q * s * I)) / 2))
      (-(exp (2 * Real.pi * q * s * I) / 2)) (2 * Real.pi * p) := by
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  funext r
  have h1 : 2 * (Real.pi : ℂ) * q * (s - r * ((p : ℝ) / q : ℝ)) * I =
      2 * Real.pi * q * s * I + -(((2 * Real.pi * p : ℝ) : ℂ) * r * I) := by
    push_cast; field_simp; ring
  rw [cosCob, cob, trig, cos.eq_1 (2 * Real.pi * q * (s - r * ((p : ℝ) / q : ℝ))), neg_mul, h1,
    neg_add, neg_neg, exp_add, exp_add]
  ring

lemma sinCob_eq_trig (hq : 0 < q) (s : ℂ) : (fun r => sinCob p q r s) =
    trig (sin (2 * Real.pi * q * s)) (-(exp (-(2 * Real.pi * q * s * I)) * I / 2))
      (exp (2 * Real.pi * q * s * I) * I / 2) (2 * Real.pi * p) := by
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  funext r
  have h1 : 2 * (Real.pi : ℂ) * q * (s - r * ((p : ℝ) / q : ℝ)) * I =
      2 * Real.pi * q * s * I + -(((2 * Real.pi * p : ℝ) : ℂ) * r * I) := by
    push_cast; field_simp; ring
  rw [sinCob, cob, trig, sin.eq_1 (2 * Real.pi * q * (s - r * ((p : ℝ) / q : ℝ))), neg_mul, h1,
    neg_add, neg_neg, exp_add, exp_add]
  ring

lemma cos_data (s : ℂ) (q : ℕ) :
    -(exp (-(2 * Real.pi * q * s * I)) / 2) ≠ 0 ∧ -(exp (2 * Real.pi * q * s * I) / 2) ≠ 0 ∧
      cos (2 * Real.pi * q * s) + -(exp (-(2 * Real.pi * q * s * I)) / 2) +
        -(exp (2 * Real.pi * q * s * I) / 2) = 0 := by
  refine ⟨neg_ne_zero.2 (div_ne_zero (exp_ne_zero _) two_ne_zero),
    neg_ne_zero.2 (div_ne_zero (exp_ne_zero _) two_ne_zero), ?_⟩
  rw [cos, neg_mul]; ring

lemma sin_data (s : ℂ) (q : ℕ) :
    -(exp (-(2 * Real.pi * q * s * I)) * I / 2) ≠ 0 ∧ exp (2 * Real.pi * q * s * I) * I / 2 ≠ 0 ∧
      sin (2 * Real.pi * q * s) + -(exp (-(2 * Real.pi * q * s * I)) * I / 2) +
        exp (2 * Real.pi * q * s * I) * I / 2 = 0 := by
  refine ⟨neg_ne_zero.2 (div_ne_zero (mul_ne_zero (exp_ne_zero _) I_ne_zero) two_ne_zero),
    div_ne_zero (mul_ne_zero (exp_ne_zero _) I_ne_zero) two_ne_zero, ?_⟩
  rw [sin, neg_mul]; ring

/-- Proposition 7.5 (ii), off the real axis: `R⁻¹ log |E(R e^{iθ}, s)| → 2πp |sin θ|`, for both
`E_cos` and `E_sin`. -/
theorem cob_ray_tendsto (hp : 0 < p) (hq : 0 < q) (s : ℂ) {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    Tendsto (fun R : ℝ => logNorm (cosCob p q (R * exp (θ * I)) s) / (R : EReal)) atTop
        (𝓝 ((2 * Real.pi * p * |Real.sin θ| : ℝ) : EReal)) ∧
      Tendsto (fun R : ℝ => logNorm (sinCob p q (R * exp (θ * I)) s) / (R : EReal)) atTop
        (𝓝 ((2 * Real.pi * p * |Real.sin θ| : ℝ) : EReal)) := by
  have hβ : 0 < 2 * Real.pi * p := by positivity
  obtain ⟨h1, h2, -⟩ := cos_data s q
  obtain ⟨h3, h4, -⟩ := sin_data s q
  constructor
  · have := trig_ray (a := cos (2 * Real.pi * q * s)) hβ h1 h2 hθ
    rwa [← cosCob_eq_trig hq] at this
  · have := trig_ray (a := sin (2 * Real.pi * q * s)) hβ h3 h4 hθ
    rwa [← sinCob_eq_trig hq] at this

/-- Proposition 7.5 (ii) on the two real rays, `sin θ = 0`: `E_cos` and `E_sin` are bounded
functions of `R` that vanish at the `R = n/p`, and `R⁻¹ log |E(R e^{iθ}, s)|` has no limit, not even
an infinite one. -/
theorem cob_ray_real (hp : 0 < p) (hq : 0 < q) (s : ℂ) {θ : ℝ} (hθ : Real.sin θ = 0) :
    ((∃ C : ℝ, ∀ R : ℝ, ‖cosCob p q (R * exp (θ * I)) s‖ ≤ C) ∧
      (∀ n : ℕ, cosCob p q ((n / p : ℝ) * exp (θ * I)) s = 0) ∧
      ¬ ∃ l : EReal, Tendsto (fun R : ℝ => logNorm (cosCob p q (R * exp (θ * I)) s) /
        (R : EReal)) atTop (𝓝 l)) ∧
    (∃ C : ℝ, ∀ R : ℝ, ‖sinCob p q (R * exp (θ * I)) s‖ ≤ C) ∧
      (∀ n : ℕ, sinCob p q ((n / p : ℝ) * exp (θ * I)) s = 0) ∧
      ¬ ∃ l : EReal, Tendsto (fun R : ℝ => logNorm (sinCob p q (R * exp (θ * I)) s) /
        (R : EReal)) atTop (𝓝 l) := by
  have hβ : 0 < 2 * Real.pi * p := by positivity
  have h0 : ∀ n : ℕ, (n : ℝ) * (2 * Real.pi / (2 * Real.pi * p)) = n / p := fun n => by
    field_simp
  obtain ⟨h1, -, h2⟩ := cos_data s q
  obtain ⟨h3, -, h4⟩ := sin_data s q
  constructor
  · have := trig_real hβ h1 h2 hθ
    rw [← cosCob_eq_trig (p := p) hq] at this
    simp only [h0] at this
    exact ⟨this.1, this.2.1, this.2.2.2⟩
  · have := trig_real hβ h3 h4 hθ
    rw [← sinCob_eq_trig (p := p) hq] at this
    simp only [h0] at this
    exact ⟨this.1, this.2.1, this.2.2.2⟩

/-- Proposition 7.5 (ii), eq. (43): `limsup_{R → ∞} R⁻¹ log |E(R e^{iθ}, s)| = 2πp |sin θ|` for
every `θ` and `s`, for both `E_cos` and `E_sin`. -/
theorem cob_rayGrowth (hp : 0 < p) (hq : 0 < q) (s : ℂ) (θ : ℝ) :
    rayGrowth (fun r => cosCob p q r s) θ = ((2 * Real.pi * p * |Real.sin θ| : ℝ) : EReal) ∧
      rayGrowth (fun r => sinCob p q r s) θ = ((2 * Real.pi * p * |Real.sin θ| : ℝ) : EReal) := by
  by_cases hθ : Real.sin θ = 0
  · have hβ : 0 < 2 * Real.pi * p := by positivity
    obtain ⟨h1, -, h2⟩ := cos_data s q
    obtain ⟨h3, -, h4⟩ := sin_data s q
    rw [cosCob_eq_trig hq, sinCob_eq_trig hq, (trig_real hβ h1 h2 hθ).2.2.1,
      (trig_real hβ h3 h4 hθ).2.2.1, hθ]
    simp
  · exact ⟨(cob_ray_tendsto hp hq s hθ).1.limsup_eq, (cob_ray_tendsto hp hq s hθ).2.limsup_eq⟩

/-- Proposition 7.5: `E_cos` and `E_sin` have exponential type `2πp` in `r`. -/
theorem cob_expType (hp : 0 < p) (hq : 0 < q) (s : ℂ) :
    expType (fun r => cosCob p q r s) = ((2 * Real.pi * p : ℝ) : EReal) ∧
      expType (fun r => sinCob p q r s) = ((2 * Real.pi * p : ℝ) : EReal) := by
  have hβ : 0 < 2 * Real.pi * p := by positivity
  rw [cosCob_eq_trig hq, sinCob_eq_trig hq]
  exact ⟨trig_expType hβ (.inl (cos_data s q).1), trig_expType hβ (.inl (sin_data s q).1)⟩

/-- Proposition 7.5, the last statement: the coboundary of the `n`-th Fourier mode, `n ≠ 0`, has
exponential type `2π|n|p` in `r`. -/
theorem modeCob_expType (hp : 0 < p) (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) (s : ℂ) :
    expType (fun r => modeCob n p q r s) = ((2 * Real.pi * |(n : ℝ)| * p : ℝ) : EReal) := by
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  have hn' : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hn)
  have hβ : 0 < 2 * Real.pi * |(n : ℝ)| * p := by positivity
  have h0 : ∀ r : ℂ, modeCob n p q r s = exp (2 * Real.pi * I * n * q * s) -
      exp (2 * Real.pi * I * n * q * s) * exp (-(2 * Real.pi * n * p * r * I)) := fun r => by
    rw [modeCob, cob, ← exp_add]
    congr 2
    push_cast; field_simp; ring
  have h1 := exp_ne_zero (2 * Real.pi * I * n * q * s)
  rcases lt_or_gt_of_ne hn with h2 | h2
  · have h3 : (fun r => modeCob n p q r s) = trig (exp (2 * Real.pi * I * n * q * s))
        (-exp (2 * Real.pi * I * n * q * s)) 0 (2 * Real.pi * |(n : ℝ)| * p) := by
      funext r
      have h4 : (((2 * Real.pi * |(n : ℝ)| * p : ℝ) : ℂ) * r * I) =
          -(2 * Real.pi * n * p * r * I) := by
        rw [abs_of_neg (by exact_mod_cast h2)]; push_cast; ring
      rw [h0, trig, h4]; ring
    rw [h3, trig_expType hβ (.inl (neg_ne_zero.2 h1))]
  · have h3 : (fun r => modeCob n p q r s) = trig (exp (2 * Real.pi * I * n * q * s)) 0
        (-exp (2 * Real.pi * I * n * q * s)) (2 * Real.pi * |(n : ℝ)| * p) := by
      funext r
      have h4 : (((2 * Real.pi * |(n : ℝ)| * p : ℝ) : ℂ) * r * I) =
          2 * Real.pi * n * p * r * I := by
        rw [abs_of_pos (by exact_mod_cast h2)]; push_cast; ring
      rw [h0, trig, h4]; ring
    rw [h3, trig_expType hβ (.inr (neg_ne_zero.2 h1))]

/-- The remark after Theorem 7.3: the profile `sin(2πqs)` gives a nontrivial deformation, and its
exponent takes the value `2` at the real point `r = 1/(2p)`, `s = 1/(4q)`. -/
theorem sinCob_eq_two (hp : 0 < p) (hq : 0 < q) : sinCob p q (1 / (2 * p)) (1 / (4 * q)) = 2 := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  have h1 : 2 * (Real.pi : ℂ) * q * (1 / (4 * q)) = Real.pi / 2 := by field_simp; ring
  have h2 : 2 * (Real.pi : ℂ) * q * (1 / (4 * q) - 1 / (2 * p) * ((p : ℝ) / q : ℝ)) =
      -(Real.pi / 2) := by push_cast; field_simp; ring
  rw [sinCob, cob, h1, h2, sin_neg, sin_pi_div_two]
  norm_num

/-- Proposition 7.5, the last clause: a periodic entire profile need not give finite exponential
type. For `ψ(s) = exp(e^{2πiqs})`, which is entire with period `1/q`, the coboundary has exponential
type `∞` in `r` for every `s`. -/
theorem exp_exp_expType (hp : 0 < p) (hq : 0 < q) (s : ℂ) :
    Differentiable ℂ (fun s : ℂ => exp (exp (2 * Real.pi * I * q * s))) ∧
      Function.Periodic (fun s : ℂ => exp (exp (2 * Real.pi * I * q * s))) (1 / q) ∧
      expType (fun r => cob ((p : ℝ) / q) (fun s => exp (exp (2 * Real.pi * I * q * s))) r s) =
        ⊤ := by
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine ⟨by fun_prop, fun s => ?_, ?_⟩
  · have h1 : 2 * Real.pi * I * q * (s + 1 / q) = 2 * Real.pi * I * q * s + 2 * Real.pi * I := by
      field_simp
    simp only [h1, exp_add, exp_two_pi_mul_I, mul_one]
  set w := exp (2 * Real.pi * I * q * s) with hw
  have hw0 : w ≠ 0 := exp_ne_zero _
  set x : ℝ := arg w / (2 * Real.pi * p) with hx
  -- along `r = x + iR` the inner exponential is a positive real number
  set b : ℝ := 2 * Real.pi * p with hb
  have hb0 : 0 < b := by positivity
  have h1 : ∀ R : ℝ, cob ((p : ℝ) / q) (fun s => exp (exp (2 * Real.pi * I * q * s)))
      (x + R * I) s = exp w - exp ((‖w‖ * Real.exp (b * R) : ℝ) : ℂ) := fun R => by
    have h2 : 2 * (Real.pi : ℂ) * I * q * (s - (x + R * I) * ((p : ℝ) / q : ℝ)) =
        2 * Real.pi * I * q * s + (-(arg w * I) + ((b * R : ℝ) : ℂ)) := by
      have h3 : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb0.ne'
      have h4 : (b : ℂ) = 2 * Real.pi * p := by rw [hb]; push_cast; ring
      have h5 : (x : ℂ) * (2 * Real.pi * p) = arg w := by
        rw [hx, ← h4]; push_cast; field_simp
      push_cast
      rw [h4]
      field_simp
      linear_combination (-I) * h5 - 2 * Real.pi * p * R * I_sq
    have h3 : w * exp (-(arg w * I)) = ‖w‖ := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I w]
      rw [mul_assoc, ← exp_add, norm_mul_exp_arg_mul_I, add_neg_cancel, exp_zero, mul_one]
    rw [cob, h2, exp_add, exp_add, ← hw, ← mul_assoc, h3]
    push_cast; rfl
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have key : Tendsto (fun R : ℝ => (x : ℂ) + R * I) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun R => ?_) tendsto_id
    have := abs_im_le_norm ((x : ℂ) + R * I)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero, zero_add,
      add_zero] at this
    exact (le_abs_self R).trans this
  refine EReal.eq_top_iff_forall_lt _ |>.2 fun M => ?_
  suffices h : ((M + 1 : ℝ) : EReal) ≤ expType (fun r => cob ((p : ℝ) / q)
      (fun s => exp (exp (2 * Real.pi * I * q * s))) r s) from
    (EReal.coe_lt_coe_iff.2 (lt_add_one M)).trans_le h
  refine le_limsup_of_frequently_le' (key.frequently (Eventually.frequently ?_))
  set N := max (M + 1) 0 with hN
  set K := ‖exp w‖ with hK
  set L := Real.log (1 + K) with hL
  have hK0 : 0 ≤ K := norm_nonneg _
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hN0 : 0 ≤ N := le_max_right _ _
  set A := N + N * |x| + L with hA
  have hA0 : 0 ≤ A := by positivity
  set m := ‖w‖ * b ^ 2 / 2 with hm
  have hm0 : 0 < m := by positivity
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (A / m)] with R hR1 hR2
  have h2 : A ≤ m * R := by rwa [div_le_iff₀ hm0, mul_comm] at hR2
  have h3 : N * (|x| + R) + L ≤ ‖w‖ * Real.exp (b * R) := by
    have h4 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ b * R)
    have h5 : (b * R) ^ 2 / 2 ≤ Real.exp (b * R) := by
      have : 0 ≤ b * R := by positivity
      linarith
    have h6 : m * R * R ≤ ‖w‖ * Real.exp (b * R) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h5 hn.le)
      rw [hm]; ring
    have h7 : A * R ≤ m * R * R := mul_le_mul_of_nonneg_right h2 (by linarith)
    have h8 : N * |x| + L ≤ (N * |x| + L) * R :=
      le_mul_of_one_le_right (by positivity) hR1
    have h9 : A * R = N * R + (N * |x| + L) * R := by rw [hA]; ring
    linarith
  have h4 : Real.exp (N * (|x| + R)) ≤ ‖cob ((p : ℝ) / q)
      (fun s => exp (exp (2 * Real.pi * I * q * s))) (x + R * I) s‖ := by
    rw [h1, norm_sub_rev]
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_exp, ofReal_re, ← hK]
    have h5 := Real.exp_le_exp.2 h3
    rw [Real.exp_add, hL, Real.exp_log (by linarith)] at h5
    have h6 : 1 ≤ Real.exp (N * (|x| + R)) := Real.one_le_exp (by positivity)
    nlinarith
  have h5 : ‖(x : ℂ) + R * I‖ ≤ |x| + R := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ R)]
  have h6 : 0 < ‖(x : ℂ) + R * I‖ := by
    have := abs_im_le_norm ((x : ℂ) + R * I)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero, zero_add,
      add_zero] at this
    exact (abs_pos.2 (by linarith : R ≠ 0)).trans_le this
  rw [EReal.le_div_iff_mul_le (by exact_mod_cast h6) (EReal.coe_ne_top _), ← EReal.coe_mul]
  refine le_trans ?_ (le_logNorm h4)
  rw [EReal.coe_le_coe_iff]
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) h6.le).trans
    (mul_le_mul_of_nonneg_left h5 hN0)

end Step

end GindikinRank
