/-
"The Barnes--Gindikin Symbol at Fractional Rank", eq. (5): the Hurwitz zeta function
`ζ_H(z, a) = ∑_{m ≥ 0} (a + m)^{-z}`, its continuation to `z = 0`, its value `1/2 - a` there, and
the Lerch formula `∂_z ζ_H(z, a)|_{z = 0} = log Γ(a) - (1/2) log 2π` for `Re a > 0`.

The paper cites the Lerch formula. It is proved here for real `a > 0` as follows. The derivative
`ℓ(a)` satisfies `ℓ(a + 1) = ℓ(a) + log a` and is convex, because
`ℓ(a) = a log a - a - (1/2) log a + ∫₀^∞ v(t) e^{-at} dt` with `v ≥ 0`. By the theorem of Bohr and
Mollerup `ℓ - log Γ` is constant, and Stirling's formula gives the constant. For complex `a` the
formula follows from the identity theorem, with the branch of `log Γ` that is real for real `a`.
-/
import GindikinRank.Elementary
import GindikinRank.Kernel
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Stirling

namespace GindikinRank

open Set Filter Topology MeasureTheory Complex

variable {a z : ℂ}

/-- The kernel of `u(t) = 1/(1 - e^{-t}) = 1/t + 1/2 + t v(t)`. -/
noncomputable def kernelOne : Kernel where
  c₂ := 0
  c₁ := 1
  c₀ := 1 / 2
  κ t := geoV t

lemma kernelOne_good : kernelOne.Good 0 where
  cont := continuous_ofReal.comp_continuousOn continuousOn_geoV
  bdd := ⟨4, fun t ht => by
    rw [kernelOne, norm_real, Real.norm_eq_abs, zero_mul, Real.exp_zero, mul_one]
    exact abs_geoV_le ht⟩
  nonneg := le_rfl

lemma kernelOne_fn {t : ℝ} (ht : 0 < t) : kernelOne.fn t = (geo t : ℝ) := by
  rw [Kernel.fn, kernelOne, geo_eq ht]
  push_cast; ring

/-- The Hurwitz zeta function `ζ_H(z, a)`, continued to `Re z > -1`, `z ≠ 1`, for `Re a > 0`. -/
noncomputable def hurwitz (z a : ℂ) : ℂ := kernelOne.zeta z a

lemma hasSum_geo {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ => Real.exp (-((m : ℝ) * t))) (geo t) := by
  have h1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine (hasSum_geometric_of_lt_one (Real.exp_pos _).le h1).congr_fun fun m => ?_
  rw [← Real.exp_nat_mul]
  congr 1; ring

/-- `ζ_H(z, a) = ∑_{m ≥ 0} (a + m)^{-z}` for `Re z > 2`. -/
theorem hurwitz_hasSum (ha : 0 < a.re) (hz : 2 < z.re) :
    HasSum (fun m : ℕ => (a + m) ^ (-z)) (hurwitz z a) := by
  have := Kernel.hasSum_zeta kernelOne_good (p := fun m : ℕ => (m : ℝ)) (fun m => m.cast_nonneg)
    (fun t ht => kernelOne_fn ht) (fun t ht => hasSum_geo ht) ha hz
  simpa [hurwitz] using this

/-- `ζ_H(0, a) = 1/2 - a`. -/
theorem hurwitz_zero (a : ℂ) : hurwitz 0 a = 1 / 2 - a := by
  rw [hurwitz, Kernel.zeta_zero, kernelOne]; ring

/-- The derivative `∂_z ζ_H(z, a)|_{z = 0}`. -/
noncomputable def lerch (a : ℂ) : ℂ := kernelOne.logGamma a

theorem hasDerivAt_hurwitz (ha : 0 < a.re) : HasDerivAt (fun z => hurwitz z a) (lerch a) 0 :=
  Kernel.hasDerivAt_zeta kernelOne_good ha

/-- `ζ_H(z, a) - ζ_H(z, a + 1) = a^{-z}` for `Re z > 2`. -/
lemma hurwitz_sub (ha : 0 < a.re) (hz : 2 < z.re) :
    hurwitz z a - hurwitz z (a + 1) = a ^ (-z) := by
  have ha' : 0 < (a + 1).re := by rw [add_re, one_re]; linarith
  have h1 := (hasSum_nat_add_iff' 1).2 (hurwitz_hasSum ha hz)
  have h2 := hurwitz_hasSum ha' hz
  have h3 : (fun m : ℕ => (a + ((m + 1 : ℕ) : ℂ)) ^ (-z)) = fun m : ℕ => (a + 1 + m) ^ (-z) := by
    funext m; congr 1; push_cast; ring
  rw [h3] at h1
  have h4 := h1.unique h2
  rw [← h4]
  simp

/-- `ℓ(a) - ℓ(a + 1) = -log a`. -/
lemma lerch_sub (ha : 0 < a.re) : lerch a - lerch (a + 1) = -log a := by
  have ha' : 0 < (a + 1).re := by rw [add_re, one_re]; linarith
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; exact lt_irrefl _ ha
  have h1 : (fun z => hurwitz z a - hurwitz z (a + 1)) =ᶠ[𝓝 0] fun z => a ^ (-z) := by
    refine Cont.eventuallyEq_zero ((Kernel.cont_zeta kernelOne_good ha).sub
      (Kernel.cont_zeta kernelOne_good ha')) (cont_of_differentiableOn fun z _ => ?_)
      fun z hz => hurwitz_sub ha hz
    exact (differentiableAt_id.neg.const_cpow (.inl ha0)).differentiableWithinAt
  have h2 := (hasDerivAt_hurwitz ha).sub (hasDerivAt_hurwitz ha')
  have h3 := ((hasDerivAt_id (0 : ℂ)).neg.const_cpow (c := a) (.inl ha0)).congr_of_eventuallyEq h1
  have h4 := h2.unique h3
  rw [h4]; simp

/-! ### The Lerch formula -/

/-- `∫₀^∞ v(t) e^{-xt} dt`. -/
noncomputable def lerchTail (x : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), geoV t * Real.exp (-(x * t))

/-- The real form of `ℓ`. -/
noncomputable def lerchReal (x : ℝ) : ℝ :=
  x * Real.log x - x - Real.log x / 2 + lerchTail x

lemma lerch_ofReal {x : ℝ} (hx : 0 < x) : lerch x = lerchReal x := by
  have h1 : mellin (damp kernelOne.κ x) 1 = (lerchTail x : ℝ) := by
    rw [mellin, lerchTail, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [damp, kernelOne, sub_self, cpow_zero, one_smul]
    push_cast; rfl
  rw [lerch, Kernel.logGamma, h1, lerchReal]
  simp only [kernelOne]
  rw [← ofReal_log hx.le]
  push_cast; ring

lemma integrableOn_lerchTail {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => geoV t * Real.exp (-(x * t))) (Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ => 4 * Real.exp (-x * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul 4
  refine h1.mono' (ContinuousOn.aestronglyMeasurable (continuousOn_geoV.mul (by fun_prop))
    measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun t ht => ?_))
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, neg_mul]
  gcongr
  exact abs_geoV_le ht

lemma convexOn_lerchTail : ConvexOn ℝ (Ioi 0) lerchTail := by
  refine ⟨convex_Ioi 0, fun x hx y hy α β hα hβ hαβ => ?_⟩
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have h0 : 0 < α • x + β • y := (convex_Ioi (0 : ℝ)) hx hy hα hβ hαβ
  rw [lerchTail, lerchTail, lerchTail]
  simp only [smul_eq_mul] at h0 ⊢
  rw [← integral_const_mul,
    ← integral_const_mul, ← integral_add ((integrableOn_lerchTail hx').const_mul α)
      ((integrableOn_lerchTail hy').const_mul β)]
  refine setIntegral_mono_on (integrableOn_lerchTail h0)
    (((integrableOn_lerchTail hx').const_mul α).add ((integrableOn_lerchTail hy').const_mul β))
    measurableSet_Ioi fun t ht => ?_
  have h1 := convexOn_exp.2 (mem_univ (-(x * t))) (mem_univ (-(y * t))) hα hβ hαβ
  simp only [smul_eq_mul] at h1 ⊢
  have h2 : -((α * x + β * y) * t) = α * -(x * t) + β * -(y * t) := by ring
  rw [h2]
  calc geoV t * Real.exp (α * -(x * t) + β * -(y * t))
      ≤ geoV t * (α * Real.exp (-(x * t)) + β * Real.exp (-(y * t))) :=
        mul_le_mul_of_nonneg_left h1 (geoV_nonneg ht)
    _ = _ := by ring

lemma convexOn_lerchReal : ConvexOn ℝ (Ioi 0) lerchReal := by
  have h1 : ConvexOn ℝ (Ioi 0) fun x : ℝ => x * Real.log x :=
    Real.convexOn_mul_log.subset Ioi_subset_Ici_self (convex_Ioi 0)
  have h2 : ConvexOn ℝ (Ioi (0 : ℝ)) fun x : ℝ => -x := (concaveOn_id (convex_Ioi 0)).neg
  have h3 : ConvexOn ℝ (Ioi 0) fun x : ℝ => (1 / 2 : ℝ) • -Real.log x :=
    strictConcaveOn_log_Ioi.concaveOn.neg.smul (by norm_num)
  refine (((h1.add h2).add h3).add convexOn_lerchTail).congr fun x _ => ?_
  simp only [lerchReal, Pi.add_apply, smul_eq_mul]
  ring

lemma lerchReal_add_one {x : ℝ} (hx : 0 < x) : lerchReal (x + 1) = lerchReal x + Real.log x := by
  have h1 := lerch_sub (a := x) (by simpa using hx)
  have h2 := lerch_ofReal (x := x + 1) (by linarith)
  push_cast at h2
  rw [lerch_ofReal hx, h2, ← ofReal_log hx.le] at h1
  have h3 : lerchReal x - lerchReal (x + 1) = -Real.log x := by exact_mod_cast h1
  linarith

lemma lerchReal_eq_add {x : ℝ} (hx : 0 < x) :
    lerchReal x = Real.log (Real.Gamma x) + lerchReal 1 := by
  have h1 := Real.BohrMollerup.tendsto_logGammaSeq convexOn_lerchReal lerchReal_add_one hx
  linarith [tendsto_nhds_unique h1 (Real.BohrMollerup.tendsto_log_gamma hx)]

lemma abs_lerchTail_le {x : ℝ} (hx : 0 < x) : |lerchTail x| ≤ 4 / x := by
  have h1 : IntegrableOn (fun t : ℝ => 4 * Real.exp (-x * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul 4
  have h2 : ‖lerchTail x‖ ≤ ∫ t in Ioi (0 : ℝ), 4 * Real.exp (-x * t) := by
    refine norm_integral_le_of_norm_le h1 ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t ht => ?_))
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, neg_mul]
    gcongr
    exact abs_geoV_le ht
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)] at h2
  rw [Real.norm_eq_abs] at h2
  refine h2.trans (le_of_eq ?_)
  simp; field_simp

lemma lerchReal_one : lerchReal 1 = -(Real.log (2 * Real.pi) / 2) := by
  -- the defect in Stirling's formula, written with `ℓ`
  have h1 : ∀ n : ℕ, n ≠ 0 → Real.log (Stirling.stirlingSeq n) + Real.log 2 / 2 + lerchReal 1 =
      lerchTail n := fun n hn => by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have h2 : Real.log (n.factorial) = lerchReal n + Real.log n - lerchReal 1 := by
      have h3 := lerchReal_eq_add (x := (n : ℝ) + 1) (by linarith)
      rw [Real.Gamma_nat_eq_factorial, lerchReal_add_one hn'] at h3
      linarith
    have h4 : Real.log (Stirling.stirlingSeq n) = Real.log n.factorial -
        (Real.log 2 + Real.log n) / 2 - n * (Real.log n - 1) := by
      have h5 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
      rw [Stirling.stirlingSeq, Real.log_div h5.ne' (by positivity), Real.log_mul (by positivity)
        (by positivity), Real.log_sqrt (by positivity), Real.log_mul two_ne_zero hn'.ne',
        Real.log_pow, Real.log_div hn'.ne' (Real.exp_pos 1).ne', Real.log_exp]
      ring
    rw [h4, h2, lerchReal]
    ring
  have h2 : Tendsto (fun n : ℕ => lerchTail n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => 4 / (n : ℝ)) ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact abs_lerchTail_le (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  have h3 : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n) + Real.log 2 / 2 + lerchReal 1)
      atTop (𝓝 (Real.log (Real.sqrt Real.pi) + Real.log 2 / 2 + lerchReal 1)) :=
    ((((Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto.comp
      Stirling.tendsto_stirlingSeq_sqrt_pi)).add_const _).add_const _
  have h4 : Real.log (Real.sqrt Real.pi) + Real.log 2 / 2 + lerchReal 1 = 0 := by
    refine tendsto_nhds_unique h3 (h2.congr' ?_)
    filter_upwards [eventually_ne_atTop 0] with n hn using (h1 n hn).symm
  rw [Real.log_sqrt Real.pi_pos.le] at h4
  rw [Real.log_mul two_ne_zero Real.pi_ne_zero]
  linarith

/-- The Lerch formula, eq. (5), for real `a > 0`. -/
theorem lerch_formula_real {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => hurwitz z x)
      ((Real.log (Real.Gamma x) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) 0 := by
  have h1 := hasDerivAt_hurwitz (a := x) (by simpa using hx)
  rwa [lerch_ofReal hx, lerchReal_eq_add hx, lerchReal_one, ← sub_eq_add_neg] at h1

/-- The Lerch formula, eq. (5), in exponential form: `exp(∂_z ζ_H(z, a)|_{z = 0}) = Γ(a)/√(2π)` for
`Re a > 0`. -/
theorem exp_lerch (ha : 0 < a.re) :
    exp (lerch a) = Gamma a / (Real.sqrt (2 * Real.pi) : ℂ) := by
  refine eqOn_right_of_real (f := fun a => exp (lerch a))
    (g := fun a => Gamma a / (Real.sqrt (2 * Real.pi) : ℂ))
    (Kernel.differentiableOn_logGamma kernelOne_good).cexp (fun b hb => ?_) (fun x hx => ?_) ha
  · refine ((differentiableAt_Gamma b fun m hm => ?_).div_const _).differentiableWithinAt
    have h1 : (0 : ℝ) < b.re := hb
    rw [hm, neg_re, natCast_re] at h1
    linarith [m.cast_nonneg (α := ℝ)]
  · have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
    have h3 : Real.exp (lerchReal x) = Real.Gamma x / Real.sqrt (2 * Real.pi) := by
      rw [lerchReal_eq_add hx, lerchReal_one, ← Real.log_sqrt h2.le, ← sub_eq_add_neg,
        Real.exp_sub, Real.exp_log (Real.Gamma_pos_of_pos hx),
        Real.exp_log (Real.sqrt_pos.2 h2)]
    rw [lerch_ofReal hx, ← ofReal_exp, h3, Gamma_ofReal]
    push_cast; rfl

/-- `L` is the branch of `log Γ` on the half-plane `Re a > 0` that is real for real `a`. -/
structure IsLogGamma (L : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ L {a | 0 < a.re}
  ofReal : ∀ x : ℝ, 0 < x → L x = Real.log (Real.Gamma x)

/-- There is such a branch. -/
theorem isLogGamma_lerch : IsLogGamma fun a => lerch a + Real.log (2 * Real.pi) / 2 where
  differentiableOn := (Kernel.differentiableOn_logGamma kernelOne_good).add_const _
  ofReal x hx := by
    simp only [lerch_ofReal hx, lerchReal_eq_add hx, lerchReal_one]
    push_cast; ring

/-- There is only one such branch. -/
lemma IsLogGamma.eq {L : ℂ → ℂ} (hL : IsLogGamma L) (ha : 0 < a.re) :
    L a = lerch a + Real.log (2 * Real.pi) / 2 :=
  eqOn_right_of_real hL.differentiableOn isLogGamma_lerch.differentiableOn (fun x hx => by
    rw [hL.ofReal x hx, isLogGamma_lerch.ofReal x hx]) ha

/-- It is a logarithm of `Γ`. -/
theorem IsLogGamma.exp_eq {L : ℂ → ℂ} (hL : IsLogGamma L) (ha : 0 < a.re) :
    exp (L a) = Gamma a := by
  refine eqOn_right_of_real (f := fun a => exp (L a)) (g := Gamma) hL.differentiableOn.cexp
    (fun b hb => (differentiableAt_Gamma b fun m hm => ?_).differentiableWithinAt)
      (fun x hx => ?_) ha
  · have h1 : (0 : ℝ) < b.re := hb
    rw [hm, neg_re, natCast_re] at h1
    linarith [m.cast_nonneg (α := ℝ)]
  · simp only [hL.ofReal x hx, ← ofReal_exp, Real.exp_log (Real.Gamma_pos_of_pos hx),
      Gamma_ofReal]

/-- The Lerch formula, eq. (5): `∂_z ζ_H(z, a)|_{z = 0} = log Γ(a) - (1/2) log 2π` for `Re a > 0`,
with the branch of `log Γ` that is real for real `a`. -/
theorem lerch_formula {L : ℂ → ℂ} (hL : IsLogGamma L) (ha : 0 < a.re) :
    HasDerivAt (fun z => hurwitz z a) (L a - Real.log (2 * Real.pi) / 2) 0 := by
  rw [hL.eq ha, add_sub_cancel_right]
  exact hasDerivAt_hurwitz ha

end GindikinRank
