/-
"The Barnes--Gindikin Symbol at Fractional Rank", Definition 2.1: zeta functions with an integral
representation, their continuation to `z = 0` and their derivative there.

Let `g(t) = c₂ t⁻² + c₁ t⁻¹ + c₀ + t κ(t)` for `t > 0`, with `κ` continuous and
`|κ(t)| ≤ M e^{ct}`, `c ≥ 0`. For `Re a > c` and `Re z > 2` the function
`Z(z, a) = c₂ a^{2-z}/((z-1)(z-2)) + c₁ a^{1-z}/(z-1) + c₀ a^{-z} + Γ(z)⁻¹ ∫₀^∞ t^z κ(t) e^{-at} dt`
is `Γ(z)⁻¹ ∫₀^∞ t^{z-1} g(t) e^{-at} dt`, and it is analytic in `z` for `Re z > -1`, `z ≠ 1, 2`. An
identity between such functions for `Re z > 2` holds for all these `z`, by the identity theorem, and
can be differentiated at `z = 0`.
-/
import GindikinRank.Laplace
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace GindikinRank

open Set Filter Topology MeasureTheory Complex

variable {a z : ℂ}

/-! ### Continuation to the half-plane `Re z > -1` -/

/-- `f` is analytic for `Re z > -1`, except for poles of order at most one at `1` and `2`. -/
def Cont (f : ℂ → ℂ) : Prop := ∃ W : ℂ → ℂ, DifferentiableOn ℂ W {z | -1 < z.re} ∧
  ∀ z, -1 < z.re → z ≠ 1 → z ≠ 2 → W z = (z - 1) * (z - 2) * f z

lemma Cont.add {f g : ℂ → ℂ} (hf : Cont f) (hg : Cont g) : Cont fun z => f z + g z := by
  obtain ⟨W, h1, h2⟩ := hf
  obtain ⟨V, h3, h4⟩ := hg
  exact ⟨fun z => W z + V z, h1.add h3, fun z h5 h6 h7 => by
    simp only [h2 z h5 h6 h7, h4 z h5 h6 h7]; ring⟩

lemma Cont.mul_left {f g : ℂ → ℂ} (hf : Cont f) (hg : DifferentiableOn ℂ g {z | -1 < z.re}) :
    Cont fun z => g z * f z := by
  obtain ⟨W, h1, h2⟩ := hf
  exact ⟨fun z => g z * W z, hg.mul h1, fun z h5 h6 h7 => by simp only [h2 z h5 h6 h7]; ring⟩

lemma cont_of_differentiableOn {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z | -1 < z.re}) :
    Cont f :=
  ⟨fun z => (z - 1) * (z - 2) * f z, by fun_prop, fun _ _ _ _ => rfl⟩

lemma Cont.sub {f g : ℂ → ℂ} (hf : Cont f) (hg : Cont g) : Cont fun z => f z - g z := by
  have h1 := hf.add (hg.mul_left (g := fun _ => -1) (differentiableOn_const _))
  simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using h1

/-- The identity theorem: two such functions that agree for `Re z > 2` agree for `Re z > -1`,
`z ≠ 1, 2`. -/
lemma Cont.eq_of_eq {f g : ℂ → ℂ} (hf : Cont f) (hg : Cont g)
    (h : ∀ z : ℂ, 2 < z.re → f z = g z) (hz : -1 < z.re) (h1 : z ≠ 1) (h2 : z ≠ 2) :
    f z = g z := by
  obtain ⟨W, h3, h4⟩ := hf
  obtain ⟨V, h5, h6⟩ := hg
  have h7 : EqOn W V {z | -1 < z.re} := by
    refine (h3.analyticOnNhd (isOpen_right _)).eqOn_of_preconnected_of_eventuallyEq
      (h5.analyticOnNhd (isOpen_right _)) (isPreconnected_right _) (z₀ := 3)
      (by norm_num [mem_ofPred_eq]) ?_
    filter_upwards [(isOpen_right 2).mem_nhds (x := (3 : ℂ)) (by norm_num [mem_ofPred_eq])]
      with w hw
    have h8 : (2 : ℝ) < w.re := hw
    have h9 : w ≠ 1 := fun h => by rw [h] at h8; norm_num at h8
    have h10 : w ≠ 2 := fun h => by rw [h] at h8; norm_num at h8
    rw [h4 w (by linarith) h9 h10, h6 w (by linarith) h9 h10, h w h8]
  have h8 := h7 hz
  rw [h4 z hz h1 h2, h6 z hz h1 h2] at h8
  exact mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.2 h1) (sub_ne_zero.2 h2)) h8

lemma Cont.eventuallyEq_zero {f g : ℂ → ℂ} (hf : Cont f) (hg : Cont g)
    (h : ∀ z : ℂ, 2 < z.re → f z = g z) : f =ᶠ[𝓝 0] g := by
  filter_upwards [(isOpen_right (-1)).mem_nhds (x := (0 : ℂ)) (by norm_num [mem_ofPred_eq]),
    isOpen_ne.mem_nhds (zero_ne_one : (0 : ℂ) ≠ 1),
    isOpen_ne.mem_nhds (two_ne_zero.symm : (0 : ℂ) ≠ 2)] with z h1 h2 h3
  exact hf.eq_of_eq hg h h1 h2 h3

/-! ### Kernels -/

/-- The coefficients of a function `g(t) = c₂ t⁻² + c₁ t⁻¹ + c₀ + t κ(t)` on `t > 0`. -/
structure Kernel where
  /-- The coefficient of `t⁻²`. -/
  c₂ : ℂ
  /-- The coefficient of `t⁻¹`. -/
  c₁ : ℂ
  /-- The constant coefficient. -/
  c₀ : ℂ
  /-- The remainder divided by `t`. -/
  κ : ℝ → ℂ

namespace Kernel

variable (K : Kernel)

/-- The remainder `κ` is continuous on `t > 0`, with `|κ(t)| ≤ M e^{ct}` and `c ≥ 0`. -/
structure Good (c : ℝ) : Prop where
  cont : ContinuousOn K.κ (Ioi 0)
  bdd : ∃ M, ∀ t ∈ Ioi (0 : ℝ), ‖K.κ t‖ ≤ M * Real.exp (c * t)
  nonneg : 0 ≤ c

variable {K} {c : ℝ} (hK : K.Good c)

/-- The function `g(t) = c₂ t⁻² + c₁ t⁻¹ + c₀ + t κ(t)`. -/
noncomputable def fn (t : ℝ) : ℂ := K.c₂ / t ^ 2 + K.c₁ / t + K.c₀ + t * K.κ t

/-- The zeta function of the kernel, continued to `Re z > -1`. -/
noncomputable def zeta (z a : ℂ) : ℂ :=
  K.c₂ * (a ^ (2 - z) / ((z - 1) * (z - 2))) + K.c₁ * (a ^ (1 - z) / (z - 1)) + K.c₀ * a ^ (-z) +
    mellin (damp K.κ a) (z + 1) * (Gamma z)⁻¹

/-- The derivative of the zeta function at `z = 0`, see `hasDerivAt_zeta`. -/
noncomputable def logGamma (a : ℂ) : ℂ :=
  K.c₂ * (a ^ 2 * (3 / 4 - log a / 2)) + K.c₁ * (a * log a - a) - K.c₀ * log a +
    mellin (damp K.κ a) 1

include hK in
/-- For `Re z > 2` and `Re a > c` the integral `∫₀^∞ t^{z-1} g(t) e^{-at} dt` converges and is
`Γ(z) Z(z, a)`. -/
lemma hasMellin (ha : c < a.re) (hz : 2 < z.re) :
    HasMellin (damp K.fn a) z (Gamma z * K.zeta z a) := by
  obtain ⟨M, hM⟩ := hK.bdd
  have ha' : 0 < a.re := hK.nonneg.trans_lt ha
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha'; exact lt_irrefl _ ha'
  have hone : ∀ t ∈ Ioi (0 : ℝ), ‖(fun _ : ℝ => (1 : ℂ)) t‖ ≤ 1 * Real.exp (0 * t) := by simp
  have key : ∀ w : ℂ, 0 < (z + w).re → HasMellin (fun t : ℝ => (t : ℂ) ^ w •
      damp (fun _ => 1) a t) z (a ^ (-(z + w)) * Gamma (z + w)) := fun w hw =>
    ⟨MellinConvergent.cpow_smul.2 (mellinConvergent_damp continuousOn_const hone ha' hw),
      by rw [mellin_cpow_smul, mellin_exp ha' hw]⟩
  have h1 := key (-2) (by simp; linarith)
  have h2 := key (-1) (by simp; linarith)
  have h3 := key 0 (by simp; linarith)
  have h4 : HasMellin (fun t : ℝ => (t : ℂ) ^ (1 : ℂ) • damp K.κ a t) z
      (mellin (damp K.κ a) (z + 1)) :=
    ⟨MellinConvergent.cpow_smul.2 (mellinConvergent_damp hK.cont hM ha (by
      rw [add_re, one_re]; linarith)), mellin_cpow_smul _ _ _⟩
  have h5 := hasMellin_const_smul h1.1 K.c₂
  have h6 := hasMellin_const_smul h2.1 K.c₁
  have h7 := hasMellin_const_smul h3.1 K.c₀
  have h8 := hasMellin_add (hasMellin_add (hasMellin_add h5.1 h6.1).1 h7.1).1 h4.1
  have hE : EqOn (fun t : ℝ => (K.c₂ • ((t : ℂ) ^ (-2 : ℂ) • damp (fun _ => 1) a t) +
      K.c₁ • ((t : ℂ) ^ (-1 : ℂ) • damp (fun _ => 1) a t) +
      K.c₀ • ((t : ℂ) ^ (0 : ℂ) • damp (fun _ => 1) a t)) + (t : ℂ) ^ (1 : ℂ) • damp K.κ a t)
      (damp K.fn a) (Ioi 0) := fun t ht => by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    have h9 : (t : ℂ) ^ (-2 : ℂ) = ((t : ℂ) ^ 2)⁻¹ := by
      rw [cpow_neg]; congr 1; exact_mod_cast cpow_natCast (t : ℂ) 2
    simp only [damp, fn, smul_eq_mul, h9, cpow_neg_one, cpow_zero, cpow_one]
    field_simp
  have hz1 : z ≠ 1 := fun h => by rw [h] at hz; norm_num at hz
  have hz2 : z ≠ 2 := fun h => by rw [h] at hz; norm_num at hz
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; norm_num at hz
  have hG : Gamma z ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  constructor
  · refine IntegrableOn.congr_fun h8.1 (fun t ht => ?_) measurableSet_Ioi
    exact congrArg _ (hE ht)
  · have h9 : mellin (damp K.fn a) z = _ :=
      (setIntegral_congr_fun measurableSet_Ioi fun t ht => congrArg _ (hE ht)).symm.trans h8.2
    rw [h9, (hasMellin_add (hasMellin_add h5.1 h6.1).1 h7.1).2, (hasMellin_add h5.1 h6.1).2,
      h5.2, h6.2, h7.2, h1.2, h2.2, h3.2, h4.2, zeta]
    have h10 : Gamma z = (z - 1) * ((z - 2) * Gamma (z - 2)) := by
      have h11 := Gamma_add_one (z - 2) (sub_ne_zero.2 hz2)
      have h12 := Gamma_add_one (z - 1) (sub_ne_zero.2 hz1)
      rw [sub_add_cancel] at h12
      rw [show z - 2 + 1 = z - 1 by ring] at h11
      rw [h12, h11]
    have h11 : Gamma (z + -1) = (z - 2) * Gamma (z - 2) := by
      have h11 := Gamma_add_one (z - 2) (sub_ne_zero.2 hz2)
      rwa [show z - 2 + 1 = z + -1 by ring] at h11
    have h12 : z - 1 ≠ 0 := sub_ne_zero.2 hz1
    have h13 : z - 2 ≠ 0 := sub_ne_zero.2 hz2
    have h14 : Gamma (z - 2) ≠ 0 := fun h => hG (by rw [h10, h]; ring)
    rw [show z + -2 = z - 2 by ring, h11, add_zero, h10, show -(z - 2) = 2 - z by ring,
      show -(z + -1) = 1 - z by ring]
    simp only [smul_eq_mul]
    field_simp

include hK in
lemma differentiableAt_mellin (ha : c < a.re) (hz : -1 < z.re) :
    DifferentiableAt ℂ (fun z => mellin (damp K.κ a) (z + 1)) z := by
  obtain ⟨M, hM⟩ := hK.bdd
  have h1 : 0 < (z + 1).re := by rw [add_re, one_re]; linarith
  exact DifferentiableAt.comp (g := mellin (damp K.κ a)) (f := fun z : ℂ => z + 1) z
    (differentiableAt_mellin_damp hK.cont hM ha h1) (differentiableAt_id.add_const (1 : ℂ))

include hK in
lemma cont_zeta (ha : c < a.re) : Cont fun z => K.zeta z a := by
  have ha' : 0 < a.re := hK.nonneg.trans_lt ha
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha'; exact lt_irrefl _ ha'
  have key : ∀ w : ℂ, Differentiable ℂ fun z : ℂ => a ^ (w - z) := fun w z =>
    ((differentiableAt_const w).sub differentiableAt_id).const_cpow (.inl ha0)
  refine ⟨fun z => K.c₂ * a ^ (2 - z) + K.c₁ * (a ^ (1 - z) * (z - 2)) +
    (z - 1) * (z - 2) * (K.c₀ * a ^ (0 - z) + mellin (damp K.κ a) (z + 1) * (Gamma z)⁻¹),
    fun z hz => ?_, fun z _ h1 h2 => ?_⟩
  · have h1 := differentiableAt_mellin hK ha hz
    have h2 := differentiable_one_div_Gamma z
    refine DifferentiableAt.differentiableWithinAt ?_
    refine (((key 2 z).const_mul _).add (((key 1 z).mul (by fun_prop)).const_mul _)).add ?_
    exact (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => (z - 1) * (z - 2)) z).mul
      (((key 0 z).const_mul _).add (h1.mul h2))
  · have h3 : z - 1 ≠ 0 := sub_ne_zero.2 h1
    have h4 : z - 2 ≠ 0 := sub_ne_zero.2 h2
    simp only [zeta, zero_sub]
    field_simp
    ring

/-- The value of the zeta function at `z = 0`. -/
lemma zeta_zero (K : Kernel) (a : ℂ) : K.zeta 0 a = K.c₂ * (a ^ 2 / 2) - K.c₁ * a + K.c₀ := by
  have h1 : a ^ (2 : ℂ) = a ^ 2 := by exact_mod_cast cpow_natCast a 2
  rw [zeta, Gamma_zero, sub_zero, sub_zero, neg_zero, cpow_zero, cpow_one, h1]
  norm_num
  ring

lemma hasDerivAt_inv_gamma : HasDerivAt (fun z : ℂ => (Gamma z)⁻¹) 1 0 := by
  have h1 : (fun z : ℂ => (Gamma z)⁻¹) = fun z => z * (Gamma (z + 1))⁻¹ :=
    funext fun z => one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (Gamma (z + 1))⁻¹) 0 :=
    (differentiable_one_div_Gamma.comp (differentiable_id.add_const (1 : ℂ))) 0
  have h3 := (hasDerivAt_id (0 : ℂ)).mul h2.hasDerivAt
  rw [h1]
  refine h3.congr_deriv ?_
  simp

include hK in
/-- The derivative at `z = 0` of the continued zeta function is `K.logGamma a`. -/
lemma hasDerivAt_zeta (ha : c < a.re) :
    HasDerivAt (fun z => K.zeta z a) (K.logGamma a) 0 := by
  have ha' : 0 < a.re := hK.nonneg.trans_lt ha
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha'; exact lt_irrefl _ ha'
  have key : ∀ w : ℂ, HasDerivAt (fun z : ℂ => a ^ (w - z)) (a ^ w * log a * -1) 0 := fun w => by
    have := ((hasDerivAt_id (0 : ℂ)).const_sub w).const_cpow (c := a) (.inl ha0)
    simpa using this
  have h1 := differentiableAt_mellin hK ha (z := 0) (by simp)
  have h2 := h1.hasDerivAt.mul hasDerivAt_inv_gamma
  have h3 : HasDerivAt (fun z : ℂ => (z - 1) * (z - 2)) (-3) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).sub_const 1).mul ((hasDerivAt_id (0 : ℂ)).sub_const 2)
    refine this.congr_deriv ?_
    norm_num
  have h4 := (key 2).div h3 (by norm_num)
  have h5 := (key 1).div ((hasDerivAt_id (0 : ℂ)).sub_const 1) (by simp)
  have h6 := (((h4.const_mul K.c₂).add (h5.const_mul K.c₁)).add ((key 0).const_mul K.c₀)).add h2
  have h7 : a ^ (2 : ℂ) = a ^ 2 := by exact_mod_cast cpow_natCast a 2
  refine (h6.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  · simp only [logGamma, h7, cpow_one, cpow_zero, Gamma_zero, sub_zero, zero_add, id]
    norm_num
    ring
  · simp only [zeta, Pi.add_apply, Pi.mul_apply, Pi.div_apply, zero_sub, id]

include hK in
/-- `K.logGamma` is analytic for `Re a > c`. -/
lemma differentiableOn_logGamma : DifferentiableOn ℂ K.logGamma {a | c < a.re} := fun a ha => by
  obtain ⟨M, hM⟩ := hK.bdd
  have h1 := differentiableAt_mellin_damp_param (z := 1) hK.cont hM ha (by simp)
  have h2 : DifferentiableAt ℂ log a :=
    differentiableAt_log (mem_slitPlane_iff.2 (.inl (hK.nonneg.trans_lt ha)))
  refine DifferentiableAt.differentiableWithinAt ?_
  exact ((((by fun_prop : DifferentiableAt ℂ (fun a : ℂ => a ^ 2 * (3 / 4 - log a / 2)) a).const_mul
    _).add ((by fun_prop : DifferentiableAt ℂ (fun a : ℂ => a * log a - a) a).const_mul _)).sub
    (h2.const_mul _)).add h1

include hK in
/-- The zeta function is determined by the kernel for `Re z > 2`. -/
lemma zeta_eq (ha : c < a.re) (hz : 2 < z.re) :
    K.zeta z a = mellin (damp K.fn a) z / Gamma z := by
  have hG : Gamma z ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  rw [(hasMellin hK ha hz).2, mul_div_cancel_left₀ _ hG]

end Kernel

/-! ### Sums of powers as Mellin transforms -/

/-- If `g(t) = ∑ e^{-p_i t}` with `p_i ≥ 0` is the function of a kernel, then the zeta function of
the kernel is `∑ (a + p_i)^{-z}` for `Re z > 2`. -/
lemma Kernel.hasSum_zeta {K : Kernel} {c : ℝ} (hK : K.Good c) {ι : Type*} [Countable ι] {p : ι → ℝ}
    {g : ℝ → ℝ} (hp : ∀ i, 0 ≤ p i) (hg : ∀ t : ℝ, 0 < t → K.fn t = g t)
    (hs : ∀ t : ℝ, 0 < t → HasSum (fun i => Real.exp (-(p i * t))) (g t))
    (ha : c < a.re) (hz : 2 < z.re) :
    HasSum (fun i => (a + p i) ^ (-z)) (K.zeta z a) := by
  have hz0 : 0 < z.re := by linarith
  have hG : Gamma z ≠ 0 := Gamma_ne_zero_of_re_pos hz0
  have hap : ∀ i, 0 < (a + p i).re := fun i => by
    rw [add_re, ofReal_re]; linarith [hp i, hK.nonneg]
  have hone : ∀ t ∈ Ioi (0 : ℝ), ‖(fun _ : ℝ => (1 : ℂ)) t‖ ≤ 1 * Real.exp (0 * t) := by simp
  have hint := fun i => mellinConvergent_damp continuousOn_const hone (hap i) hz0
  have hM := K.hasMellin hK ha hz
  -- the norms of the terms
  have hn : ∀ i, ∀ t ∈ Ioi (0 : ℝ), ‖(t : ℂ) ^ (z - 1) • damp (fun _ => 1) (a + p i) t‖ =
      t ^ (z.re - 1) * Real.exp (-a.re * t) * Real.exp (-(p i * t)) := fun i t ht => by
    have : (a + p i).re = a.re + p i := by rw [add_re, ofReal_re]
    rw [damp, one_mul, norm_smul, norm_exp_neg_mul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re,
      this, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hsum : Summable fun i => ∫ t in Ioi (0 : ℝ),
      ‖(t : ℂ) ^ (z - 1) • damp (fun _ => 1) (a + p i) t‖ := by
    refine summable_of_sum_le (c := ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (z - 1) • damp K.fn a t‖)
      (fun i => integral_nonneg fun t => norm_nonneg _) fun s => ?_
    rw [← integral_finsetSum _ fun i _ => (hint i).norm]
    refine setIntegral_mono_on (integrable_finsetSum _ fun i _ => (hint i).norm) hM.1.norm
      measurableSet_Ioi fun t ht => ?_
    have ht' : (0 : ℝ) < t := ht
    rw [Finset.sum_congr rfl fun i _ => hn i t ht, ← Finset.mul_sum]
    have h1 := sum_le_hasSum s (fun i _ => (Real.exp_pos _).le) (hs t ht)
    have h2 : 0 ≤ g t := (Finset.sum_nonneg fun i _ => (Real.exp_pos _).le).trans h1
    rw [damp, norm_smul, norm_mul, norm_exp_neg_mul, norm_cpow_eq_rpow_re_of_pos ht, sub_re,
      one_re, hg t ht, norm_real, Real.norm_of_nonneg h2]
    calc t ^ (z.re - 1) * Real.exp (-a.re * t) * ∑ i ∈ s, Real.exp (-(p i * t))
        ≤ t ^ (z.re - 1) * Real.exp (-a.re * t) * g t := by gcongr
      _ = _ := by ring
  have h3 := hasSum_integral_of_summable_integral_norm hint hsum
  have h4 : ∫ t in Ioi (0 : ℝ), ∑' i, (t : ℂ) ^ (z - 1) • damp (fun _ => 1) (a + p i) t =
      mellin (damp K.fn a) z := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have h5 := (hasSum_ofReal.2 (hs t ht)).mul_left ((t : ℂ) ^ (z - 1) * exp (-(a * t)))
    have h6 : (fun i => (t : ℂ) ^ (z - 1) • damp (fun _ => 1) (a + p i) t) =
        fun i => (t : ℂ) ^ (z - 1) * exp (-(a * t)) * ((Real.exp (-(p i * t)) : ℝ) : ℂ) := by
      funext i
      rw [damp, one_mul, smul_eq_mul, mul_assoc, ofReal_exp, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp only [h6]
    rw [h5.tsum_eq, damp, smul_eq_mul, hg t ht]
    ring
  rw [h4] at h3
  rw [K.zeta_eq hK ha hz]
  refine (h3.div_const (Gamma z)).congr_fun fun i => ?_
  have h7 := mellin_exp (hap i) hz0
  rw [mellin] at h7
  rw [h7, mul_div_cancel_right₀ _ hG]

end GindikinRank
