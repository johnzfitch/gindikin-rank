/-
"The Barnes--Gindikin Symbol at Fractional Rank", Definition 2.1: the continuation of the double
zeta function `ζ_h(z, a)`, `Re a > 0`, to all `z ∈ ℂ`, `z ≠ 1, 2`, and in `a` to the slit plane.

Let `∑ e_m t^{m-2}` be the Laurent expansion of the kernel `1/((1 - e^{-t})(1 - e^{-ht}))` at
`t = 0`. For every `N` the function
`∑_{m<N} e_m (Γ(z+m-2)/Γ(z)) a^{2-m-z} + Γ(z)⁻¹ ∫₀^∞ t^{z-1} R_N(t) e^{-at} dt`, with the remainder
`R_N(t) = O(t^{N-2})` of the expansion, is analytic for `Re z > 2 - N`, `z ≠ 1, 2`. An integration
of one more term shows that the functions for `N` and `N + 1` agree, so that they form one function.
`DoubleZeta.lean` has the case `N = 3`, which is enough for `z = 0`.

For fixed `z` the integral over `t > 0` is an integral of an analytic function, and the path can be
rotated (`Rotation.lean`). This continues `ζ_h(z, a)` in `a` to the slit plane `ℂ ∖ (-∞, 0]`.
-/
import GindikinRank.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace GindikinRank

open Set Filter Topology MeasureTheory Complex

variable {h : ℝ} {a z : ℂ}

/-- The quotient `Γ(z + m - 2)/Γ(z)` as a rational function of `z`. -/
noncomputable def gammaRatio : ℕ → ℂ → ℂ
  | 0, z => 1 / ((z - 1) * (z - 2))
  | 1, z => 1 / (z - 1)
  | m + 2, z => (ascPochhammer ℂ m).eval z

lemma gammaRatio_eq (m : ℕ) (hz : 0 < (z + m).re) :
    gammaRatio (m + 2) z = Gamma (z + m) * (Gamma z)⁻¹ := by
  induction m with
  | zero =>
    have h1 : Gamma z ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hz)
    simp [gammaRatio, h1]
  | succ m ih =>
    have h2 : gammaRatio (m + 1 + 2) z = gammaRatio (m + 2) z * (z + m) := by
      simp [gammaRatio, ascPochhammer_succ_eval]
    rw [h2]
    push_cast at hz ⊢
    rcases eq_or_ne (z + m) 0 with h3 | h3
    · have h4 : (Gamma z)⁻¹ = 0 := by
        rw [eq_neg_of_add_eq_zero_left h3, Gamma_neg_nat_eq_zero, inv_zero]
      rw [h3, h4, mul_zero, mul_zero]
    · by_cases h5 : 0 < (z + m).re
      · rw [ih h5, ← add_assoc, Gamma_add_one _ h3]; ring
      · -- the point `z + m` is in the strip `-1 < Re ≤ 0`
        have h6 : ∀ k : ℕ, z ≠ -k := fun k hk => by
          rw [hk] at hz h5 h3
          have h7 : (0 : ℝ) < -k + m + 1 := by simpa [add_assoc] using hz
          have h8 : (-k + m : ℝ) ≤ 0 := by simpa using h5
          have h9 : k < m + 1 := by exact_mod_cast (by linarith : (k : ℝ) < m + 1)
          have h10 : m ≤ k := by exact_mod_cast (by linarith : (m : ℝ) ≤ k)
          have h11 : m = k := by omega
          exact h3 (by rw [h11]; ring)
        rw [show gammaRatio (m + 2) z = (ascPochhammer ℂ m).eval z from rfl,
          ← Gamma_add_nat_div_Gamma_eq z h6 (n := m), ← add_assoc, Gamma_add_one _ h3]
        ring

/-- The remainder of the kernel after `N` terms, divided by `t^{N-2}`. -/
noncomputable def kapN (h : ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  (genE h 0 t - ∑ m ∈ Finset.range N, coeffE h 0 m * (t : ℂ) ^ m) / (t : ℂ) ^ N

lemma kapN_eq (N : ℕ) {t : ℝ} (ht : 0 < t) : kapN h N t = coeffE h 0 N + t * kapN h (N + 1) t := by
  have h1 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  rw [kapN, kapN, Finset.sum_range_succ]
  field_simp
  ring

lemma kapN_bdd (hh : 0 < h) {N : ℕ} (hN : 2 ≤ N) :
    ∃ M : ℝ, ∀ t ∈ Ioi (0 : ℝ), ‖kapN h N t‖ ≤ M * Real.exp (0 * t) := by
  obtain ⟨M, -, h1⟩ := genE_expansion hh one_pos le_rfl hN
  refine ⟨M, fun t ht => ?_⟩
  have ht' : (0 : ℝ) < t := ht
  have h2 := h1 0 (by simp) t (by rwa [ofReal_re]) (by
    rw [one_mul, norm_real, Real.norm_of_nonneg ht'.le, ofReal_re])
  rw [norm_real, Real.norm_of_nonneg ht'.le, zero_mul, Real.exp_zero, mul_one] at h2
  rw [kapN, norm_div, norm_pow, norm_real, Real.norm_of_nonneg ht'.le, zero_mul, Real.exp_zero,
    mul_one, div_le_iff₀ (by positivity)]
  exact h2

lemma continuousOn_kapN (hh : 0 < h) (N : ℕ) : ContinuousOn (kapN h N) (Ioi 0) := by
  have h1 : DifferentiableOn ℂ (genE h 0) {z | 0 < z.re} := by
    refine ((differentiableOn_phiFun.mul (differentiableOn_phiFun.comp (by fun_prop)
      fun z hz => ?_)).mul (by fun_prop)).const_mul _
    rw [Set.mem_ofPred_eq, re_ofReal_mul]; exact mul_pos hh hz
  have h2 : ContinuousOn (fun t : ℝ => genE h 0 t) (Ioi 0) :=
    h1.continuousOn.comp continuous_ofReal.continuousOn fun t ht => by
      rw [Set.mem_ofPred_eq, ofReal_re]; exact ht
  exact (h2.sub (by fun_prop)).div (by fun_prop) fun t ht =>
    pow_ne_zero _ (ofReal_ne_zero.2 (ne_of_gt ht))

/-- The continuation of `ζ_h(·, a)` to `Re z > 2 - N`. -/
noncomputable def zetaN (h : ℝ) (N : ℕ) (z a : ℂ) : ℂ :=
  ∑ m ∈ Finset.range N, coeffE h 0 m * gammaRatio m z * a ^ (2 - m - z) +
    mellin (damp (kapN h N) a) (z + N - 2) * (Gamma z)⁻¹

/-- The continuations agree. -/
lemma zetaN_succ (hh : 0 < h) (ha : 0 < a.re) {N : ℕ} (hN : 2 ≤ N) (hz : 2 - N < z.re) :
    zetaN h N z a = zetaN h (N + 1) z a := by
  obtain ⟨M, hM⟩ := kapN_bdd hh (N := N + 1) (by omega)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hw : 0 < (z + (n + 2 : ℕ) - 2).re := by
    push_cast at hz
    have : (z + (n + 2 : ℕ) - 2).re = z.re + n := by simp; ring
    rw [this]; linarith
  set w := z + (n + 2 : ℕ) - 2 with hw'
  have hwn : w = z + n := by rw [hw']; push_cast; ring
  have h1 : HasMellin (damp (fun _ => 1) a) w (a ^ (-w) * Gamma w) :=
    ⟨mellinConvergent_damp (M := 1) (c := 0) continuousOn_const (by simp) ha hw, mellin_exp ha hw⟩
  have h2 : HasMellin (fun t : ℝ => (t : ℂ) ^ (1 : ℂ) • damp (kapN h (n + 2 + 1)) a t) w
      (mellin (damp (kapN h (n + 2 + 1)) a) (w + 1)) :=
    ⟨MellinConvergent.cpow_smul.2 (mellinConvergent_damp (continuousOn_kapN hh _) hM ha (by
      rw [add_re, one_re]; linarith)), mellin_cpow_smul _ _ _⟩
  have h3 := (hasMellin_add (hasMellin_const_smul h1.1 (coeffE h 0 (n + 2))).1 h2.1).2
  have h4 : mellin (damp (kapN h (n + 2)) a) w = coeffE h 0 (n + 2) * (a ^ (-w) * Gamma w) +
      mellin (damp (kapN h (n + 2 + 1)) a) (w + 1) := by
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi fun t ht => congrArg _ ?_)
      (h3.trans (by rw [(hasMellin_const_smul h1.1 _).2, h1.2, h2.2, smul_eq_mul]))
    simp only [damp, smul_eq_mul, cpow_one]
    rw [kapN_eq _ ht]
    ring
  rw [zetaN, zetaN, Finset.sum_range_succ _ (n + 2), ← hw', h4, gammaRatio_eq n (by rwa [← hwn]),
    ← hwn,
    show z + ((n + 2 + 1 : ℕ) : ℂ) - 2 = w + 1 by rw [hw']; push_cast; ring,
    show 2 - ((n + 2 : ℕ) : ℂ) - z = -w by rw [hw']; ring]
  ring

lemma zetaN_eq_of_le (hh : 0 < h) (ha : 0 < a.re) {N M : ℕ} (hN : 2 ≤ N) (hz : 2 - N < z.re)
    (hNM : N ≤ M) : zetaN h N z a = zetaN h M z a := by
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ M hM ih =>
    have : (N : ℝ) ≤ M := by exact_mod_cast hM
    rw [ih, zetaN_succ hh ha (hN.trans hM) (by linarith)]

/-- For `N = 3` this is the function of `DoubleZeta.lean`. -/
lemma zetaN_three (hh : 0 < h) (z a : ℂ) : zetaN h 3 z a = doubleZeta h z a := by
  have h0 := coeffE_zero (h := h) 0
  have h1 := coeffE_one hh 0
  have h2 := coeffE_two hh 0
  have h3 : ∀ t : ℝ, 0 < t → kapN h 3 t = (kernelTwo h).κ t := fun t ht => by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    have h4 := kernelE_fn hh 0 ht
    rw [zero_mul, neg_zero, exp_zero, mul_one, ← kernelTwo_fn hh ht] at h4
    have h5 : kapN h 3 t = (kernelE h 0).κ t := by
      simp [kapN, kernelE, kapE, Finset.sum_range_succ]
    rw [h5]
    have h6 : (t : ℂ) * (kernelE h 0).κ t = t * (kernelTwo h).κ t := by
      rw [Kernel.fn, Kernel.fn] at h4
      simp only [kernelE, kernelTwo, h0, h1, h2] at h4 ⊢
      linear_combination h4
    exact mul_left_cancel₀ ht0 h6
  have h4 : mellin (damp (kapN h 3) a) (z + (3 : ℕ) - 2) =
      mellin (damp (kernelTwo h).κ a) (z + 1) := by
    rw [show z + ((3 : ℕ) : ℂ) - 2 = z + 1 by push_cast; ring]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [damp]
    rw [h3 t ht]
  rw [zetaN, h4, doubleZeta, Kernel.zeta]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, gammaRatio, h0, h1, h2, kernelTwo,
    ascPochhammer_zero, Polynomial.eval_one]
  push_cast
  rw [show 2 - 0 - z = 2 - z by ring, show 2 - 1 - z = 1 - z by ring, show 2 - 2 - z = -z by ring]
  ring

lemma ratio_differentiableAt (m : ℕ) (h1 : z ≠ 1) (h2 : z ≠ 2) :
    DifferentiableAt ℂ (gammaRatio m) z := by
  have h3 : z - 1 ≠ 0 := sub_ne_zero.2 h1
  have h4 : z - 2 ≠ 0 := sub_ne_zero.2 h2
  match m with
  | 0 => exact DifferentiableAt.div (by fun_prop) (by fun_prop) (mul_ne_zero h3 h4)
  | 1 => exact DifferentiableAt.div (by fun_prop) (by fun_prop) h3
  | m + 2 => exact (ascPochhammer ℂ m).differentiable z

lemma ratio_meromorphicAt (m : ℕ) (z : ℂ) : MeromorphicAt (gammaRatio m) z := by
  match m with
  | 0 => exact (MeromorphicAt.const 1 z).div ((by fun_prop : AnalyticAt ℂ
      (fun z : ℂ => (z - 1) * (z - 2)) z).meromorphicAt)
  | 1 => exact (MeromorphicAt.const 1 z).div ((by fun_prop : AnalyticAt ℂ
      (fun z : ℂ => z - 1) z).meromorphicAt)
  | m + 2 => exact ((ascPochhammer ℂ m).differentiable.analyticAt z).meromorphicAt

/-- The remainder is analytic for `Re z > 2 - N`. -/
lemma mellinN_differentiableAt (hh : 0 < h) (ha : 0 < a.re) {N : ℕ} (hN : 2 ≤ N)
    (hz : 2 - N < z.re) : DifferentiableAt ℂ
      (fun z => mellin (damp (kapN h N) a) (z + N - 2) * (Gamma z)⁻¹) z := by
  obtain ⟨M, hM⟩ := kapN_bdd hh hN
  refine DifferentiableAt.mul (DifferentiableAt.comp (g := mellin (damp (kapN h N) a))
    (f := fun z : ℂ => z + N - 2) z (differentiableAt_mellin_damp (continuousOn_kapN hh N) hM ha ?_)
      (by fun_prop)) (differentiable_one_div_Gamma z)
  have : (z + N - 2).re = z.re + N - 2 := by simp
  rw [this]; linarith

lemma cpow_differentiable (ha : 0 < a.re) (w : ℂ) : Differentiable ℂ fun z : ℂ => a ^ (w - z) :=
  fun z => ((differentiableAt_const w).sub differentiableAt_id).const_cpow
    (.inl fun h => by rw [h] at ha; exact lt_irrefl _ ha)

/-- Definition 2.1: the Barnes double zeta function `ζ_h(z, a)` for `Re a > 0` and all `z ∈ ℂ`,
`z ≠ 1, 2`. -/
noncomputable def doubleZetaC (h : ℝ) (z a : ℂ) : ℂ := zetaN h (⌈|z.re|⌉₊ + 3) z a

lemma doubleZetaC_eq_zetaN (hh : 0 < h) (ha : 0 < a.re) {N : ℕ} (hN : 2 ≤ N) (hz : 2 - N < z.re) :
    doubleZetaC h z a = zetaN h N z a := by
  have h1 : |z.re| ≤ ⌈|z.re|⌉₊ := Nat.le_ceil _
  have h2 : 2 - ((⌈|z.re|⌉₊ + 3 : ℕ) : ℝ) < z.re := by
    push_cast; linarith [neg_abs_le z.re]
  rw [doubleZetaC]
  rcases le_total N (⌈|z.re|⌉₊ + 3) with h3 | h3
  · exact (zetaN_eq_of_le hh ha hN hz h3).symm
  · exact zetaN_eq_of_le hh ha (by omega) h2 h3

lemma eventually_doubleZetaC (hh : 0 < h) (ha : 0 < a.re) (z : ℂ) : ∃ N : ℕ, 2 ≤ N ∧
    2 - N < z.re ∧ (fun z => doubleZetaC h z a) =ᶠ[𝓝 z] fun z => zetaN h N z a := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 - z.re)
  have h1 : (2 : ℝ) - ((n + 2 : ℕ) : ℝ) < z.re := by push_cast; linarith
  refine ⟨n + 2, by omega, h1, ?_⟩
  filter_upwards [(isOpen_right _).mem_nhds h1] with w hw
  exact doubleZetaC_eq_zetaN hh ha (by omega) hw

/-- The continuation is analytic at every `z ≠ 1, 2`. -/
theorem doubleZetaC_differentiableAt (hh : 0 < h) (ha : 0 < a.re) (h1 : z ≠ 1) (h2 : z ≠ 2) :
    DifferentiableAt ℂ (fun z => doubleZetaC h z a) z := by
  obtain ⟨N, hN, hz, h3⟩ := eventually_doubleZetaC hh ha z
  refine DifferentiableAt.congr_of_eventuallyEq (DifferentiableAt.add ?_
    (mellinN_differentiableAt hh ha hN hz)) h3
  exact DifferentiableAt.fun_sum fun m _ => ((ratio_differentiableAt m h1 h2).const_mul _).mul
    (cpow_differentiable ha _ z)

/-- The continuation is meromorphic on `ℂ`. -/
theorem doubleZetaC_meromorphic (hh : 0 < h) (ha : 0 < a.re) :
    MeromorphicOn (fun z => doubleZetaC h z a) univ := fun z _ => by
  obtain ⟨N, hN, hz, h3⟩ := eventually_doubleZetaC hh ha z
  refine MeromorphicAt.congr (MeromorphicAt.add ?_ ?_) (h3.symm.filter_mono nhdsWithin_le_nhds)
  · exact MeromorphicAt.fun_sum fun m _ => ((MeromorphicAt.const _ z).mul
      (ratio_meromorphicAt m z)).mul ((cpow_differentiable ha _).analyticAt z).meromorphicAt
  · refine AnalyticAt.meromorphicAt ?_
    have h4 : DifferentiableOn ℂ (fun z => mellin (damp (kapN h N) a) (z + N - 2) * (Gamma z)⁻¹)
        {z | (2 - N : ℝ) < z.re} := fun w hw =>
      (mellinN_differentiableAt hh ha hN hw).differentiableWithinAt
    exact h4.analyticAt ((isOpen_right _).mem_nhds hz)

/-- For `Re z > -1` the continuation is the function `doubleZeta`, whose derivative at `z = 0` is
`F_h`. -/
theorem doubleZetaC_eq (hh : 0 < h) (ha : 0 < a.re) (hz : -1 < z.re) :
    doubleZetaC h z a = doubleZeta h z a := by
  rw [doubleZetaC_eq_zetaN hh ha (N := 3) (by norm_num) (by push_cast; linarith),
    zetaN_three hh]

/-- Definition 2.1, eq. (3): the continuation is the sum over the lattice for `Re z > 2`. -/
theorem doubleZetaC_hasSum (hh : 0 < h) (ha : 0 < a.re) (hz : 2 < z.re) :
    HasSum (fun p : ℕ × ℕ => (a + p.1 + p.2 * h) ^ (-z)) (doubleZetaC h z a) := by
  rw [doubleZetaC_eq hh ha (by linarith)]
  exact doubleZeta_hasSum hh ha hz

/-- The continuation is the only one: a function that is meromorphic on `ℂ` and equal to the sum
over the lattice for `Re z > 2` agrees with it near every point, the point itself excepted. -/
theorem doubleZetaC_unique (hh : 0 < h) (ha : 0 < a.re) {f : ℂ → ℂ} (hf : MeromorphicOn f univ)
    (hs : ∀ z : ℂ, 2 < z.re →
      HasSum (fun p : ℕ × ℕ => (a + p.1 + p.2 * h) ^ (-z)) (f z)) (z : ℂ) :
    f =ᶠ[𝓝[≠] z] fun z => doubleZetaC h z a := by
  have h1 : MeromorphicOn (f - fun z => doubleZetaC h z a) univ :=
    hf.sub (doubleZetaC_meromorphic hh ha)
  have h2 : meromorphicOrderAt (f - fun z => doubleZetaC h z a) 3 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_right 2).mem_nhds (x := (3 : ℂ))
      (by norm_num [mem_ofPred_eq]))] with w hw
    rw [Pi.sub_apply, (hs w hw).unique (doubleZetaC_hasSum hh ha hw), sub_self]
  have h3 : meromorphicOrderAt (f - fun z => doubleZetaC h z a) z = ⊤ := by
    by_contra h4
    exact (h1.exists_meromorphicOrderAt_ne_top_iff_forall isConnected_univ).1 ⟨⟨z, mem_univ z⟩, h4⟩
      ⟨3, mem_univ _⟩ h2
  rw [meromorphicOrderAt_eq_top_iff] at h3
  filter_upwards [h3] with w hw using sub_eq_zero.1 hw

/-! ### The continuation in `a` -/

/-- The remainder of the kernel after `N` terms, times `w^{z-1}`, on the half-plane `Re w > 0`. -/
noncomputable def kapS (h : ℝ) (N : ℕ) (z w : ℂ) : ℂ :=
  (genE h 0 w - ∑ m ∈ Finset.range N, coeffE h 0 m * w ^ m) / w ^ N * w ^ (z + N - 3)

lemma rayBound_kapS (hh : 0 < h) {N : ℕ} (hN : 2 ≤ N) (hz : 3 - N ≤ z.re) {c : ℝ} (hc : 0 < c) :
    RayBound (kapS h N z) c where
  diff := by
    have h1 : DifferentiableOn ℂ (genE h 0) {z | 0 < z.re} := by
      refine ((differentiableOn_phiFun.mul (differentiableOn_phiFun.comp (by fun_prop)
        fun z hz => ?_)).mul (by fun_prop)).const_mul _
      rw [Set.mem_ofPred_eq, re_ofReal_mul]; exact mul_pos hh hz
    exact ((h1.sub (by fun_prop)).div (by fun_prop) fun w hw =>
      pow_ne_zero _ (ne_zero_of_re_pos hw)).mul fun w hw =>
        (differentiableAt_id.cpow_const (.inl hw)).differentiableWithinAt
  bound σ hσ := by
    obtain ⟨M, hM, h1⟩ := genE_expansion hh hσ le_rfl hN
    set p : ℝ := z.re + N - 3 with hp
    have hp0 : 0 ≤ p := by rw [hp]; linarith
    refine ⟨M * (Real.exp (Real.pi * |z.im|) * (⌈p⌉₊.factorial / c ^ ⌈p⌉₊ + 1)),
      by positivity, fun w hw hw' => ?_⟩
    have hw0 := ne_zero_of_re_pos hw
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have h2 : ‖(genE h 0 w - ∑ m ∈ Finset.range N, coeffE h 0 m * w ^ m) / w ^ N‖ ≤ M := by
      rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
      simpa using h1 0 (by simp) w hw hw'
    have h3 : ‖w ^ (z + N - 3)‖ ≤ ‖w‖ ^ p * Real.exp (Real.pi * |z.im|) := by
      rw [norm_cpow_of_ne_zero hw0]
      have e1 : (z + N - 3).re = p := by simp [hp]
      have e2 : (z + N - 3).im = z.im := by simp
      rw [e1, e2, div_eq_mul_inv, ← Real.exp_neg]
      gcongr
      have := mul_le_mul (abs_arg_le_pi w) (le_refl |z.im|) (abs_nonneg _) Real.pi_pos.le
      rw [← abs_mul] at this
      exact (neg_le_abs _).trans this
    have h4 : ‖w‖ ^ p ≤ (⌈p⌉₊.factorial / c ^ ⌈p⌉₊ + 1) * Real.exp (c * ‖w‖) := by
      have e1 : 1 ≤ Real.exp (c * ‖w‖) := Real.one_le_exp (by positivity)
      rcases le_total ‖w‖ 1 with h5 | h5
      · have e2 := Real.rpow_le_one hn.le h5 hp0
        have e3 : (0 : ℝ) ≤ ⌈p⌉₊.factorial / c ^ ⌈p⌉₊ := by positivity
        nlinarith
      · have e2 : ‖w‖ ^ p ≤ ‖w‖ ^ ⌈p⌉₊ := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le h5 (Nat.le_ceil p)
        have e3 := Real.pow_div_factorial_le_exp (x := c * ‖w‖) (by positivity) ⌈p⌉₊
        have e4 : ‖w‖ ^ ⌈p⌉₊ ≤ ⌈p⌉₊.factorial / c ^ ⌈p⌉₊ * Real.exp (c * ‖w‖) := by
          rw [mul_pow, div_le_iff₀ (by positivity)] at e3
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          linarith
        nlinarith
    rw [kapS, norm_mul]
    calc _ ≤ M * (‖w‖ ^ p * Real.exp (Real.pi * |z.im|)) := by gcongr
      _ ≤ M * ((⌈p⌉₊.factorial / c ^ ⌈p⌉₊ + 1) * Real.exp (c * ‖w‖) *
          Real.exp (Real.pi * |z.im|)) := by gcongr
      _ = _ := by ring
  nonneg := hc.le

/-- Definition 2.1: the continuation of `ζ_h(z, a)` in `a` to the slit plane `ℂ ∖ (-∞, 0]`. -/
noncomputable def doubleZetaS (h : ℝ) (z a : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (⌈|z.re|⌉₊ + 3), coeffE h 0 m * gammaRatio m z * a ^ (2 - m - z) +
    slitInt (kapS h (⌈|z.re|⌉₊ + 3) z) a * (Gamma z)⁻¹

lemma zetaIndex_le (z : ℂ) : 3 - ((⌈|z.re|⌉₊ + 3 : ℕ) : ℝ) ≤ z.re := by
  push_cast
  linarith [neg_abs_le z.re, Nat.le_ceil |z.re|]

/-- For fixed `z` the continuation is analytic in `a` on `ℂ ∖ (-∞, 0]`. -/
theorem doubleZetaS_differentiableAt (hh : 0 < h) (z : ℂ) (ha : a ∈ slitPlane) :
    DifferentiableAt ℂ (doubleZetaS h z) a := by
  have h1 : 0 < ‖a‖ * Real.cos (arg a / 2) :=
    mul_pos (norm_pos_iff.2 (slitPlane_ne_zero ha)) (cos_half_arg_pos ha)
  refine DifferentiableAt.add (DifferentiableAt.fun_sum fun m _ =>
    (differentiableAt_id.cpow_const ha).const_mul _) (DifferentiableAt.mul_const ?_ _)
  exact differentiableAt_slitInt (rayBound_kapS hh (by omega) (zetaIndex_le z) (half_pos h1))
    ⟨ha, half_lt_self h1⟩

/-- For `Re a > 0` the continuation is `ζ_h(z, a)`. -/
theorem doubleZetaS_eq (hh : 0 < h) (z : ℂ) (ha : 0 < a.re) :
    doubleZetaS h z a = doubleZetaC h z a := by
  rw [doubleZetaS, doubleZetaC, zetaN, slitInt_eq_mellin
    (rayBound_kapS hh (by omega) (zetaIndex_le z) (half_pos ha)) (half_lt_self ha)]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [damp, kapS, kapN, sub_self, cpow_zero, smul_eq_mul]
  rw [show z + ((⌈|z.re|⌉₊ + 3 : ℕ) : ℂ) - 2 - 1 = z + ((⌈|z.re|⌉₊ + 3 : ℕ) : ℂ) - 3 by ring]
  ring

/-- The continuation in `a` is the only one: a function that is analytic on `ℂ ∖ (-∞, 0]` and equal
to `ζ_h(z, a)` for `Re a > 0` is `doubleZetaS h z`. -/
theorem doubleZetaS_unique (hh : 0 < h) (z : ℂ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f slitPlane)
    (hs : ∀ a : ℂ, 0 < a.re → f a = doubleZetaC h z a) : EqOn f (doubleZetaS h z) slitPlane := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (z₀ := 1)
    (hf.analyticOnNhd isOpen_slitPlane)
    (DifferentiableOn.analyticOnNhd (fun a ha =>
      (doubleZetaS_differentiableAt hh z ha).differentiableWithinAt) isOpen_slitPlane)
    isPreconnected_slitPlane (by simp) ?_
  filter_upwards [(isOpen_right 0).mem_nhds (x := (1 : ℂ)) (by simp [Set.mem_ofPred_eq])] with b hb
  rw [hs b hb, doubleZetaS_eq hh z hb]

end GindikinRank
