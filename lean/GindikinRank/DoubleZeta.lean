/-
"The Barnes--Gindikin Symbol at Fractional Rank", Definition 2.1 and eqs. (3), (4), (12), (21),
(22), (23): the Barnes double zeta function `ζ_h(z, a)`, its continuation to `z = 0`, the function
`F_h(a) = ∂_z ζ_h(z, a)|_{z = 0}`, its two difference equations and its behaviour under
`h ↦ 1/h`.

The sum over the lattice is `Γ(z)⁻¹ ∫₀^∞ t^{z-1} u(t) u(ht) e^{-at} dt`, with
`u(t) = 1/(1 - e^{-t})`. Expanding `u(t) u(ht)` at `t = 0` to the constant term gives the
continuation to `Re z > -1` (`GindikinRank.Kernel`), which is all that `F_h` needs. The continuation
to `ℂ` is in `GindikinRank.ZetaContinuation`.
-/
import GindikinRank.Lerch
import Mathlib.Analysis.Meromorphic.Order

namespace GindikinRank

open Set Filter Topology MeasureTheory Complex

variable {a z : ℂ} {h : ℝ}

/-- The remainder of `u(t) u(ht) = t⁻²/h + (1 + h)t⁻¹/(2h) + (h² + 3h + 1)/(12h) + t κ(t)`. -/
noncomputable def remTwo (h t : ℝ) : ℝ :=
  h ^ 2 * geoW (h * t) + geoW t / h + (geoV t + h * geoV (h * t)) / 2 +
    h * (t * geoV t) * geoV (h * t)

/-- The kernel of `u(t) u(ht)`. -/
noncomputable def kernelTwo (h : ℝ) : Kernel where
  c₂ := 1 / h
  c₁ := (1 + h) / (2 * h)
  c₀ := (h ^ 2 + 3 * h + 1) / (12 * h)
  κ t := remTwo h t

lemma abs_remTwo_le (hh : 0 < h) {t : ℝ} (ht : 0 < t) :
    |remTwo h t| ≤ h ^ 2 * 5 + 5 / h + (4 + h * 4) / 2 + h * 4 * 4 := by
  have hht : 0 < h * t := mul_pos hh ht
  have h1 := abs_geoW_le hht
  have h2 := abs_geoW_le ht
  have h3 := abs_geoV_le ht
  have h4 := abs_geoV_le hht
  have h5 := abs_mul_geoV_le ht
  rw [remTwo]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · rw [abs_mul, abs_of_pos (by positivity : 0 < h ^ 2)]; gcongr
  · rw [abs_div, abs_of_pos hh]; gcongr
  · rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    gcongr
    refine (abs_add_le _ _).trans (add_le_add h3 ?_)
    rw [abs_mul, abs_of_pos hh]; gcongr
  · rw [abs_mul, abs_mul, abs_of_pos hh]; gcongr

lemma continuousOn_remTwo (hh : 0 < h) : ContinuousOn (remTwo h) (Ioi 0) := by
  have h1 : ContinuousOn (fun t : ℝ => h * t) (Ioi 0) := by fun_prop
  have h2 : MapsTo (fun t : ℝ => h * t) (Ioi 0) (Ioi 0) := fun t ht => mul_pos hh ht
  have h3 := continuousOn_geoV.comp h1 h2
  have h4 := continuousOn_geoW.comp h1 h2
  have h5 := continuousOn_geoV
  have h6 := continuousOn_geoW
  exact (((continuousOn_const.mul h4).add (h6.div_const h)).add
    ((h5.add (continuousOn_const.mul h3)).div_const 2)).add
    ((continuousOn_const.mul (continuousOn_id.mul h5)).mul h3)

lemma kernelTwo_good (hh : 0 < h) : (kernelTwo h).Good 0 where
  cont := continuous_ofReal.comp_continuousOn (continuousOn_remTwo hh)
  bdd := ⟨h ^ 2 * 5 + 5 / h + (4 + h * 4) / 2 + h * 4 * 4, fun t ht => by
    rw [kernelTwo, norm_real, Real.norm_eq_abs, zero_mul, Real.exp_zero, mul_one]
    exact abs_remTwo_le hh ht⟩
  nonneg := le_rfl

lemma kernelTwo_fn (hh : 0 < h) {t : ℝ} (ht : 0 < t) :
    (kernelTwo h).fn t = (geo t * geo (h * t) : ℝ) := by
  have hht : 0 < h * t := mul_pos hh ht
  have h1 : (geo t * geo (h * t) : ℝ) = 1 / h / t ^ 2 + (1 + h) / (2 * h) / t +
      (h ^ 2 + 3 * h + 1) / (12 * h) + t * remTwo h t := by
    have h2 := geoV_eq ht
    have h3 := geoV_eq hht
    have h4 : geo t * geo (h * t) = 1 / (h * t ^ 2) + 1 / (2 * t) + 1 / (2 * h * t) + 1 / 4 +
        h * geoV (h * t) + geoV t / h + t * ((geoV t + h * geoV (h * t)) / 2) +
        t * (h * (t * geoV t) * geoV (h * t)) := by
      rw [geo_eq ht, geo_eq hht]; field_simp; ring
    have h5 : h * geoV (h * t) = h / 12 + t * (h ^ 2 * geoW (h * t)) := by rw [h3]; ring
    have h6 : geoV t / h = 1 / (12 * h) + t * (geoW t / h) := by rw [h2]; field_simp
    rw [h4, remTwo]
    have h7 : 1 / (h * t ^ 2) + 1 / (2 * t) + 1 / (2 * h * t) + 1 / 4 + h / 12 + 1 / (12 * h) =
        1 / h / t ^ 2 + (1 + h) / (2 * h) / t + (h ^ 2 + 3 * h + 1) / (12 * h) := by
      field_simp; ring
    linear_combination h5 + h6 + h7
  rw [h1, Kernel.fn, kernelTwo]
  push_cast; ring

/-- The Barnes double zeta function `ζ_h(z, a) = ζ₂(z, a | 1, h)`, Definition 2.1, eq. (3), for
`Re a > 0`, continued in `z` to `Re z > -1`, `z ≠ 1, 2`. It is the sum over the lattice for
`Re z > 2` (`doubleZeta_hasSum`) and the only meromorphic continuation (`doubleZeta_unique`). The
continuation to all `z` is `doubleZetaC` in `ZetaContinuation.lean`. -/
noncomputable def doubleZeta (h : ℝ) (z a : ℂ) : ℂ := (kernelTwo h).zeta z a

/-- Definition 2.1, eq. (4): `F_h(a) = ∂_z ζ_h(z, a)|_{z = 0}`, for `Re a > 0`. For other `a` the
value has no meaning. The continuation of `F_h` to the slit plane is `barnesFs`. -/
noncomputable def barnesF (h : ℝ) (a : ℂ) : ℂ := deriv (fun z => doubleZeta h z a) 0

/-- Definition 2.1, eq. (3): `ζ_h(z, a) = ∑_{m, n ≥ 0} (a + m + nh)^{-z}` for `Re z > 2`, with
principal powers. -/
theorem doubleZeta_hasSum (hh : 0 < h) (ha : 0 < a.re) (hz : 2 < z.re) :
    HasSum (fun p : ℕ × ℕ => (a + p.1 + p.2 * h) ^ (-z)) (doubleZeta h z a) := by
  have h1 := Kernel.hasSum_zeta (kernelTwo_good hh) (ι := ℕ × ℕ)
    (p := fun p => (p.1 : ℝ) + p.2 * h) (g := fun t => geo t * geo (h * t))
    (fun p => by positivity) (fun t ht => kernelTwo_fn hh ht) (fun t ht => ?_) ha hz
  · refine h1.congr_fun fun p => ?_
    push_cast; rw [add_assoc]
  · have h2 := hasSum_geo ht
    have h3 := hasSum_geo (mul_pos hh ht)
    have h4 := h2.mul h3 (h2.summable.mul_of_nonneg h3.summable
      (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le)
    refine h4.congr_fun fun p => ?_
    rw [← Real.exp_add]; congr 1; ring

/-- `(z - 1)(z - 2) ζ_h(z, a)` extends to an analytic function of `z` on `Re z > -1`. -/
lemma cont_doubleZeta (hh : 0 < h) (ha : 0 < a.re) : Cont fun z => doubleZeta h z a :=
  Kernel.cont_zeta (kernelTwo_good hh) ha

lemma Cont.meromorphicOn {f : ℂ → ℂ} (hf : Cont f) : MeromorphicOn f {z | -1 < z.re} := by
  obtain ⟨W, h1, h2⟩ := hf
  intro z hz
  have h3 : MeromorphicAt (fun z => W z / ((z - 1) * (z - 2))) z :=
    (h1.analyticOnNhd (isOpen_right _) z hz).meromorphicAt.div (by fun_prop)
  refine h3.congr ?_
  have h4 : ∀ w : ℂ, ∀ᶠ y in 𝓝[≠] z, y ≠ w := fun w => by
    rcases eq_or_ne z w with rfl | h5
    · exact self_mem_nhdsWithin
    · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h5)
  filter_upwards [h4 1, h4 2, mem_nhdsWithin_of_mem_nhds ((isOpen_right (-1)).mem_nhds hz)]
    with y h5 h6 h7
  rw [h2 y h7 h5 h6]
  have h8 : y - 1 ≠ 0 := sub_ne_zero.2 h5
  have h9 : y - 2 ≠ 0 := sub_ne_zero.2 h6
  field_simp

/-- The continuation is unique: a function that is meromorphic for `Re z > -1` and is the sum over
the lattice for `Re z > 2` agrees with `ζ_h(z, a)` near every point, that point excepted. -/
theorem doubleZeta_unique (hh : 0 < h) (ha : 0 < a.re) {f : ℂ → ℂ}
    (hf : MeromorphicOn f {z | -1 < z.re})
    (hs : ∀ z : ℂ, 2 < z.re →
      HasSum (fun p : ℕ × ℕ => (a + p.1 + p.2 * h) ^ (-z)) (f z)) (hz : -1 < z.re) :
    f =ᶠ[𝓝[≠] z] fun z => doubleZeta h z a := by
  have hU : IsConnected {z : ℂ | -1 < z.re} :=
    ⟨⟨0, by norm_num [mem_ofPred_eq]⟩, isPreconnected_right _⟩
  have h1 : MeromorphicOn (f - fun z => doubleZeta h z a) {z | -1 < z.re} :=
    hf.sub (cont_doubleZeta hh ha).meromorphicOn
  have h2 : meromorphicOrderAt (f - fun z => doubleZeta h z a) 3 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_right 2).mem_nhds (x := (3 : ℂ))
      (by norm_num [mem_ofPred_eq]))] with w hw
    rw [Pi.sub_apply, (hs w hw).unique (doubleZeta_hasSum hh ha hw), sub_self]
  have h3 : meromorphicOrderAt (f - fun z => doubleZeta h z a) z = ⊤ := by
    by_contra h4
    exact (h1.exists_meromorphicOrderAt_ne_top_iff_forall hU).1 ⟨⟨z, hz⟩, h4⟩
      ⟨3, by norm_num [mem_ofPred_eq]⟩ h2
  rw [meromorphicOrderAt_eq_top_iff] at h3
  filter_upwards [h3] with w hw using sub_eq_zero.1 hw

lemma hasDerivAt_doubleZeta (hh : 0 < h) (ha : 0 < a.re) :
    HasDerivAt (fun z => doubleZeta h z a) (barnesF h a) 0 :=
  (Kernel.hasDerivAt_zeta (kernelTwo_good hh) ha).differentiableAt.hasDerivAt

/-- `F_h` is analytic for `Re a > 0`. -/
theorem differentiableOn_barnesF (hh : 0 < h) :
    DifferentiableOn ℂ (barnesF h) {a | 0 < a.re} :=
  (Kernel.differentiableOn_logGamma (kernelTwo_good hh)).congr fun _ ha =>
    (Kernel.hasDerivAt_zeta (kernelTwo_good hh) ha).deriv

/-- The polynomial `Q_h(a) = a²/(2h) - (1 + h)a/(2h) + (h² + 3h + 1)/(12h)`. -/
noncomputable def barnesQ (h : ℝ) (a : ℂ) : ℂ :=
  a ^ 2 / (2 * h) - (1 + h) * a / (2 * h) + (h ^ 2 + 3 * h + 1) / (12 * h)

/-- Theorem 4.3, first formula: `ζ_h(0, a) = Q_h(a)`. -/
theorem doubleZeta_zero (h : ℝ) (a : ℂ) : doubleZeta h 0 a = barnesQ h a := by
  rw [doubleZeta, Kernel.zeta_zero, kernelTwo, barnesQ]; ring

/-! ### The difference equations -/

lemma geo_mul_one_sub {t : ℝ} (ht : 0 < t) : geo t * (1 - Real.exp (-t)) = 1 :=
  inv_mul_cancel₀ (one_sub_exp_neg_pos ht).ne'

lemma re_add_pos (ha : 0 < a.re) {x : ℝ} (hx : 0 ≤ x) : 0 < (a + x).re := by
  rw [add_re, ofReal_re]; linarith

lemma re_div_pos (hh : 0 < h) (ha : 0 < a.re) : 0 < (a / h).re := by
  rw [div_ofReal_re]; positivity

/-- Eq. (12) for `Re z > 2`: `ζ_h(z, a) - ζ_h(z, a + h) = ζ_H(z, a)`. -/
lemma doubleZeta_sub_h_aux (hh : 0 < h) (ha : 0 < a.re) (hz : 2 < z.re) :
    doubleZeta h z a - doubleZeta h z (a + h) = hurwitz z a := by
  have ha' : 0 < (a + h).re := re_add_pos ha hh.le
  have h1 := hasMellin_sub (Kernel.hasMellin (kernelTwo_good hh) ha hz).1
    (Kernel.hasMellin (kernelTwo_good hh) ha' hz).1
  rw [doubleZeta, doubleZeta, hurwitz, Kernel.zeta_eq (kernelTwo_good hh) ha hz,
    Kernel.zeta_eq (kernelTwo_good hh) ha' hz, Kernel.zeta_eq kernelOne_good ha hz, ← sub_div,
    ← h1.2]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have h2 := geo_mul_one_sub (mul_pos hh ht)
  have h3 : exp (-((a + h) * t)) = exp (-(a * t)) * (Real.exp (-(h * t)) : ℝ) := by
    rw [ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have h4 : ((geo (h * t) : ℝ) : ℂ) * (1 - (Real.exp (-(h * t)) : ℝ)) = 1 := by
    exact_mod_cast h2
  simp only [damp, smul_eq_mul]
  rw [kernelTwo_fn hh ht, kernelOne_fn ht, h3]
  push_cast at h4 ⊢
  linear_combination (t : ℂ) ^ (z - 1) * (geo t : ℂ) * exp (-(a * t)) * h4

/-- Eq. (21) for `Re z > 2`: `ζ_h(z, a) - ζ_h(z, a + 1) = h^{-z} ζ_H(z, a/h)`. -/
lemma doubleZeta_sub_one_aux (hh : 0 < h) (ha : 0 < a.re) (hz : 2 < z.re) :
    doubleZeta h z a - doubleZeta h z (a + 1) = (h : ℂ) ^ (-z) * hurwitz z (a / h) := by
  have ha' : 0 < (a + 1).re := by simpa using re_add_pos ha (zero_le_one)
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have h1 := hasMellin_sub (Kernel.hasMellin (kernelTwo_good hh) ha hz).1
    (Kernel.hasMellin (kernelTwo_good hh) ha' hz).1
  rw [doubleZeta, doubleZeta, hurwitz, Kernel.zeta_eq (kernelTwo_good hh) ha hz,
    Kernel.zeta_eq (kernelTwo_good hh) ha' hz, Kernel.zeta_eq kernelOne_good (re_div_pos hh ha) hz,
    ← sub_div, ← h1.2, ← mul_div_assoc, ← smul_eq_mul (a := (h : ℂ) ^ (-z)),
    ← mellin_comp_mul_left _ _ hh]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have h3 : exp (-((a + 1) * t)) = exp (-(a * t)) * (Real.exp (-t) : ℝ) := by
    rw [ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have h4 : ((geo t : ℝ) : ℂ) * (1 - (Real.exp (-t) : ℝ)) = 1 := by
    exact_mod_cast geo_mul_one_sub ht
  have h5 : a / h * ((h * t : ℝ) : ℂ) = a * t := by push_cast; field_simp
  simp only [damp, smul_eq_mul]
  rw [kernelTwo_fn hh ht, kernelOne_fn (mul_pos hh ht), h3, h5]
  push_cast at h4 ⊢
  linear_combination (t : ℂ) ^ (z - 1) * (geo (h * t) : ℂ) * exp (-(a * t)) * h4

/-- For `Re z > 2`: `ζ_h(z, a) = h^{-z} ζ_{1/h}(z, a/h)`. -/
lemma doubleZeta_inv_aux (hh : 0 < h) (ha : 0 < a.re) (hz : 2 < z.re) :
    doubleZeta h z a = (h : ℂ) ^ (-z) * doubleZeta h⁻¹ z (a / h) := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have hi : 0 < h⁻¹ := inv_pos.2 hh
  rw [doubleZeta, doubleZeta, Kernel.zeta_eq (kernelTwo_good hh) ha hz,
    Kernel.zeta_eq (kernelTwo_good hi) (re_div_pos hh ha) hz, ← mul_div_assoc,
    ← smul_eq_mul (a := (h : ℂ) ^ (-z)), ← mellin_comp_mul_left _ _ hh]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have h5 : a / h * ((h * t : ℝ) : ℂ) = a * t := by push_cast; field_simp
  have h6 : h⁻¹ * (h * t) = t := by field_simp
  simp only [damp, smul_eq_mul]
  rw [kernelTwo_fn hh ht, kernelTwo_fn hi (mul_pos hh ht), h5, h6, mul_comm (geo t)]

lemma cont_cpow_mul (hh : 0 < h) {f : ℂ → ℂ} (hf : Cont f) :
    Cont fun z => (h : ℂ) ^ (-z) * f z :=
  hf.mul_left fun _ _ => (differentiableAt_id.neg.const_cpow
    (.inl (ofReal_ne_zero.2 hh.ne'))).differentiableWithinAt

/-- Eq. (12): `ζ_h(z, a) - ζ_h(z, a + h) = ζ_H(z, a)` for `Re z > -1`, `z ≠ 1, 2`. -/
theorem doubleZeta_sub_h (hh : 0 < h) (ha : 0 < a.re) (hz : -1 < z.re) (h1 : z ≠ 1)
    (h2 : z ≠ 2) : doubleZeta h z a - doubleZeta h z (a + h) = hurwitz z a :=
  ((cont_doubleZeta hh ha).sub (cont_doubleZeta hh (re_add_pos ha hh.le))).eq_of_eq
    (Kernel.cont_zeta kernelOne_good ha) (fun _ hw => doubleZeta_sub_h_aux hh ha hw) hz h1 h2

/-- Eq. (13): `ζ_h(z, a) - ζ_h(z, a + Nh) = ∑_{k < N} ζ_H(z, a + kh)` for `Re z > -1`,
`z ≠ 1, 2`. -/
theorem doubleZeta_sub_nat_mul_h (hh : 0 < h) (ha : 0 < a.re) (hz : -1 < z.re) (h1 : z ≠ 1)
    (h2 : z ≠ 2) (N : ℕ) : doubleZeta h z a - doubleZeta h z (a + N * h) =
      ∑ k ∈ Finset.range N, hurwitz z (a + k * h) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h3 : 0 < (a + N * h).re := by
      have := re_add_pos ha (x := N * h) (by positivity)
      push_cast at this; exact this
    have h4 := doubleZeta_sub_h hh h3 hz h1 h2
    rw [Finset.sum_range_succ, ← ih, ← h4,
      show a + ((N + 1 : ℕ) : ℂ) * h = a + N * h + h by push_cast; ring]
    ring

/-- Eq. (21): `ζ_h(z, a) - ζ_h(z, a + 1) = h^{-z} ζ_H(z, a/h)` for `Re z > -1`, `z ≠ 1, 2`. -/
theorem doubleZeta_sub_one (hh : 0 < h) (ha : 0 < a.re) (hz : -1 < z.re) (h1 : z ≠ 1)
    (h2 : z ≠ 2) :
    doubleZeta h z a - doubleZeta h z (a + 1) = (h : ℂ) ^ (-z) * hurwitz z (a / h) :=
  ((cont_doubleZeta hh ha).sub (cont_doubleZeta hh
    (by simpa using re_add_pos ha zero_le_one))).eq_of_eq
    (cont_cpow_mul hh (Kernel.cont_zeta kernelOne_good (re_div_pos hh ha)))
    (fun _ hw => doubleZeta_sub_one_aux hh ha hw) hz h1 h2

/-- The scaling step in the proof of Theorem 4.3: `ζ_h(z, a) = h^{-z} ζ_{1/h}(z, a/h)` for
`Re z > -1`, `z ≠ 1, 2`. -/
theorem doubleZeta_inv (hh : 0 < h) (ha : 0 < a.re) (hz : -1 < z.re) (h1 : z ≠ 1) (h2 : z ≠ 2) :
    doubleZeta h z a = (h : ℂ) ^ (-z) * doubleZeta h⁻¹ z (a / h) :=
  (cont_doubleZeta hh ha).eq_of_eq
    (cont_cpow_mul hh (cont_doubleZeta (inv_pos.2 hh) (re_div_pos hh ha)))
    (fun _ hw => doubleZeta_inv_aux hh ha hw) hz h1 h2

lemma hasDerivAt_cpow_mul (hh : 0 < h) {f : ℂ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun z => (h : ℂ) ^ (-z) * f z) (f' - Real.log h * f 0) 0 := by
  have h1 := ((hasDerivAt_id (0 : ℂ)).neg.const_cpow (c := (h : ℂ))
    (.inl (ofReal_ne_zero.2 hh.ne'))).mul hf
  refine h1.congr_deriv ?_
  simp only [Pi.neg_apply, id, neg_zero, cpow_zero, ofReal_log hh.le]
  ring

/-- Eq. (14) at `N = 1`: `F_h(a) - F_h(a + h) = ∂_z ζ_H(z, a)|_{z = 0}`. -/
theorem barnesF_sub_h (hh : 0 < h) (ha : 0 < a.re) :
    barnesF h a - barnesF h (a + h) = lerch a := by
  have ha' := re_add_pos ha hh.le
  exact ((hasDerivAt_doubleZeta hh ha).sub (hasDerivAt_doubleZeta hh ha')).unique
    ((hasDerivAt_hurwitz ha).congr_of_eventuallyEq
      (((cont_doubleZeta hh ha).sub (cont_doubleZeta hh ha')).eventuallyEq_zero
        (Kernel.cont_zeta kernelOne_good ha) fun _ hw => doubleZeta_sub_h_aux hh ha hw))

/-- Eq. (14): `F_h(a) - F_h(a + Nh) = ∑_{k < N} (log Γ(a + kh) - (1/2) log 2π)` for `Re a > 0`, with
the branch of `log Γ` that is real for real arguments. -/
theorem barnesF_sub_nat_mul_h (hh : 0 < h) (ha : 0 < a.re) {L : ℂ → ℂ} (hL : IsLogGamma L)
    (N : ℕ) : barnesF h a - barnesF h (a + N * h) =
      ∑ k ∈ Finset.range N, (L (a + k * h) - Real.log (2 * Real.pi) / 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h3 : 0 < (a + N * h).re := by
      have := re_add_pos ha (x := N * h) (by positivity)
      push_cast at this; exact this
    rw [Finset.sum_range_succ, ← ih, hL.eq h3, add_sub_cancel_right, ← barnesF_sub_h hh h3,
      show a + ((N + 1 : ℕ) : ℂ) * h = a + N * h + h by push_cast; ring]
    ring

/-- Eq. (22): `F_h(a) - F_h(a + 1) = ∂_z ζ_H(z, a/h)|_{z = 0} + (a/h - 1/2) log h`. -/
theorem barnesF_sub_one (hh : 0 < h) (ha : 0 < a.re) :
    barnesF h a - barnesF h (a + 1) = lerch (a / h) + (a / h - 1 / 2) * Real.log h := by
  have ha' : 0 < (a + 1).re := by simpa using re_add_pos ha zero_le_one
  have h1 := ((hasDerivAt_doubleZeta hh ha).sub (hasDerivAt_doubleZeta hh ha')).unique
    ((hasDerivAt_cpow_mul hh (hasDerivAt_hurwitz (re_div_pos hh ha))).congr_of_eventuallyEq
      (((cont_doubleZeta hh ha).sub (cont_doubleZeta hh ha')).eventuallyEq_zero
        (cont_cpow_mul hh (Kernel.cont_zeta kernelOne_good (re_div_pos hh ha)))
        fun _ hw => doubleZeta_sub_one_aux hh ha hw))
  rw [h1, hurwitz_zero]; ring

lemma barnesQ_inv (hh : 0 < h) (a : ℂ) : barnesQ h⁻¹ (a / h) = barnesQ h a := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  rw [barnesQ, barnesQ]; push_cast; field_simp; ring

/-- Theorem 4.3, eq. (23): `F_h(a) = F_{1/h}(a/h) - log h · Q_h(a)` for `Re a > 0`. -/
theorem barnesF_duality (hh : 0 < h) (ha : 0 < a.re) :
    barnesF h a = barnesF h⁻¹ (a / h) - Real.log h * barnesQ h a := by
  have h1 := (hasDerivAt_doubleZeta hh ha).unique
    ((hasDerivAt_cpow_mul hh (hasDerivAt_doubleZeta (inv_pos.2 hh)
      (re_div_pos hh ha))).congr_of_eventuallyEq ((cont_doubleZeta hh ha).eventuallyEq_zero
        (cont_cpow_mul hh (cont_doubleZeta (inv_pos.2 hh) (re_div_pos hh ha)))
        fun _ hw => doubleZeta_inv_aux hh ha hw))
  rw [h1, doubleZeta_zero, barnesQ_inv hh]

end GindikinRank
