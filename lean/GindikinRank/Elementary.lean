/-
"The Barnes--Gindikin Symbol at Fractional Rank", Definition 2.1: the elementary function
`u(t) = 1/(1 - e^{-t}) = ∑_{m ≥ 0} e^{-mt}`, which generates the one-variable zeta function, and its
expansion `u(t) = 1/t + 1/2 + t/12 + t² w(t)` with explicit bounds on `t > 0`.
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace GindikinRank

open Set Real

variable {t : ℝ}

/-- `u(t) = 1/(1 - e^{-t})`. -/
noncomputable def geo (t : ℝ) : ℝ := (1 - exp (-t))⁻¹

/-- `v(t) = (u(t) - 1/t - 1/2)/t`. -/
noncomputable def geoV (t : ℝ) : ℝ := (geo t - 1 / t - 1 / 2) / t

/-- `w(t) = (v(t) - 1/12)/t`. -/
noncomputable def geoW (t : ℝ) : ℝ := (geoV t - 1 / 12) / t

lemma one_sub_exp_neg_pos (ht : 0 < t) : 0 < 1 - exp (-t) := by
  have : exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  linarith

lemma geo_eq (ht : 0 < t) : geo t = 1 / t + 1 / 2 + t * geoV t := by
  rw [geoV]; field_simp; ring

lemma geoV_eq (ht : 0 < t) : geoV t = 1 / 12 + t * geoW t := by
  rw [geoW]; field_simp; ring

lemma continuousOn_geo : ContinuousOn geo (Ioi 0) :=
  ContinuousOn.inv₀ (by fun_prop) fun _ ht => (one_sub_exp_neg_pos ht).ne'

lemma continuousOn_geoV : ContinuousOn geoV (Ioi 0) := by
  refine ContinuousOn.div ((continuousOn_geo.sub ?_).sub continuousOn_const) continuousOn_id
    fun _ ht => ne_of_gt ht
  exact continuousOn_const.div continuousOn_id fun _ ht => ne_of_gt ht

lemma continuousOn_geoW : ContinuousOn geoW (Ioi 0) :=
  (continuousOn_geoV.sub continuousOn_const).div continuousOn_id fun _ ht => ne_of_gt ht

lemma geo_mem (ht : 1 ≤ t) : 0 ≤ geo t ∧ geo t ≤ 2 := by
  have h1 := one_sub_exp_neg_pos (by linarith : 0 < t)
  refine ⟨inv_nonneg.2 h1.le, ?_⟩
  rw [geo, inv_le_comm₀ h1 two_pos]
  have h2 : exp (-t) ≤ exp (-1) := exp_le_exp.2 (by linarith)
  have h3 : exp (-1) ≤ 1 / 2 := by
    rw [exp_neg, one_div]
    exact inv_anti₀ two_pos (by have := add_one_le_exp (1 : ℝ); linarith)
  linarith

/-- For `0 < t ≤ 1`, `|w(t)| ≤ 1`. -/
lemma abs_geoW_le_small (ht : 0 < t) (ht' : t ≤ 1) : |geoW t| ≤ 1 := by
  have h1 := exp_bound (x := t) (abs_le.2 ⟨by linarith, ht'⟩) (n := 5) (by norm_num)
  rw [abs_of_pos ht] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  have h2 : t + 1 ≤ exp t := add_one_le_exp t
  have h3 : 0 < exp t - 1 := by linarith
  have h4 : exp (-t) = (exp t)⁻¹ := exp_neg t
  have hE : 0 < exp t := exp_pos t
  have h5 : geoW t = (exp t * (6 * t - 12 - t ^ 2) + 6 * t + 12 + t ^ 2) /
      (12 * t ^ 3 * (exp t - 1)) := by
    have h6 : 1 - (exp t)⁻¹ ≠ 0 := by
      have := one_sub_exp_neg_pos ht
      rw [h4] at this
      exact this.ne'
    rw [geoW, geoV, geo, h4]
    field_simp
    ring
  rw [h5, abs_div, abs_of_pos (by positivity : 0 < 12 * t ^ 3 * (exp t - 1)),
    div_le_one (by positivity)]
  rw [abs_le] at h1 ⊢
  norm_num at h1
  obtain ⟨h7, h8⟩ := h1
  have h9 : 0 < t ^ 5 := by positivity
  have h10 : t ^ 5 ≤ t ^ 4 := pow_le_pow_of_le_one ht.le ht' (by norm_num)
  have h11 : t ^ 6 ≤ t ^ 5 := pow_le_pow_of_le_one ht.le ht' (by norm_num)
  have h12 : 0 < t ^ 6 := by positivity
  have h13 : t ^ 3 * t ≤ t ^ 3 * (exp t - 1) := by gcongr; linarith
  have h14 : t ^ 3 * t = t ^ 4 := by ring
  set P := 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 with hP
  obtain ⟨R, hR⟩ : ∃ R, exp t = P + R := ⟨exp t - P, by ring⟩
  have h15 : |R| ≤ t ^ 5 / 100 := by
    rw [abs_le]
    constructor <;> linarith
  have h16 : |6 * t - 12 - t ^ 2| ≤ 19 := by
    rw [abs_le]
    constructor <;> nlinarith
  have h17 : |R * (6 * t - 12 - t ^ 2)| ≤ t ^ 5 / 100 * 19 := by
    rw [abs_mul]
    exact mul_le_mul h15 h16 (abs_nonneg _) (by positivity)
  rw [abs_le] at h17
  have h18 : P * (6 * t - 12 - t ^ 2) + 6 * t + 12 + t ^ 2 = t ^ 5 / 12 - t ^ 6 / 24 := by
    rw [hP]; ring
  have h19 : exp t * (6 * t - 12 - t ^ 2) + 6 * t + 12 + t ^ 2 =
      (P * (6 * t - 12 - t ^ 2) + 6 * t + 12 + t ^ 2) + R * (6 * t - 12 - t ^ 2) := by
    rw [hR]; ring
  rw [h19, h18]
  constructor <;> nlinarith [h17.1, h17.2]

lemma abs_mul_geoV_le_large (ht : 1 ≤ t) : |t * geoV t| ≤ 4 := by
  have h1 : t * geoV t = geo t - 1 / t - 1 / 2 := by rw [geoV]; field_simp
  have h2 := geo_mem ht
  have h3 : 1 / t ≤ 1 := by rw [div_le_one (by linarith)]; exact ht
  have h4 : 0 ≤ 1 / t := by positivity
  rw [h1, abs_le]
  constructor <;> linarith [h2.1, h2.2]

lemma abs_mul_geoV_le (ht : 0 < t) : |t * geoV t| ≤ 4 := by
  rcases le_total 1 t with h | h
  · exact abs_mul_geoV_le_large h
  · have h1 := abs_geoW_le_small ht h
    rw [abs_le] at h1 ⊢
    rw [geoV_eq ht]
    constructor <;> nlinarith [h1.1, h1.2, mul_pos ht ht]

lemma abs_geoV_le (ht : 0 < t) : |geoV t| ≤ 4 := by
  rcases le_total 1 t with h | h
  · have h1 := abs_mul_geoV_le_large h
    rw [abs_mul, abs_of_pos ht] at h1
    nlinarith [abs_nonneg (geoV t)]
  · have h1 := abs_geoW_le_small ht h
    rw [abs_le] at h1 ⊢
    rw [geoV_eq ht]
    constructor <;> nlinarith [h1.1, h1.2]

lemma abs_geoW_le (ht : 0 < t) : |geoW t| ≤ 5 := by
  rcases le_total 1 t with h | h
  · have h1 := abs_geoV_le ht
    have h2 : |t * geoW t| ≤ 5 := by
      have h3 : t * geoW t = geoV t - 1 / 12 := by rw [geoV_eq ht]; ring
      rw [abs_le] at h1 ⊢
      rw [h3]
      constructor <;> linarith [h1.1, h1.2]
    rw [abs_mul, abs_of_pos ht] at h2
    nlinarith [abs_nonneg (geoW t)]
  · linarith [abs_geoW_le_small ht h]

/-- `v(t) ≥ 0` for `t > 0`. -/
lemma geoV_nonneg (ht : 0 < t) : 0 ≤ geoV t := by
  have h1 : MonotoneOn (fun t : ℝ => (t - 2) * exp t + t + 2) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x hx => ?_
    have h2 : HasDerivAt (fun t : ℝ => (t - 2) * exp t + t + 2) ((x - 1) * exp x + 1) x := by
      have h3 := ((((hasDerivAt_id x).sub_const 2).mul (hasDerivAt_exp x)).add
        (hasDerivAt_id x)).add_const 2
      refine h3.congr_deriv ?_
      simp only [id]; ring
    rw [h2.deriv]
    have h4 := add_one_le_exp (-x)
    have h5 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos x]
  have h2 := h1 self_mem_Ici (mem_Ici.2 ht.le) ht.le
  simp only [exp_zero] at h2
  have h4 : exp (-t) = (exp t)⁻¹ := exp_neg t
  have hE : 0 < exp t := exp_pos t
  have h3 : 0 < exp t - 1 := by linarith [add_one_le_exp t]
  have h6 : 1 - (exp t)⁻¹ ≠ 0 := by
    have := one_sub_exp_neg_pos ht
    rw [h4] at this
    exact this.ne'
  have h5 : geoV t = ((t - 2) * exp t + t + 2) / (2 * t ^ 2 * (exp t - 1)) := by
    rw [geoV, geo, h4]
    field_simp
    ring
  rw [h5]
  exact div_nonneg (by linarith) (by positivity)

end GindikinRank
