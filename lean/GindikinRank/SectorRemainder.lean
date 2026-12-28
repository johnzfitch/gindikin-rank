/-
"The Barnes--Gindikin Symbol at Fractional Rank", Lemma 7.6 with eqs. (48) and (50): the remainder
`E_M(z, a)` of the expansion of the double zeta function in `a`, its value and derivative at
`z = 0`, and the continuation of `∂_z E_M(0, a)` to the slit plane with the bound `O(|a|^{-M-1})`
on sectors.

The derivative `∂_z E_M(0, a)` is `F_h(a)` minus the first terms of eq. (45), so that the lemma
follows from `GindikinRank.SlitPlane` and `GindikinRank.Asymptotics`. The paper takes it from
Ruijsenaars.
-/
import GindikinRank.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

namespace GindikinRank

open Finset Filter Topology Complex

variable {h : ℝ} {a z : ℂ}

/-- Eq. (50) and its companion for `n ≥ 1`: the quotients `Γ(z + n)/Γ(z)` in eq. (48) as rational
functions of `z`. -/
theorem gamma_ratios (hz : ∀ m : ℤ, z ≠ m) :
    Gamma (z - 2) / Gamma z = 1 / ((z - 1) * (z - 2)) ∧ Gamma (z - 1) / Gamma z = 1 / (z - 1) ∧
      ∀ n : ℕ, Gamma (z + n) / Gamma z = (ascPochhammer ℂ n).eval z := by
  have h1 : z - 1 ≠ 0 := sub_ne_zero.2 (by simpa using hz 1)
  have h2 : z - 2 ≠ 0 := sub_ne_zero.2 (by simpa using hz 2)
  have h3 : ∀ m : ℕ, z ≠ -m := fun m => by simpa using hz (-m)
  have h4 : Gamma z ≠ 0 := Gamma_ne_zero h3
  have h5 : Gamma z = (z - 1) * Gamma (z - 1) := by
    have := Gamma_add_one (z - 1) h1
    rwa [sub_add_cancel] at this
  have h6 : Gamma (z - 1) = (z - 2) * Gamma (z - 2) := by
    have := Gamma_add_one (z - 2) h2
    rwa [show z - 2 + 1 = z - 1 by ring] at this
  refine ⟨?_, ?_, fun n => Gamma_add_nat_div_Gamma_eq z h3⟩
  · rw [div_eq_div_iff h4 (mul_ne_zero h1 h2), h5, h6]; ring
  · rw [div_eq_div_iff h4 h1, h5]; ring

/-- The first terms of eq. (48), with `Γ(z + n)/Γ(z)` written as a rational function:
`∑_{n = -2}^M c_n(h) (Γ(z + n)/Γ(z)) a^{-z-n}`. -/
noncomputable def zetaMain (h : ℝ) (M : ℕ) (z a : ℂ) : ℂ :=
  1 / h * (1 / ((z - 1) * (z - 2))) * a ^ (-z + 2) + (1 + h) / (2 * h) * (1 / (z - 1)) *
    a ^ (-z + 1) + (h ^ 2 + 3 * h + 1) / (12 * h) * a ^ (-z) +
      ∑ n ∈ Icc 1 M, coeffC h n * (ascPochhammer ℂ n).eval z * a ^ (-z - n)

/-- The remainder `E_M(z, a)` of eq. (48). -/
noncomputable def zetaRem (h : ℝ) (M : ℕ) (z a : ℂ) : ℂ := doubleZeta h z a - zetaMain h M z a

/-- The first terms of eq. (45), which are `∂_z` of those of eq. (48) at `z = 0`. -/
noncomputable def stirlingMain (h : ℝ) (M : ℕ) (a : ℂ) : ℂ :=
  -(a ^ 2 * log a) / (2 * h) + 3 * a ^ 2 / (4 * h) + (1 + h) * a * (log a - 1) / (2 * h) -
    (h ^ 2 + 3 * h + 1) * log a / (12 * h) +
      ∑ n ∈ Icc 1 M, coeffC h n * (n - 1).factorial / a ^ n

/-- `E_M(0, a) = 0`. -/
theorem zetaRem_zero (hh : 0 < h) (M : ℕ) (a : ℂ) : zetaRem h M 0 a = 0 := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have h1 : ∑ n ∈ Icc 1 M, coeffC h n * (ascPochhammer ℂ n).eval 0 * a ^ (-0 - n : ℂ) = 0 :=
    sum_eq_zero fun n hn => by
      rw [ascPochhammer_ne_zero_eval_zero ℂ (by have := (mem_Icc.1 hn).1; omega)]; simp
  rw [zetaRem, doubleZeta_zero, zetaMain, h1, barnesQ]
  have h2 : a ^ (-0 + 2 : ℂ) = a ^ 2 := by rw [neg_zero, zero_add]; exact cpow_ofNat a 2
  rw [h2]
  simp only [neg_zero, zero_add, cpow_one, cpow_zero]
  field_simp
  ring

lemma hasDerivAt_cpow_neg (ha : a ≠ 0) (c : ℂ) :
    HasDerivAt (fun z : ℂ => a ^ (-z + c)) (-(a ^ c * log a)) 0 := by
  have h1 : HasDerivAt (fun z : ℂ => -z + c) (-1) 0 := (hasDerivAt_neg 0).add_const c
  convert h1.const_cpow (c := a) (Or.inl ha) using 1
  simp

lemma hasDerivAt_poch (n : ℕ) : HasDerivAt (fun z : ℂ => (ascPochhammer ℂ (n + 1)).eval z)
    n.factorial 0 := by
  have h1 : (fun z : ℂ => (ascPochhammer ℂ (n + 1)).eval z) =
      fun z => z * (ascPochhammer ℂ n).eval (z + 1) := by
    ext z
    rw [ascPochhammer_succ_left]; simp
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (ascPochhammer ℂ n).eval (z + 1)) 0 :=
    ((ascPochhammer ℂ n).differentiable _).comp 0 (by fun_prop)
  rw [h1]
  convert (hasDerivAt_id' (0 : ℂ)).fun_mul h2.hasDerivAt using 1
  simp

lemma hasDerivAt_zetaMain (hh : 0 < h) (M : ℕ) (ha : a ≠ 0) :
    HasDerivAt (fun z => zetaMain h M z a) (stirlingMain h M a) 0 := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have h1 : HasDerivAt (fun z : ℂ => 1 / ((z - 1) * (z - 2))) (3 / 4) 0 := by
    have e1 : HasDerivAt (fun z : ℂ => (z - 1) * (z - 2)) (1 * (0 - 2) + (0 - 1) * 1) 0 :=
      ((hasDerivAt_id' (0 : ℂ)).sub_const 1).fun_mul ((hasDerivAt_id' (0 : ℂ)).sub_const 2)
    simp only [one_div]
    convert e1.fun_inv (by norm_num) using 1
    norm_num
  have h2 : HasDerivAt (fun z : ℂ => 1 / (z - 1)) (-1) 0 := by
    simp only [one_div]
    convert ((hasDerivAt_id' (0 : ℂ)).sub_const 1).fun_inv (by norm_num) using 1
    norm_num
  have h3 := ((((h1.const_mul (1 / h : ℂ)).fun_mul (hasDerivAt_cpow_neg ha 2)).fun_add
    ((h2.const_mul ((1 + h) / (2 * h) : ℂ)).fun_mul (hasDerivAt_cpow_neg ha 1))).fun_add
      ((hasDerivAt_cpow_neg ha 0).const_mul ((h ^ 2 + 3 * h + 1) / (12 * h) : ℂ)))
  have h4 : ∀ n ∈ Icc 1 M, HasDerivAt (fun z : ℂ =>
      coeffC h n * (ascPochhammer ℂ n).eval z * a ^ (-z - n))
        (coeffC h n * (n - 1).factorial / a ^ n) 0 := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := (mem_Icc.1 hn).1; omega⟩
    simp only [sub_eq_add_neg]
    convert ((hasDerivAt_poch m).const_mul (coeffC h (m + 1))).fun_mul
      (hasDerivAt_cpow_neg ha (-((m + 1 : ℕ) : ℂ))) using 1
    rw [ascPochhammer_ne_zero_eval_zero ℂ m.succ_ne_zero, neg_zero, zero_add, cpow_neg,
      cpow_natCast, Nat.add_sub_cancel, div_eq_mul_inv]
    ring
  have h5 := h3.fun_add (HasDerivAt.fun_sum h4)
  have h6 : a ^ (2 : ℂ) = a ^ 2 := cpow_ofNat a 2
  convert h5 using 1
  · ext z
    rw [zetaMain, add_zero]
  · simp only [neg_zero, zero_add, cpow_one, cpow_zero, h6]
    rw [stirlingMain]
    field_simp
    ring

/-- `∂_z E_M(0, a)` is `F_h(a)` minus the first terms of eq. (45), for `Re a > 0`. -/
theorem deriv_zetaRem (hh : 0 < h) (M : ℕ) (ha : 0 < a.re) :
    deriv (fun z => zetaRem h M z a) 0 = barnesF h a - stirlingMain h M a :=
  ((hasDerivAt_doubleZeta hh ha).fun_sub
    (hasDerivAt_zetaMain hh M (ne_zero_of_re_pos ha))).deriv

/-- Lemma 7.6: `a ↦ ∂_z E_M(0, a)` continues analytically from `Re a > 0` to `ℂ ∖ (-∞, 0]`, and the
continuation is `O(|a|^{-M-1})` for `|a| → ∞`, uniformly on each sector `|arg a| ≤ π - δ`. -/
theorem sector_remainder (hh : 0 < h) (M : ℕ) : ∃ ρ : ℂ → ℂ, DifferentiableOn ℂ ρ slitPlane ∧
    (∀ a : ℂ, 0 < a.re → ρ a = deriv (fun z => zetaRem h M z a) 0) ∧
    ∀ δ > 0, ∃ C R : ℝ, 0 < R ∧ ∀ a : ℂ, R ≤ ‖a‖ → |arg a| ≤ Real.pi - δ →
      ‖ρ a‖ ≤ C / ‖a‖ ^ (M + 1) := by
  refine ⟨fun a => barnesFs h a - stirlingMain h M a, fun a ha => ?_, fun a ha => ?_, fun δ hδ =>
    barnesFs_expansion hh M hδ⟩
  · have h1 : DifferentiableAt ℂ log a := differentiableAt_log ha
    have h2 : DifferentiableAt ℂ (stirlingMain h M) a := by
      have h3 : DifferentiableAt ℂ (fun a : ℂ => ∑ n ∈ Icc 1 M,
          coeffC h n * (n - 1).factorial / a ^ n) a :=
        DifferentiableAt.fun_sum fun n _ => (differentiableAt_const _).fun_div (by fun_prop)
          (pow_ne_zero n (slitPlane_ne_zero ha))
      unfold stirlingMain
      fun_prop
    exact ((differentiableAt_barnesFs hh ha).sub h2).differentiableWithinAt
  · simp only [deriv_zetaRem hh M ha, barnesFs_eq hh ha]

end GindikinRank
