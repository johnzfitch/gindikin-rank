/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3, for the measure at `s = j D`: the
integrals of symmetric polynomials against the Laguerre weight.

For `a = (r - n + 1) D > 0` let `ν` be the product of `n` gamma laws of shape `a`, and
`V(x) = ∏_{i<k} |x_i - x_k|^{2D}`. Then `∫ f V dν = (∫ V dν) E f` for symmetric `f`, where `E` is
the functional `[e^Δ f]_0` at `s = n D` (`integral_vdm_eq`). So the integral of the Jack function
`P_μ` is `π_μ(n D) ∫ V dν`.

The proof: integration by parts gives `∫ (Δ f) V dν = ∫ (N f) V dν`, where `N` is the degree
(`integral_vdm_lowOp`). The weight is first replaced by `∏ ((x_i - x_k)² + ε)^D`, which is smooth.
-/
import JackFunctions.LoweringVariables
import JackFunctions.GammaByParts
import JackFunctions.LaguerreSymmetric
import Mathlib.Topology.Algebra.MvPolynomial

namespace JackFunctions

open Finset MvPolynomial GindikinRank MeasureTheory ProbabilityTheory Filter Topology

variable {a D r ε : ℝ} {n : ℕ}

/-! ### The regularized weight -/

/-- `∏_{i<k} |x_i - x_k|^{2D}`. -/
noncomputable def vdm (D : ℝ) (x : Fin n → ℝ) : ℝ := ∏ p ∈ pairs n, |x p.1 - x p.2| ^ (2 * D)

/-- The regularized weight `∏_{i<k} ((x_i - x_k)² + ε)^D`. -/
noncomputable def regV (D ε : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ p ∈ pairs n, ((x p.1 - x p.2) ^ 2 + ε) ^ D

/-- The logarithmic derivative of the regularized weight along the coordinate `o`. -/
noncomputable def logV (D ε : ℝ) (o : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ p ∈ pairs n, 2 * D * (((if p.1 = o then 1 else 0) - (if p.2 = o then 1 else 0)) *
    (x p.1 - x p.2)) / ((x p.1 - x p.2) ^ 2 + ε)

lemma reg_pos (hε : 0 < ε) (x : Fin n → ℝ) (p : Fin n × Fin n) : 0 < (x p.1 - x p.2) ^ 2 + ε :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) hε

lemma regV_zero (D : ℝ) (x : Fin n → ℝ) : regV D 0 x = vdm D x :=
  prod_congr rfl fun p _ => by
    rw [add_zero, ← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num

lemma vdm_nonneg (D : ℝ) (x : Fin n → ℝ) : 0 ≤ vdm D x := prod_nonneg fun _ _ => by positivity

lemma measurable_regV (D ε : ℝ) : Measurable (regV D ε : (Fin n → ℝ) → ℝ) := by
  unfold regV; fun_prop

lemma measurable_vdm (D : ℝ) : Measurable (vdm D : (Fin n → ℝ) → ℝ) := by
  have h : (vdm D : (Fin n → ℝ) → ℝ) = regV D 0 := funext fun x => (regV_zero D x).symm
  rw [h]; exact measurable_regV D 0

lemma measurable_logV (D ε : ℝ) (o : Fin n) : Measurable (logV D ε o) := by
  unfold logV; fun_prop

lemma measurable_eval (P : MvPolynomial (Fin n) ℝ) : Measurable fun x => eval x P :=
  (MvPolynomial.continuous_eval P).measurable

/-- A polynomial that bounds the regularized weights with `0 ≤ ε ≤ 1`. -/
noncomputable def boundV (n : ℕ) (D : ℝ) : MvPolynomial (Fin n) ℝ :=
  ∏ p ∈ pairs n, (C 2 + (X p.1 - X p.2) ^ 2) ^ ⌈D⌉₊

lemma regV_nonneg (h0 : 0 ≤ ε) (x : Fin n → ℝ) : 0 ≤ regV D ε x :=
  prod_nonneg fun p _ => Real.rpow_nonneg (by positivity) _

lemma regV_le (hD : 0 < D) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x : Fin n → ℝ) :
    |regV D ε x| ≤ |eval x (boundV n D)| := by
  rw [abs_of_nonneg (regV_nonneg h0 x)]
  refine le_trans ?_ (le_abs_self _)
  rw [boundV, map_prod]
  refine prod_le_prod₀ (fun p _ => Real.rpow_nonneg (by positivity) _) fun p _ => ?_
  simp only [map_pow, map_add, map_sub, eval_C, eval_X]
  have h2 := sq_nonneg (x p.1 - x p.2)
  calc ((x p.1 - x p.2) ^ 2 + ε) ^ D ≤ (2 + (x p.1 - x p.2) ^ 2) ^ D :=
        Real.rpow_le_rpow (by positivity) (by linarith) hD.le
    _ ≤ (2 + (x p.1 - x p.2) ^ 2) ^ (⌈D⌉₊ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil D)
    _ = _ := Real.rpow_natCast _ _

lemma polyBd_regV (hD : 0 < D) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    PolyBd (regV D ε : (Fin n → ℝ) → ℝ) :=
  (polyBd_eval (boundV n D)).mono (regV_le hD h0 h1)

lemma polyBd_logV (hD : 0 < D) (hε : 0 < ε) (o : Fin n) : PolyBd (logV D ε o) := by
  refine PolyBd.sum _ fun p _ => ?_
  refine (polyBd_eval (C (2 * D / ε) * (X p.1 - X p.2))).mono fun x => ?_
  simp only [map_mul, map_sub, eval_C, eval_X]
  have h1 := reg_pos hε x p
  have h2 : ε ≤ (x p.1 - x p.2) ^ 2 + ε := le_add_of_nonneg_left (sq_nonneg _)
  have h3 : |((if p.1 = o then 1 else 0) - (if p.2 = o then 1 else 0) : ℝ)| ≤ 1 := by
    split_ifs <;> norm_num
  have h4 : 0 < 2 * D := by positivity
  rw [abs_div, abs_of_pos h1, abs_mul (2 * D), abs_mul (_ - _), abs_mul (2 * D / ε),
    abs_of_pos (div_pos h4 hε), abs_of_pos h4, div_mul_eq_mul_div]
  refine div_le_div₀ (by positivity) ?_ hε h2
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_of_le_one_left (abs_nonneg _) h3

lemma hasDerivAt_coord (x : Fin n → ℝ) (o i : Fin n) (t : ℝ) :
    HasDerivAt (fun t => Function.update x o t i) (if i = o then 1 else 0) t := by
  by_cases h : i = o
  · subst h
    simpa using! hasDerivAt_id t
  · simpa [Function.update_of_ne h, h] using hasDerivAt_const t (x i)

lemma hasDerivAt_regV (D : ℝ) (hε : 0 < ε) (o : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun t => regV D ε (Function.update x o t))
      (regV D ε (Function.update x o t) * logV D ε o (Function.update x o t)) t := by
  classical
  set y := Function.update x o t
  have h0 : ∀ p : Fin n × Fin n, (y p.1 - y p.2) ^ 2 + ε ≠ 0 := fun p => (reg_pos hε y p).ne'
  have h1 : ∀ p ∈ pairs n, HasDerivAt
      (fun t => ((Function.update x o t p.1 - Function.update x o t p.2) ^ 2 + ε) ^ D)
      (2 * (y p.1 - y p.2) * ((if p.1 = o then 1 else 0) - (if p.2 = o then 1 else 0)) * D *
        ((y p.1 - y p.2) ^ 2 + ε) ^ (D - 1)) t := fun p _ => by
    have h2 := ((((hasDerivAt_coord x o p.1 t).sub (hasDerivAt_coord x o p.2 t)).pow 2).add_const
      ε).rpow_const (p := D) (Or.inl (h0 p))
    refine h2.congr_deriv ?_
    change (2 : ℕ) * (y p.1 - y p.2) ^ (2 - 1) * _ * D * ((y p.1 - y p.2) ^ 2 + ε) ^ (D - 1) = _
    norm_num
  have h3 := HasDerivAt.fun_finsetProd h1
  refine h3.congr_deriv ?_
  rw [regV, logV, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← mul_prod_erase _ _ hp, Real.rpow_sub_one (h0 p), smul_eq_mul]
  have h4 := h0 p
  change (∏ q ∈ (pairs n).erase p, ((y q.1 - y q.2) ^ 2 + ε) ^ D) * _ = _
  field_simp

lemma hasDerivAt_eval (P : MvPolynomial (Fin n) ℝ) (o : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun t => eval (Function.update x o t) P)
      (eval (Function.update x o t) (pderiv o P)) t := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const t c
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, eval_X]
    refine (hP.mul (hasDerivAt_coord x o i t)).congr_deriv ?_
    rw [pderiv_mul, pderiv_X, map_add, map_mul, map_mul, eval_X, Pi.single_apply]
    split_ifs with h
    · simp
    · simp

/-! ### The identity for the regularized weight -/

lemma sum_eul_logV {F : MvPolynomial (Fin n) ℝ} (hF : F.IsSymmetric) (D ε : ℝ) (x : Fin n → ℝ) :
    ∑ o, eval x (eul o F) * logV D ε o x = 2 * D * ∑ p ∈ pairs n,
      (x p.1 - x p.2) ^ 2 / ((x p.1 - x p.2) ^ 2 + ε) * eval x (quot F p) := by
  classical
  simp only [logV, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have h1 := congrArg (eval x) (quot_spec hF p)
  simp only [map_mul, map_sub, eval_X] at h1
  have h2 : ∀ o, eval x (eul o F) * (2 * D * (((if p.1 = o then 1 else 0) -
      (if p.2 = o then 1 else 0)) * (x p.1 - x p.2)) / ((x p.1 - x p.2) ^ 2 + ε)) =
      2 * D * (x p.1 - x p.2) / ((x p.1 - x p.2) ^ 2 + ε) *
        ((if p.1 = o then eval x (eul o F) else 0) -
          (if p.2 = o then eval x (eul o F) else 0)) := fun o => by
    split_ifs <;> ring
  rw [sum_congr rfl fun o _ => h2 o, ← mul_sum, sum_sub_distrib, sum_ite_eq, sum_ite_eq,
    ite_eq_left (mem_univ _), ite_eq_left (mem_univ _), ← h1]
  ring

/-- The part of the integrand without the pair terms. -/
noncomputable def freePart (a : ℝ) (F : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ o, X o * pderiv o (pderiv o F) + a • ∑ o, pderiv o F - ∑ o, eul o F

/-- The integrand of the regularized identity. -/
noncomputable def lagInt (D ε a : ℝ) (F : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  regV D ε x * (eval x (freePart a F) + 2 * D * ∑ p ∈ pairs n,
    (x p.1 - x p.2) ^ 2 / ((x p.1 - x p.2) ^ 2 + ε) * eval x (quot F p))

lemma integral_lagInt (ha : 0 < a) (hD : 0 < D) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {F : MvPolynomial (Fin n) ℝ} (hF : F.IsSymmetric) :
    ∫ x, lagInt D ε a F x ∂(gammaPi n a) = 0 := by
  -- the terms of the integration by parts
  set G : Fin n → (Fin n → ℝ) → ℝ := fun o x => eval x (pderiv o F) * regV D ε x
  set G' : Fin n → (Fin n → ℝ) → ℝ := fun o x => eval x (pderiv o (pderiv o F)) * regV D ε x +
    eval x (pderiv o F) * (regV D ε x * logV D ε o x)
  have b1 := polyBd_regV (n := n) hD hε.le hε1
  have m1 := measurable_regV (n := n) D ε
  have hGb : ∀ o, PolyBd (G o) := fun o => (polyBd_eval _).mul b1
  have hGm : ∀ o, Measurable (G o) := fun o => (measurable_eval _).mul m1
  have hGb' : ∀ o, PolyBd (G' o) := fun o =>
    ((polyBd_eval _).mul b1).add ((polyBd_eval _).mul (b1.mul (polyBd_logV hD hε o)))
  have hGm' : ∀ o, Measurable (G' o) := fun o =>
    ((measurable_eval _).mul m1).add ((measurable_eval _).mul (m1.mul (measurable_logV D ε o)))
  have h1 : ∀ o, ∫ x, (x o * G' o x + (a - x o) * G o x) ∂(gammaPi n a) = 0 := fun o =>
    integral_byParts ha o (hGb o) (hGb' o) (hGm o) (hGm' o) fun x t =>
      (hasDerivAt_eval (pderiv o F) o x t).mul (hasDerivAt_regV D hε o x t)
  have h2 : ∀ o, Integrable (fun x => x o * G' o x + (a - x o) * G o x) (gammaPi n a) := fun o => by
    refine PolyBd.integrable ha (((polyBd_coord o).mul (hGb' o)).add (PolyBd.mul ?_ (hGb o)))
      (((measurable_pi_apply o).mul (hGm' o)).add
        ((measurable_const.sub (measurable_pi_apply o)).mul (hGm o)))
    exact (polyBd_eval (C a - X o)).mono fun x => by simp
  have h3 : ∀ x, lagInt D ε a F x =
      ∑ o, (x o * G' o x + (a - x o) * G o x) := fun x => by
    have h4 : ∀ o, x o * G' o x + (a - x o) * G o x = regV D ε x *
        (x o * eval x (pderiv o (pderiv o F)) + a * eval x (pderiv o F) - eval x (eul o F) +
          eval x (eul o F) * logV D ε o x) := fun o => by
      simp only [G, G', eul, map_mul, eval_X]; ring
    rw [lagInt, ← sum_eul_logV hF, sum_congr rfl fun o _ => h4 o, ← mul_sum, sum_add_distrib,
      sum_sub_distrib, sum_add_distrib, ← mul_sum, freePart]
    simp only [map_sub, map_add, map_sum, map_mul, eval_X, smul_eval]
  simp only [h3]
  rw [integral_finsetSum _ fun o _ => h2 o]
  exact sum_eq_zero fun o _ => h1 o

/-! ### The limit `ε → 0` -/

/-- **`∫ (Δ f) V dν = ∫ (N f) V dν`.** -/
theorem integral_vdm_lowOp (hD : 0 < D) (hr : 0 < (r - n + 1) * D) (f : SymF) :
    ∫ x, vdm D x * eval x (toVars n (lowOp D r (n * D) f)) ∂(gammaPi n ((r - n + 1) * D)) =
      ∫ x, vdm D x * eval x (toVars n (derN f)) ∂(gammaPi n ((r - n + 1) * D)) := by
  set a := (r - n + 1) * D with ha
  set F := toVars n f with hF0
  have hF : F.IsSymmetric := isSymmetric_toVars n f
  have hv : ∀ P : MvPolynomial (Fin n) ℝ, Integrable (fun x => vdm D x * eval x P)
      (gammaPi n a) := fun P => by
    have h1 : PolyBd (vdm D : (Fin n → ℝ) → ℝ) :=
      (polyBd_regV hD le_rfl zero_le_one).mono fun x => by rw [regV_zero]
    exact PolyBd.integrable hr (h1.mul (polyBd_eval P)) ((measurable_vdm D).mul (measurable_eval P))
  rw [← sub_eq_zero, ← integral_sub (hv _) (hv _)]
  -- the integrand is the limit of the regularized integrands
  have h1 : ∀ x, vdm D x * eval x (toVars n (lowOp D r (n * D) f)) -
      vdm D x * eval x (toVars n (derN f)) = vdm D x * (eval x (freePart a F) + 2 * D *
        ∑ p ∈ pairs n, eval x (quot F p)) := fun x => by
    rw [toVars_lowOp hD, ← sumE_toVars, sumE_apply, freePart, ← hF0, ← ha]
    simp only [map_sub, map_add, map_sum, smul_eval]
    ring
  simp only [h1]
  set e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have he0 : ∀ k, 0 < e k := fun k => by positivity
  have he1 : ∀ k, e k ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- the bound
  have hbd : ∀ k x, ‖lagInt D (e k) a F x‖ ≤ |eval x (boundV n D)| *
      (|eval x (freePart a F)| + 2 * D * ∑ p ∈ pairs n, |eval x (quot F p)|) := fun k x => by
    rw [Real.norm_eq_abs, lagInt, abs_mul]
    refine mul_le_mul (regV_le hD (he0 k).le (he1 k) x) ((abs_add_le _ _).trans ?_)
      (abs_nonneg _) (abs_nonneg _)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * D)]
    gcongr
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
    have h2 := reg_pos (he0 k) x p
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (abs_nonneg _)
      ((div_le_one h2).2 (le_add_of_nonneg_right (he0 k).le))
  have hbi : Integrable (fun x => |eval x (boundV n D)| *
      (|eval x (freePart a F)| + 2 * D * ∑ p ∈ pairs n, |eval x (quot F p)|)) (gammaPi n a) := by
    have h2 : ∀ P : MvPolynomial (Fin n) ℝ, PolyBd fun x => |eval x P| := fun P =>
      (polyBd_eval P).mono fun x => le_of_eq (abs_abs _)
    have h3 : ∀ P : MvPolynomial (Fin n) ℝ, Measurable fun x => |eval x P| := fun P =>
      continuous_abs.measurable.comp (measurable_eval P)
    exact PolyBd.integrable hr ((h2 _).mul ((h2 _).add ((polyBd_const _).mul
      (PolyBd.sum _ fun p _ => h2 _)))) ((h3 _).mul ((h3 _).add
        ((Finset.measurable_fun_sum _ fun p _ => h3 _).const_mul _)))
  have hmeas : ∀ k, AEStronglyMeasurable (lagInt D (e k) a F) (gammaPi n a) := fun k => by
    refine Measurable.aestronglyMeasurable ((measurable_regV D (e k)).mul ((measurable_eval _).add
      (Measurable.const_mul (Finset.measurable_fun_sum _ fun p _ => Measurable.mul ?_
        (measurable_eval _)) _)))
    have h2 : Measurable fun x : Fin n → ℝ => (x p.1 - x p.2) ^ 2 :=
      ((measurable_pi_apply p.1).sub (measurable_pi_apply p.2)).pow_const 2
    exact h2.div (h2.add_const _)
  have hlim : ∀ x, Tendsto (fun k => lagInt D (e k) a F x) atTop (𝓝 (vdm D x *
      (eval x (freePart a F) + 2 * D * ∑ p ∈ pairs n, eval x (quot F p)))) := fun x => by
    have h2 : Tendsto (fun k => regV D (e k) x) atTop (𝓝 (vdm D x)) := by
      rw [← regV_zero]
      refine tendsto_finsetProd _ fun p _ => ?_
      exact (tendsto_const_nhds.add he).rpow_const (Or.inr hD.le)
    by_cases h3 : ∀ p ∈ pairs n, x p.1 - x p.2 ≠ 0
    · refine h2.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul
        (tendsto_finsetSum _ fun p hp => ?_)))
      have h4 : (x p.1 - x p.2) ^ 2 ≠ 0 := pow_ne_zero 2 (h3 p hp)
      have h5 : Tendsto (fun k => (x p.1 - x p.2) ^ 2 / ((x p.1 - x p.2) ^ 2 + e k)) atTop
          (𝓝 ((x p.1 - x p.2) ^ 2 / ((x p.1 - x p.2) ^ 2 + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add he) (by rwa [add_zero])
      rw [add_zero, div_self h4] at h5
      simpa using h5.mul_const (eval x (quot F p))
    · -- the weight vanishes
      push Not at h3
      obtain ⟨p, hp, h4⟩ := h3
      have h5 : vdm D x = 0 := prod_eq_zero hp (by
        rw [h4, abs_zero, Real.zero_rpow (by positivity)])
      rw [h5, zero_mul]
      rw [h5] at h2
      set B := |eval x (freePart a F)| + 2 * D * ∑ p ∈ pairs n, |eval x (quot F p)|
      refine squeeze_zero_norm (a := fun k => |regV D (e k) x| * B) (fun k => ?_)
        (by simpa using h2.abs.mul_const B)
      rw [Real.norm_eq_abs, lagInt, abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * D)]
      simp only [B]
      gcongr
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
      have h2 := reg_pos (he0 k) x p
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        ((div_le_one h2).2 (le_add_of_nonneg_right (he0 k).le))
  have h6 := tendsto_integral_of_dominated_convergence _ hmeas hbi
    (fun k => .of_forall (hbd k)) (.of_forall hlim)
  simp only [integral_lagInt hr hD (he0 _) (he1 _) hF] at h6
  exact tendsto_nhds_unique h6 tendsto_const_nhds

/-! ### The integrals of the symmetric functions -/

lemma lowOp_mem (hD : 0 < D) (r s : ℝ) {m : ℕ} {f : SymF} (hf : f ∈ symDeg (m + 1)) :
    lowOp D r s f ∈ symDeg m := by
  refine mem_symDeg_of_derN ?_
  have h1 := LinearMap.congr_fun (lowOp_comm_derN hD r s) f
  have h2 : lowOp D r s (derN f) - derN (lowOp D r s f) = lowOp D r s f := h1
  rw [derN_of_mem hf, map_smul] at h2
  rw [← sub_eq_iff_eq_add'.2 (sub_eq_iff_eq_add.1 h2)]
  push_cast
  module

lemma lowPow_mem (hD : 0 < D) (r s : ℝ) (k : ℕ) : ∀ {m : ℕ} {f : SymF}, f ∈ symDeg (m + k) →
    lowPow D r s k f ∈ symDeg m := by
  have h : ∀ {m : ℕ} {f : SymF}, f ∈ symDeg (m + k) → (lowOp D r s ^ k) f ∈ symDeg m := by
    induction k with
    | zero => intro m f hf; simpa using hf
    | succ k ih =>
      intro m f hf
      rw [pow_succ', Module.End.mul_apply]
      exact lowOp_mem hD r s (ih (by rwa [add_assoc, add_comm 1 k]))
  intro m f hf
  rw [lowPow, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (h hf)

lemma constantCoeff_eq_zero {m : ℕ} (hm : m ≠ 0) {f : SymF} (hf : f ∈ symDeg m) :
    constantCoeff f = 0 := by
  by_contra h
  exact hm (by simpa using (hf h).symm)

/-- On functions of degree `m` the functional is `[Δ^m f]_0 / m!`. -/
lemma lagE_of_mem (hD : 0 < D) (r s : ℝ) {m : ℕ} {f : SymF} (hf : f ∈ symDeg m) :
    lagE hD r s f = constantCoeff (lowPow D r s m f) := by
  have h0 : ∀ k, m + 1 ≤ k → lowPow D r s k f = 0 := fun k hk => by
    rw [lowPow, LinearMap.smul_apply, lowOp_pow_eq_zero hD r s hf hk, smul_zero]
  rw [lagE_eq, pivForm_one, expLow_eq h0, map_sum,
    sum_eq_single_of_mem m (mem_range.2 (Nat.lt_succ_self m)) fun k hk hne => ?_]
  · simp
  · have h1 := mem_range.1 hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (lt_of_le_of_ne (Nat.lt_succ_iff.1 h1) hne)
    rw [one_pow, one_smul]
    exact constantCoeff_eq_zero (Nat.succ_ne_zero d)
      (lowPow_mem hD r s k (m := d + 1) (by rwa [show d + 1 + k = k + d + 1 by omega]))

/-- `E(Δ f) = E(N f)`. -/
lemma lagE_lowOp (hD : 0 < D) (r s : ℝ) {m : ℕ} {f : SymF} (hf : f ∈ symDeg (m + 1)) :
    lagE hD r s (lowOp D r s f) = ((m : ℝ) + 1) * lagE hD r s f := by
  rw [lagE_of_mem hD r s (lowOp_mem hD r s hf), lagE_of_mem hD r s hf, lowPow, lowPow,
    LinearMap.smul_apply, LinearMap.smul_apply, pow_succ, Module.End.mul_apply,
    constantCoeff_smul, constantCoeff_smul, Nat.factorial_succ, smul_eq_mul, smul_eq_mul]
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Two functionals with `E(Δ f) = E(N f)` and the same value at `1` are equal. -/
lemma functional_eq (hD : 0 < D) (r s : ℝ) {I : SymF →ₗ[ℝ] ℝ}
    (h : ∀ f, I (lowOp D r s f) = I (derN f)) (f : SymF) : I f = I 1 * lagE hD r s f := by
  have hα : 0 < 1 / D := one_div_pos.2 hD
  have h1 : ∀ (m : ℕ) (f : SymF), f ∈ symDeg m → I f = I 1 * lagE hD r s f := by
    intro m
    induction m with
    | zero =>
      intro f hf
      have h2 := eq_sum_jackCoef hα hf
      have h3 : ∀ μ ∈ diagN 0, jackFun (1 / D) μ = 1 := fun μ hμ => by
        obtain rfl : μ = ⊥ := YoungDiagram.ext (card_eq_zero.1 (mem_diagN.1 hμ))
        exact jackFun_bot hα
      rw [sum_congr rfl fun μ hμ => by rw [h3 μ hμ], ← sum_smul] at h2
      have h4 : lagE hD r s 1 = 1 := by
        rw [lagE_of_mem hD r s (m := 0) (by simpa using X_zero_pow_mem 0)]
        simp [lowPow]
      rw [h2, map_smul, map_smul, h4, smul_eq_mul, smul_eq_mul]
      ring
    | succ m ih =>
      intro f hf
      have h2 := h f
      rw [ih _ (lowOp_mem hD r s hf), lagE_lowOp hD r s hf, derN_of_mem hf, map_smul,
        smul_eq_mul] at h2
      have h3 : (m : ℝ) + 1 ≠ 0 := by positivity
      refine mul_left_cancel₀ h3 ?_
      push_cast at h2
      linear_combination -h2
  have h2 : I = I 1 • lagE hD r s := ext_jackFun hα fun μ => by
    rw [h1 _ _ (jackFun_mem hα μ), LinearMap.smul_apply, smul_eq_mul]
  exact LinearMap.congr_fun h2 f

lemma integrable_vdm_mul (ha : 0 < a) (hD : 0 < D) (P : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x => vdm D x * eval x P) (gammaPi n a) := by
  have h1 : PolyBd (vdm D : (Fin n → ℝ) → ℝ) :=
    (polyBd_regV hD le_rfl zero_le_one).mono fun x => by rw [regV_zero]
  exact PolyBd.integrable ha (h1.mul (polyBd_eval P)) ((measurable_vdm D).mul (measurable_eval P))

/-- **The integrals of symmetric functions against the Laguerre weight.** -/
theorem integral_vdm_eq (hD : 0 < D) (hr : 0 < (r - n + 1) * D) (f : SymF) :
    ∫ x, vdm D x * eval x (toVars n f) ∂(gammaPi n ((r - n + 1) * D)) =
      (∫ x, vdm D x ∂(gammaPi n ((r - n + 1) * D))) * lagE hD r (n * D) f := by
  let I : SymF →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, vdm D x * eval x (toVars n f) ∂(gammaPi n ((r - n + 1) * D))
      map_add' := fun f g => by
        simp only [map_add, mul_add]
        exact integral_add (integrable_vdm_mul hr hD _) (integrable_vdm_mul hr hD _)
      map_smul' := fun c f => by
        simp only [map_smul, smul_eval, RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x => by ring) }
  have h1 : I 1 = ∫ x, vdm D x ∂(gammaPi n ((r - n + 1) * D)) := by
    change ∫ x, vdm D x * eval x (toVars n 1) ∂(gammaPi n ((r - n + 1) * D)) = _
    simp
  rw [← h1]
  exact functional_eq hD r (n * D) (I := I) (fun f => integral_vdm_lowOp hD hr f) f

/-- `∫ V dν > 0`. -/
lemma integral_vdm_pos (ha : 0 < a) (hD : 0 < D) :
    0 < ∫ x : Fin n → ℝ, vdm D x ∂(gammaPi n a) := by
  have := (hasMoments_gamma ha).prob
  have hi : Integrable (vdm D : (Fin n → ℝ) → ℝ) (gammaPi n a) := by
    simpa using integrable_vdm_mul (n := n) ha hD 1
  rw [integral_pos_iff_support_of_nonneg (vdm_nonneg D) hi]
  -- a box on which the coordinates are different
  set s : Fin n → Set ℝ := fun i => Set.Ioo ((i : ℕ) : ℝ) ((i : ℕ) + 1)
  have h1 : Set.univ.pi s ⊆ Function.support (vdm D) := fun x hx => by
    refine (prod_pos fun p hp => Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 ?_)) _).ne'
    have h2 := (hx p.1 (Set.mem_univ _)).2
    have h3 := (hx p.2 (Set.mem_univ _)).1
    have h4 : ((p.1 : ℕ) : ℝ) + 1 ≤ (p.2 : ℕ) := by exact_mod_cast (mem_filter.1 hp).2
    exact (h2.trans_le (h4.trans h3.le)).ne
  refine lt_of_lt_of_le ?_ (measure_mono h1)
  rw [Measure.pi_pi]
  refine CanonicallyOrderedAdd.prod_pos.2 fun i _ => pos_iff_ne_zero.2 fun h2 => ?_
  have h0 : Set.Ioo ((i : ℕ) : ℝ) ((i : ℕ) + 1) ∩ Set.Ioi 0 =
      Set.Ioo ((i : ℕ) : ℝ) ((i : ℕ) + 1) :=
    Set.inter_eq_left.2 fun x hx => lt_of_le_of_lt (Nat.cast_nonneg _) hx.1
  rw [gammaMeasure_eq, withDensity_apply _ measurableSet_Ioo,
    lintegral_eq_zero_iff (measurable_gammaDensity a), Measure.restrict_restrict measurableSet_Ioo,
    h0,
    Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at h2
  have h3 : volume (s i) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h2)
    intro x hx h4
    have h5 := h4 hx
    have hx0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg _) hx.1
    have := Real.Gamma_pos_of_pos ha
    rw [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h5
    exact absurd h5 (not_le.2 (by positivity))
  simp [s] at h3

end JackFunctions
