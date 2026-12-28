/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3: the Calogero--Sutherland operator
is symmetric for the torus scalar product of the Jack polynomials.

The Jack polynomials of the paper are orthogonal for
`⟨P, Q⟩ = ∫_{T^n} P(z) conj(Q(z)) ∏_{p<q} |z_p - z_q|^{2D} dz`. This file proves the Dirichlet
identity `⟨H P, Q⟩ = ∑_o ⟨x_o ∂_o P, x_o ∂_o Q⟩` for a symmetric polynomial `P` and
`H = ∑_o (x_o ∂_o)² + D ∑_{p≠q} Q_{pq} x_p ∂_p` (`torusForm_csOp`), for every real `D > 0`. Hence
`H` is symmetric on symmetric polynomials (`torusForm_csOp_symm`).

The proof integrates by parts on the torus. The weight is replaced by
`∏_{p<q} (|z_p - z_q|² + ε)^D`, which is smooth, and `ε` tends to `0` by dominated convergence.
The integral of a derivative along a coordinate is zero by the invariance of the Haar measure,
Fubini's theorem and the fundamental theorem of calculus (`integral_deriv_eq_zero`).
-/
import GindikinRank.TorusForm
import JackFunctions.MarkedVariable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

namespace JackFunctions

open Finset MeasureTheory MvPolynomial GindikinRank

variable {n : ℕ}

/-! ### The integral of a derivative along a coordinate -/

/-- The point of the torus with the coordinate `o` moved by `t`. -/
noncomputable def shift (o : Fin n) (θ : Fin n → UnitAddCircle) (t : ℝ) : Fin n → UnitAddCircle :=
  θ + Pi.single o (t : UnitAddCircle)

lemma shift_add (o : Fin n) (θ : Fin n → UnitAddCircle) (t h : ℝ) :
    shift o θ (t + h) = shift o (shift o θ t) h := by
  rw [shift, shift, shift, add_assoc, ← Pi.single_add, AddCircle.coe_add]

lemma shift_one (o : Fin n) (θ : Fin n → UnitAddCircle) : shift o θ 1 = shift o θ 0 := by
  rw [shift, shift, AddCircle.coe_period, QuotientAddGroup.mk_zero]

lemma continuous_shift (o : Fin n) :
    Continuous fun p : ℝ × (Fin n → UnitAddCircle) => shift o p.2 p.1 :=
  continuous_snd.add ((continuous_single o).comp ((AddCircle.continuous_mk' 1).comp continuous_fst))

/-- Integration by parts on the torus: the integral of a derivative along a coordinate is zero. -/
lemma integral_deriv_eq_zero (o : Fin n) {F G : (Fin n → UnitAddCircle) → ℂ} (hG : Continuous G)
    (h : ∀ θ, HasDerivAt (fun t : ℝ => F (shift o θ t)) (G θ) 0) :
    ∫ θ, G θ ∂haarT n = 0 := by
  have h1 : ∀ θ (t : ℝ), HasDerivAt (fun t : ℝ => F (shift o θ t)) (G (shift o θ t)) t :=
    fun θ t => by
      have h2 : HasDerivAt (fun x : ℝ => F (shift o (shift o θ t) x)) (G (shift o θ t))
          (t + -t) := by rw [add_neg_cancel]; exact h (shift o θ t)
      refine (h2.comp_add_const t (-t)).congr_of_eventuallyEq (.of_forall fun x => ?_)
      simp only [← shift_add]
      rw [show t + (x + -t) = x by ring]
  have hc : ∀ θ, Continuous fun t : ℝ => G (shift o θ t) := fun θ =>
    hG.comp ((continuous_shift o).comp (Continuous.prodMk_left θ))
  have h2 : ∀ θ, ∫ t in (0 : ℝ)..1, G (shift o θ t) = 0 := fun θ => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 θ t)
      ((hc θ).intervalIntegrable _ _), shift_one, sub_self]
  have h0 : (haarT n).IsAddHaarMeasure := by unfold haarT; infer_instance
  have h3 : ∀ t : ℝ, ∫ θ, G (shift o θ t) ∂haarT n = ∫ θ, G θ ∂haarT n := fun t => by
    have h5 : ∀ θ, shift o θ t = Pi.single o (t : UnitAddCircle) + θ := fun θ => add_comm _ _
    simp only [h5]
    exact integral_add_left_eq_self G _
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  have h4 : Integrable (Function.uncurry fun (t : ℝ) (θ : Fin n → UnitAddCircle) =>
      G (shift o θ t)) ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (haarT n)) := by
    exact Integrable.mono' (integrable_const C)
      (hG.comp (continuous_shift o)).aestronglyMeasurable
      (.of_forall fun p => hC _ (Set.mem_univ _))
  calc ∫ θ, G θ ∂haarT n = ∫ t in (0 : ℝ)..1, ∫ θ, G (shift o θ t) ∂haarT n := by
        simp [h3]
    _ = ∫ θ, (∫ t in (0 : ℝ)..1, G (shift o θ t)) ∂haarT n := by
        simp only [intervalIntegral.integral_of_le zero_le_one]
        exact integral_integral_swap h4
    _ = 0 := by simp [h2]

/-! ### Derivatives along a coordinate -/

open Real in
lemma torusPt_shift (o : Fin n) (θ : Fin n → UnitAddCircle) (t : ℝ) (j : Fin n) :
    torusPt (shift o θ t) j =
      torusPt θ j * if j = o then Complex.exp (2 * π * t * Complex.I) else 1 := by
  rw [torusPt, torusPt, shift, Pi.add_apply, AddCircle.toCircle_add, Circle.coe_mul]
  split_ifs with h
  · subst h
    rw [Pi.single_eq_same, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    push_cast
    ring_nf
  · rw [Pi.single_eq_of_ne h, AddCircle.toCircle_zero]
    simp

lemma shift_zero (o : Fin n) (θ : Fin n → UnitAddCircle) : shift o θ 0 = θ := by
  rw [shift, QuotientAddGroup.mk_zero, Pi.single_zero, add_zero]

open Real in
lemma hasDerivAt_torusPt_shift (o : Fin n) (θ : Fin n → UnitAddCircle) (j : Fin n) :
    HasDerivAt (fun t : ℝ => torusPt (shift o θ t) j)
      (torusPt θ j * if j = o then 2 * π * Complex.I else 0) 0 := by
  simp only [torusPt_shift]
  split_ifs with h
  · have h1 : HasDerivAt (fun t : ℝ => (2 * π * t * Complex.I : ℂ)) (2 * π * Complex.I) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (2 * π : ℂ)).mul_const Complex.I
    have h2 := h1.cexp
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at h2
    exact h2.const_mul _
  · simpa using hasDerivAt_const (0 : ℝ) (torusPt θ j)

open Real in
/-- The derivative of a polynomial on the torus along the coordinate `o` is `2πi x_o ∂/∂x_o`. -/
lemma hasDerivAt_aeval_shift (o : Fin n) (θ : Fin n → UnitAddCircle)
    (A : MvPolynomial (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => aeval (torusPt (shift o θ t)) A)
      (2 * π * Complex.I * aeval (torusPt θ) (X o * pderiv o A)) 0 := by
  classical
  induction A using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℝ) (algebraMap ℝ ℂ a)
  | add p q hp hq =>
    simp only [map_add, mul_add]
    exact hp.add hq
  | mul_X p j hp =>
    have h1 := hp.mul (hasDerivAt_torusPt_shift o θ j)
    simp only [shift_zero] at h1
    simp only [map_mul, aeval_X]
    convert h1 using 1
    rw [pderiv_mul, pderiv_X, map_mul, map_add, map_mul, map_mul, aeval_X, aeval_X, Pi.single_apply]
    split_ifs with h2
    · subst h2; simp; ring
    · simp; ring

/-! ### The regularized weight -/

/-- `|z_p - z_q|²` on the torus. -/
noncomputable def rho (θ : Fin n → UnitAddCircle) (x : Fin n × Fin n) : ℝ :=
  ‖torusPt θ x.1 - torusPt θ x.2‖ ^ 2

open Real in
/-- `4π Im(z_p conj(z_q))`, the derivative of `|z_p - z_q|²` along the coordinate `p`. -/
noncomputable def drho (θ : Fin n → UnitAddCircle) (x : Fin n × Fin n) : ℝ :=
  4 * π * (torusPt θ x.1 * starRingEnd ℂ (torusPt θ x.2)).im

lemma hasDerivAt_rho_shift (o : Fin n) (θ : Fin n → UnitAddCircle) (x : Fin n × Fin n) :
    HasDerivAt (fun t : ℝ => rho (shift o θ t) x)
      (((if x.1 = o then 1 else 0) - (if x.2 = o then 1 else 0)) * drho θ x) 0 := by
  have h1 := ((hasDerivAt_torusPt_shift o θ x.1).sub (hasDerivAt_torusPt_shift o θ x.2)).norm_sq
  simp only [Pi.sub_apply, shift_zero] at h1
  have h4 : ((if x.1 = o then 1 else 0) - if x.2 = o then 1 else 0) * drho θ x =
      2 * inner ℝ (torusPt θ x.1 - torusPt θ x.2)
        ((torusPt θ x.1 * if x.1 = o then 2 * (Real.pi : ℂ) * Complex.I else 0) -
          torusPt θ x.2 * if x.2 = o then 2 * (Real.pi : ℂ) * Complex.I else 0) := by
    rw [drho, Complex.inner]
    split_ifs <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
        Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, Complex.zero_im, map_sub] <;>
      ring
  rw [h4]
  exact h1

lemma rho_nonneg (θ : Fin n → UnitAddCircle) (x : Fin n × Fin n) : 0 ≤ rho θ x := sq_nonneg _

lemma continuous_rho (x : Fin n × Fin n) : Continuous fun θ : Fin n → UnitAddCircle => rho θ x :=
  ((continuous_torusPt x.1).sub (continuous_torusPt x.2)).norm.pow 2

lemma continuous_drho (x : Fin n × Fin n) :
    Continuous fun θ : Fin n → UnitAddCircle => drho θ x :=
  continuous_const.mul (Complex.continuous_im.comp ((continuous_torusPt x.1).mul
    (Complex.continuous_conj.comp (continuous_torusPt x.2))))

/-- The regularized weight `∏_{p<q} (|z_p - z_q|² + ε)^D`. -/
noncomputable def regWeight (D ε : ℝ) (θ : Fin n → UnitAddCircle) : ℝ :=
  ∏ x ∈ pairs n, (rho θ x + ε) ^ D

/-- The logarithmic derivative of the regularized weight along the coordinate `o`. -/
noncomputable def logd (D ε : ℝ) (o : Fin n) (θ : Fin n → UnitAddCircle) : ℝ :=
  ∑ x ∈ pairs n,
    D * (((if x.1 = o then 1 else 0) - (if x.2 = o then 1 else 0)) * drho θ x) / (rho θ x + ε)

lemma continuous_regWeight (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous fun θ : Fin n → UnitAddCircle => regWeight D ε θ :=
  continuous_finsetProd _ fun x _ => ((continuous_rho x).add continuous_const).rpow_const
    fun θ => Or.inl (add_pos_of_nonneg_of_pos (rho_nonneg θ x) hε).ne'

lemma continuous_logd (D : ℝ) {ε : ℝ} (hε : 0 < ε) (o : Fin n) :
    Continuous fun θ : Fin n → UnitAddCircle => logd D ε o θ :=
  continuous_finsetSum _ fun x _ => (continuous_const.mul (continuous_const.mul
    (continuous_drho x))).div ((continuous_rho x).add continuous_const)
      fun θ => (add_pos_of_nonneg_of_pos (rho_nonneg θ x) hε).ne'

lemma hasDerivAt_regWeight_shift (D : ℝ) {ε : ℝ} (hε : 0 < ε) (o : Fin n)
    (θ : Fin n → UnitAddCircle) :
    HasDerivAt (fun t : ℝ => regWeight D ε (shift o θ t)) (regWeight D ε θ * logd D ε o θ) 0 := by
  classical
  have h0 : ∀ x, rho θ x + ε ≠ 0 := fun x => (add_pos_of_nonneg_of_pos (rho_nonneg θ x) hε).ne'
  have h1 : ∀ x ∈ pairs n, HasDerivAt (fun t : ℝ => (rho (shift o θ t) x + ε) ^ D)
      (((if x.1 = o then 1 else 0) - (if x.2 = o then 1 else 0)) * drho θ x * D *
        (rho θ x + ε) ^ (D - 1)) 0 := fun x _ => by
    have h2 := ((hasDerivAt_rho_shift o θ x).add_const ε).rpow_const (p := D)
      (Or.inl (by rw [shift_zero]; exact h0 x))
    rwa [shift_zero] at h2
  have h3 := HasDerivAt.fun_finsetProd h1
  simp only [shift_zero] at h3
  have h4 : regWeight D ε θ * logd D ε o θ = ∑ x ∈ pairs n,
      (∏ j ∈ (pairs n).erase x, (rho θ j + ε) ^ D) •
        (((if x.1 = o then 1 else 0) - (if x.2 = o then 1 else 0)) * drho θ x * D *
          (rho θ x + ε) ^ (D - 1)) := by
    rw [regWeight, logd, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [← mul_prod_erase _ _ hx, Real.rpow_sub_one (h0 x), smul_eq_mul]
    field_simp
  rw [h4]
  exact h3

/-! ### Integration by parts for the regularized weight -/

/-- `x_o ∂/∂x_o`. -/
noncomputable def eul (o : Fin n) (P : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  X o * pderiv o P

open Real in
/-- The derivative of `w_ε A conj(B)` along the coordinate `o`. -/
noncomputable def formDeriv (D ε : ℝ) (o : Fin n) (A B : MvPolynomial (Fin n) ℝ)
    (θ : Fin n → UnitAddCircle) : ℂ :=
  (((regWeight D ε θ * logd D ε o θ : ℝ) : ℂ) * aeval (torusPt θ) A +
      (regWeight D ε θ : ℂ) * (2 * π * Complex.I * aeval (torusPt θ) (eul o A))) *
        star (aeval (torusPt θ) B) +
    (regWeight D ε θ : ℂ) * aeval (torusPt θ) A *
      star (2 * π * Complex.I * aeval (torusPt θ) (eul o B))

lemma continuous_formDeriv (D : ℝ) {ε : ℝ} (hε : 0 < ε) (o : Fin n)
    (A B : MvPolynomial (Fin n) ℝ) : Continuous (formDeriv D ε o A B) := by
  have hw : Continuous fun θ : Fin n → UnitAddCircle => (regWeight D ε θ : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_regWeight D hε)
  have hl : Continuous fun θ : Fin n → UnitAddCircle =>
      ((regWeight D ε θ * logd D ε o θ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_regWeight D hε).mul (continuous_logd D hε o))
  exact (((hl.mul (continuous_aeval_torusPt A)).add (hw.mul (continuous_const.mul
    (continuous_aeval_torusPt _)))).mul (continuous_star.comp (continuous_aeval_torusPt B))).add
      ((hw.mul (continuous_aeval_torusPt A)).mul (continuous_star.comp (continuous_const.mul
        (continuous_aeval_torusPt _))))

lemma integral_formDeriv (D : ℝ) {ε : ℝ} (hε : 0 < ε) (o : Fin n)
    (A B : MvPolynomial (Fin n) ℝ) : ∫ θ, formDeriv D ε o A B θ ∂haarT n = 0 := by
  refine integral_deriv_eq_zero o (F := fun θ => (regWeight D ε θ : ℂ) * aeval (torusPt θ) A *
    star (aeval (torusPt θ) B)) (continuous_formDeriv D hε o A B) fun θ => ?_
  have h1 := (hasDerivAt_regWeight_shift D hε o θ).ofReal_comp
  have h2 := hasDerivAt_aeval_shift o θ A
  have h3 := (hasDerivAt_aeval_shift o θ B).star
  have h4 := (h1.mul h2).mul h3
  simp only [Pi.mul_apply, shift_zero] at h4
  exact h4

/-! ### The exchange operators on the torus -/

/-- `Q_{pq} x_p ∂/∂x_p + Q_{qp} x_q ∂/∂x_q` for a pair `p < q`. -/
noncomputable def pairOp (P : MvPolynomial (Fin n) ℝ) (x : Fin n × Fin n) :
    MvPolynomial (Fin n) ℝ :=
  exch x.1 x.2 (eul x.1 P) + exch x.2 x.1 (eul x.2 P)

lemma rename_eul {P : MvPolynomial (Fin n) ℝ} (hP : P.IsSymmetric) (σ : Equiv.Perm (Fin n))
    (o : Fin n) : rename σ (eul o P) = eul (σ o) P := by
  rw [eul, map_mul, rename_X, ← pderiv_rename σ.injective, hP σ, eul]

open Real in
lemma drho_eq (θ : Fin n → UnitAddCircle) (x : Fin n × Fin n) : (drho θ x : ℂ) =
    2 * π * Complex.I * (starRingEnd ℂ (torusPt θ x.1) * torusPt θ x.2 -
      torusPt θ x.1 * starRingEnd ℂ (torusPt θ x.2)) := by
  apply Complex.ext
  · simp [drho, Complex.mul_re, Complex.mul_im]
    ring
  · simp [drho, Complex.mul_re, Complex.mul_im]

lemma rho_eq (θ : Fin n → UnitAddCircle) (x : Fin n × Fin n) : (rho θ x : ℂ) =
    (torusPt θ x.1 - torusPt θ x.2) *
      (starRingEnd ℂ (torusPt θ x.1) - starRingEnd ℂ (torusPt θ x.2)) := by
  rw [rho, ← map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma torusPt_mul_conj (θ : Fin n → UnitAddCircle) (i : Fin n) :
    torusPt θ i * starRingEnd ℂ (torusPt θ i) = 1 := by
  rw [Complex.mul_conj, torusPt, Circle.normSq_coe, Complex.ofReal_one]

open Real in
/-- The derivative of the weight pairs with the difference of the Euler derivatives to the
exchange operators. -/
lemma drho_mul_sub {P : MvPolynomial (Fin n) ℝ} (hP : P.IsSymmetric) (θ : Fin n → UnitAddCircle)
    {x : Fin n × Fin n} (hx : x.1 ≠ x.2) :
    (drho θ x : ℂ) * (aeval (torusPt θ) (eul x.1 P) - aeval (torusPt θ) (eul x.2 P)) =
      2 * π * Complex.I * (rho θ x * aeval (torusPt θ) (pairOp P x)) := by
  have h1 := congrArg (aeval (torusPt θ)) (exch_spec hx (eul x.1 P))
  have h2 := congrArg (aeval (torusPt θ)) (exch_spec hx.symm (eul x.2 P))
  rw [rename_eul hP, Equiv.swap_apply_left] at h1
  rw [rename_eul hP, Equiv.swap_apply_left] at h2
  simp only [map_mul, map_sub, aeval_X] at h1 h2
  have h3 := torusPt_mul_conj θ x.1
  have h4 := torusPt_mul_conj θ x.2
  rw [drho_eq, rho_eq, pairOp, map_add]
  generalize aeval (torusPt θ) (eul x.1 P) = a at h1 h2 ⊢
  generalize aeval (torusPt θ) (eul x.2 P) = b at h1 h2 ⊢
  generalize aeval (torusPt θ) (exch x.1 x.2 (eul x.1 P)) = e at h1 ⊢
  generalize aeval (torusPt θ) (exch x.2 x.1 (eul x.2 P)) = e' at h2 ⊢
  generalize starRingEnd ℂ (torusPt θ x.1) = c₁ at h3 ⊢
  generalize starRingEnd ℂ (torusPt θ x.2) = c₂ at h4 ⊢
  generalize torusPt θ x.1 = z₁ at h1 h2 h3 ⊢
  generalize torusPt θ x.2 = z₂ at h1 h2 h4 ⊢
  by_cases h : z₁ = z₂
  · subst h
    have h5 : c₁ = c₂ := by
      have : z₁ * (c₁ - c₂) = 0 := by linear_combination h3 - h4
      rcases mul_eq_zero.1 this with h6 | h6
      · rw [h6, zero_mul] at h3; exact absurd h3 zero_ne_one
      · exact sub_eq_zero.1 h6
    subst h5
    ring
  · refine mul_left_cancel₀ (sub_ne_zero.2 h) ?_
    linear_combination (-(2 * π * Complex.I * ((z₁ - z₂) * (c₁ - c₂)))) * h1 +
      (2 * π * Complex.I * ((z₁ - z₂) * (c₁ - c₂))) * h2 -
      (2 * π * Complex.I * (a - b) * (z₁ - z₂)) * h3 +
      (2 * π * Complex.I * (a - b) * (z₁ - z₂)) * h4

open Real in
lemma sum_logd_mul {P : MvPolynomial (Fin n) ℝ} (hP : P.IsSymmetric) (D ε : ℝ)
    (θ : Fin n → UnitAddCircle) :
    ∑ o, ((logd D ε o θ : ℝ) : ℂ) * aeval (torusPt θ) (eul o P) =
      2 * π * Complex.I * ∑ x ∈ pairs n, ((D * (rho θ x / (rho θ x + ε)) : ℝ) : ℂ) *
        aeval (torusPt θ) (pairOp P x) := by
  classical
  simp only [logd, Complex.ofReal_sum, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have h1 := drho_mul_sub hP θ (mem_filter.1 hx).2.ne
  have h2 : ∀ o : Fin n, ((D * (((if x.1 = o then 1 else 0) - (if x.2 = o then 1 else 0)) *
      drho θ x) / (rho θ x + ε) : ℝ) : ℂ) * aeval (torusPt θ) (eul o P) =
      ((D : ℂ) * drho θ x / (rho θ x + ε)) *
        ((if x.1 = o then aeval (torusPt θ) (eul o P) else 0) -
          (if x.2 = o then aeval (torusPt θ) (eul o P) else 0)) := fun o => by
    split_ifs <;> push_cast <;> ring
  rw [sum_congr rfl fun o _ => h2 o, ← mul_sum, sum_sub_distrib, sum_ite_eq, sum_ite_eq,
    ite_eq_left (mem_univ _), ite_eq_left (mem_univ _), mul_div_assoc, mul_assoc,
    div_mul_eq_mul_div, h1]
  push_cast
  ring

/-- The first test function of the regularized identity. -/
noncomputable def cPair (D : ℝ) (P Q : MvPolynomial (Fin n) ℝ) (x : Fin n × Fin n)
    (θ : Fin n → UnitAddCircle) : ℂ :=
  (D : ℂ) * aeval (torusPt θ) (pairOp P x) * star (aeval (torusPt θ) Q)

/-- The second test function of the regularized identity. -/
noncomputable def cDiag (P Q : MvPolynomial (Fin n) ℝ) (θ : Fin n → UnitAddCircle) : ℂ :=
  ∑ o, (aeval (torusPt θ) (eul o (eul o P)) * star (aeval (torusPt θ) Q) -
    aeval (torusPt θ) (eul o P) * star (aeval (torusPt θ) (eul o Q)))

/-- The integrand of the regularized identity. -/
noncomputable def regInt (D ε : ℝ) (P Q : MvPolynomial (Fin n) ℝ)
    (θ : Fin n → UnitAddCircle) : ℂ :=
  ∑ x ∈ pairs n, ((regWeight D ε θ * (rho θ x / (rho θ x + ε)) : ℝ) : ℂ) * cPair D P Q x θ +
    (regWeight D ε θ : ℂ) * cDiag P Q θ

open Real in
lemma sum_formDeriv {P : MvPolynomial (Fin n) ℝ} (hP : P.IsSymmetric)
    (Q : MvPolynomial (Fin n) ℝ) (D ε : ℝ) (θ : Fin n → UnitAddCircle) :
    ∑ o, formDeriv D ε o (eul o P) Q θ = 2 * π * Complex.I * regInt D ε P Q θ := by
  have hs : ∀ b : ℂ, star (2 * (π : ℂ) * Complex.I * b) = -(2 * π * Complex.I) * star b :=
    fun b => by
      simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      ring
  have e1 : ∀ o, formDeriv D ε o (eul o P) Q θ =
      (regWeight D ε θ : ℂ) * star (aeval (torusPt θ) Q) *
        (((logd D ε o θ : ℝ) : ℂ) * aeval (torusPt θ) (eul o P)) +
      2 * π * Complex.I * (regWeight D ε θ : ℂ) *
        (aeval (torusPt θ) (eul o (eul o P)) * star (aeval (torusPt θ) Q) -
          aeval (torusPt θ) (eul o P) * star (aeval (torusPt θ) (eul o Q))) := fun o => by
    simp only [formDeriv, hs]
    push_cast
    ring
  have e2 : ∑ x ∈ pairs n, ((regWeight D ε θ * (rho θ x / (rho θ x + ε)) : ℝ) : ℂ) *
      cPair D P Q x θ = (regWeight D ε θ : ℂ) * star (aeval (torusPt θ) Q) *
        ∑ x ∈ pairs n, ((D * (rho θ x / (rho θ x + ε)) : ℝ) : ℂ) *
          aeval (torusPt θ) (pairOp P x) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [cPair]
    push_cast
    ring
  rw [sum_congr rfl fun o _ => e1 o, sum_add_distrib, ← mul_sum, ← mul_sum, sum_logd_mul hP,
    regInt, e2, cDiag]
  ring

lemma integral_regInt {P : MvPolynomial (Fin n) ℝ} (hP : P.IsSymmetric)
    (Q : MvPolynomial (Fin n) ℝ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ θ, regInt D ε P Q θ ∂haarT n = 0 := by
  have h1 : ∫ θ, ∑ o, formDeriv D ε o (eul o P) Q θ ∂haarT n = 0 := by
    rw [integral_finsetSum _ fun o _ => integrable_of_continuous
      (continuous_formDeriv D hε o _ _)]
    exact sum_eq_zero fun o _ => integral_formDeriv D hε o _ _
  simp only [sum_formDeriv hP] at h1
  rw [integral_const_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by simp [Real.pi_ne_zero])

/-! ### The limit `ε → 0` -/

open Filter Topology

variable {D : ℝ}

lemma torusWeight_eq (D : ℝ) (θ : Fin n → UnitAddCircle) :
    torusWeight D θ = ∏ x ∈ pairs n, rho θ x ^ D := by
  refine prod_congr rfl fun x _ => ?_
  rw [rho, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

lemma rho_le (θ : Fin n → UnitAddCircle) (x : Fin n × Fin n) : rho θ x ≤ 4 := by
  have h1 : ‖torusPt θ x.1 - torusPt θ x.2‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_torusPt, norm_torusPt]; norm_num)
  rw [rho]
  nlinarith [norm_nonneg (torusPt θ x.1 - torusPt θ x.2)]

lemma regWeight_nonneg (D : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (θ : Fin n → UnitAddCircle) :
    0 ≤ regWeight D ε θ :=
  prod_nonneg fun x _ => Real.rpow_nonneg (add_nonneg (rho_nonneg θ x) hε) _

lemma regWeight_le (hD : 0 < D) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (θ : Fin n → UnitAddCircle) :
    regWeight D ε θ ≤ (5 : ℝ) ^ (D * (pairs n).card) := by
  rw [regWeight, Real.rpow_mul (by norm_num), Real.rpow_natCast, ← prod_const]
  exact prod_le_prod₀ (fun x _ => Real.rpow_nonneg (add_nonneg (rho_nonneg θ x) hε) _) fun x _ =>
    Real.rpow_le_rpow (add_nonneg (rho_nonneg θ x) hε) (by linarith [rho_le θ x]) hD.le

lemma tendsto_regWeight (hD : 0 < D) (θ : Fin n → UnitAddCircle) :
    Tendsto (fun k : ℕ => regWeight D (1 / ((k : ℝ) + 1)) θ) atTop (𝓝 (torusWeight D θ)) := by
  rw [torusWeight_eq]
  refine tendsto_finsetProd _ fun x _ => ?_
  have h1 : Tendsto (fun k : ℕ => rho θ x + 1 / ((k : ℝ) + 1)) atTop (𝓝 (rho θ x + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h1
  exact (Real.continuousAt_rpow_const _ _ (Or.inr hD.le)).tendsto.comp h1

lemma tendsto_regWeight_mul (hD : 0 < D) (θ : Fin n → UnitAddCircle) {x : Fin n × Fin n}
    (hx : x ∈ pairs n) :
    Tendsto (fun k : ℕ => regWeight D (1 / ((k : ℝ) + 1)) θ *
      (rho θ x / (rho θ x + 1 / ((k : ℝ) + 1)))) atTop (𝓝 (torusWeight D θ)) := by
  rcases (rho_nonneg θ x).eq_or_lt with h | h
  · have h1 : torusWeight D θ = 0 := by
      rw [torusWeight_eq]
      exact prod_eq_zero hx (by rw [← h, Real.zero_rpow hD.ne'])
    rw [h1, ← h]
    simp
  · have h1 : Tendsto (fun k : ℕ => rho θ x / (rho θ x + 1 / ((k : ℝ) + 1))) atTop
        (𝓝 (rho θ x / (rho θ x + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
        (by rw [add_zero]; exact h.ne')
    rw [add_zero, div_self h.ne'] at h1
    simpa using (tendsto_regWeight hD θ).mul h1

lemma continuous_cPair (D : ℝ) (P Q : MvPolynomial (Fin n) ℝ) (x : Fin n × Fin n) :
    Continuous (cPair D P Q x) :=
  (continuous_const.mul (continuous_aeval_torusPt _)).mul
    (continuous_star.comp (continuous_aeval_torusPt Q))

lemma continuous_cDiag (P Q : MvPolynomial (Fin n) ℝ) : Continuous (cDiag P Q) :=
  continuous_finsetSum _ fun _ _ => ((continuous_aeval_torusPt _).mul
    (continuous_star.comp (continuous_aeval_torusPt Q))).sub
      ((continuous_aeval_torusPt _).mul (continuous_star.comp (continuous_aeval_torusPt _)))

lemma continuous_regInt (D : ℝ) {ε : ℝ} (hε : 0 < ε) (P Q : MvPolynomial (Fin n) ℝ) :
    Continuous (regInt D ε P Q) := by
  refine (continuous_finsetSum _ fun x _ => ?_).add
    ((Complex.continuous_ofReal.comp (continuous_regWeight D hε)).mul (continuous_cDiag P Q))
  refine (Complex.continuous_ofReal.comp ((continuous_regWeight D hε).mul
    ((continuous_rho x).div ((continuous_rho x).add continuous_const) fun θ => ?_))).mul
      (continuous_cPair D P Q x)
  exact (add_pos_of_nonneg_of_pos (rho_nonneg θ x) hε).ne'

lemma tendsto_integral_regInt (hD : 0 < D) (P Q : MvPolynomial (Fin n) ℝ) :
    Tendsto (fun k : ℕ => ∫ θ, regInt D (1 / ((k : ℝ) + 1)) P Q θ ∂haarT n) atTop
      (𝓝 (∫ θ, (torusWeight D θ : ℂ) * (∑ x ∈ pairs n, cPair D P Q x θ + cDiag P Q θ)
        ∂haarT n)) := by
  have hk : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hk1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  set B : ℝ := (5 : ℝ) ^ (D * (pairs n).card) with hB
  refine tendsto_integral_of_dominated_convergence
    (fun θ => B * (∑ x ∈ pairs n, ‖cPair D P Q x θ‖ + ‖cDiag P Q θ‖))
    (fun k => (continuous_regInt D (hk k) P Q).aestronglyMeasurable) ?_
    (fun k => .of_forall fun θ => ?_) (.of_forall fun θ => ?_)
  · exact integrable_of_continuous (continuous_const.mul ((continuous_finsetSum _ fun x _ =>
      (continuous_cPair D P Q x).norm).add (continuous_cDiag P Q).norm))
  · have h1 := regWeight_nonneg D (hk k).le θ
    have h2 := regWeight_le hD (hk k).le (hk1 k) θ
    rw [regInt, mul_add, mul_sum]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
      (sum_le_sum fun x _ => ?_)) ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h3 : 0 ≤ rho θ x / (rho θ x + 1 / ((k : ℝ) + 1)) :=
        div_nonneg (rho_nonneg θ x) (add_nonneg (rho_nonneg θ x) (hk k).le)
      have h4 : rho θ x / (rho θ x + 1 / ((k : ℝ) + 1)) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [hk k]) (add_nonneg (rho_nonneg θ x) (hk k).le)
      rw [abs_of_nonneg (mul_nonneg h1 h3)]
      exact (mul_le_of_le_one_right h1 h4).trans h2
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1]
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  · rw [mul_add, mul_sum]
    refine (tendsto_finsetSum _ fun x hx => ?_).add ?_
    · exact ((Complex.continuous_ofReal.tendsto _).comp
        (tendsto_regWeight_mul hD θ hx)).mul_const _
    · exact ((Complex.continuous_ofReal.tendsto _).comp (tendsto_regWeight hD θ)).mul_const _

/-! ### The Dirichlet form -/

/-- The Calogero--Sutherland operator
`∑_o (x_o ∂_o)² + D ∑_{p ≠ q} Q_{pq} x_p ∂_p` on polynomials in `n` variables. -/
noncomputable def csOp (D : ℝ) (P : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ o, eul o (eul o P) + D • ∑ x ∈ pairs n, pairOp P x

/-- **The Dirichlet form of the torus scalar product.** For a symmetric polynomial `P`,
`⟨H P, Q⟩ = ∑_o ⟨x_o ∂_o P, x_o ∂_o Q⟩`, where `H` is the Calogero--Sutherland operator. -/
theorem torusForm_csOp (hD : 0 < D) {P : MvPolynomial (Fin n) ℝ} (hP : P.IsSymmetric)
    (Q : MvPolynomial (Fin n) ℝ) :
    torusForm D (csOp D P) Q = ∑ o, torusForm D (eul o P) (eul o Q) := by
  have h1 : ∫ θ, (torusWeight D θ : ℂ) * (∑ x ∈ pairs n, cPair D P Q x θ + cDiag P Q θ)
      ∂haarT n = 0 := by
    refine tendsto_nhds_unique (tendsto_integral_regInt hD P Q) ?_
    have h2 : ∀ k : ℕ, ∫ θ, regInt D (1 / ((k : ℝ) + 1)) P Q θ ∂haarT n = 0 := fun k =>
      integral_regInt hP Q D (by positivity)
    simp only [h2]
    exact tendsto_const_nhds
  have h2 : ∀ θ : Fin n → UnitAddCircle,
      (torusWeight D θ : ℂ) * (∑ x ∈ pairs n, cPair D P Q x θ + cDiag P Q θ) =
        aeval (torusPt θ) (csOp D P) * starRingEnd ℂ (aeval (torusPt θ) Q) * torusWeight D θ -
          ∑ o, aeval (torusPt θ) (eul o P) * starRingEnd ℂ (aeval (torusPt θ) (eul o Q)) *
            torusWeight D θ := fun θ => by
    simp only [csOp, cPair, cDiag, map_add, map_sum, map_smul, Complex.real_smul,
      starRingEnd_apply, sum_sub_distrib, ← sum_mul, ← mul_sum]
    ring
  simp only [torusForm]
  rw [← sub_eq_zero, ← integral_finsetSum _ fun o _ => integrable_form hD _ _,
    ← integral_sub (integrable_form hD _ _) (integrable_finsetSum _ fun o _ =>
      integrable_form hD _ _), ← h1]
  exact integral_congr_ae (.of_forall fun θ => (h2 θ).symm)

/-- The Calogero--Sutherland operator is symmetric for the torus scalar product on symmetric
polynomials. -/
theorem torusForm_csOp_symm (hD : 0 < D) {P Q : MvPolynomial (Fin n) ℝ} (hP : P.IsSymmetric)
    (hQ : Q.IsSymmetric) : torusForm D (csOp D P) Q = torusForm D P (csOp D Q) := by
  rw [torusForm_csOp hD hP, torusForm_symm D P, torusForm_csOp hD hQ]
  exact sum_congr rfl fun o _ => torusForm_symm _ _ _

end JackFunctions
