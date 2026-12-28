/-
"The Barnes--Gindikin Symbol at Fractional Rank", Theorem 12.2: the scalar product on polynomials
in `n` variables for which the Jack polynomials are orthogonal,
`⟨P, Q⟩ = ∫ P(z) conj(Q(z)) ∏_{i<j} |z_i - z_j|^{2D} dz`, over the torus `|z_i| = 1` with its
invariant probability measure (Macdonald, Ch. VI, Section 10, with `α = 1/D`).

The file bounds the coefficients of a polynomial by its norm. The weight vanishes on the diagonals,
so the bound is first proved for the product of the polynomial with a power of
`∏_{i<j} (x_i - x_j)`, and then the linear factors are divided out one at a time. This gives the
positivity of the scalar product and, in `GindikinRank.JackPolynomials`, the growth of the Jack
polynomials.
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Pi

namespace GindikinRank

open Finset MeasureTheory MvPolynomial

variable {n : ℕ} {D : ℝ}

/-! ### Definitions -/

/-- The invariant probability measure of the torus `(ℝ/ℤ)ⁿ`. -/
noncomputable def haarT (n : ℕ) : Measure (Fin n → UnitAddCircle) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

/-- The point `(e^{2πiθ₁}, …, e^{2πiθ_n})`. -/
noncomputable def torusPt (θ : Fin n → UnitAddCircle) (i : Fin n) : ℂ := AddCircle.toCircle (θ i)

/-- The pairs `i < j`. -/
def pairs (n : ℕ) : Finset (Fin n × Fin n) := univ.filter fun p => p.1 < p.2

/-- The weight `∏_{i<j} |z_i - z_j|^{2D}`. -/
noncomputable def torusWeight (D : ℝ) (θ : Fin n → UnitAddCircle) : ℝ :=
  ∏ p ∈ pairs n, ‖torusPt θ p.1 - torusPt θ p.2‖ ^ (2 * D)

/-- The scalar product `∫ P(z) conj(Q(z)) ∏_{i<j} |z_i - z_j|^{2D} dz` over the torus. -/
noncomputable def torusForm (D : ℝ) (P Q : MvPolynomial (Fin n) ℝ) : ℂ :=
  ∫ θ, aeval (torusPt θ) P * starRingEnd ℂ (aeval (torusPt θ) Q) * torusWeight D θ ∂haarT n

/-! ### Basic facts -/

instance : IsProbabilityMeasure (haarT n) := by unfold haarT; infer_instance

instance : (haarT n).IsNegInvariant := by
  have h1 : (haarT n).IsAddHaarMeasure := by unfold haarT; infer_instance
  have h2 : (haarT n).Regular := inferInstance
  exact MeasureTheory.Measure.IsAddHaarMeasure.isNegInvariant_of_regular (haarT n)

lemma norm_torusPt (θ : Fin n → UnitAddCircle) (i : Fin n) : ‖torusPt θ i‖ = 1 :=
  Circle.norm_coe _

lemma continuous_torusPt (i : Fin n) : Continuous fun θ : Fin n → UnitAddCircle => torusPt θ i :=
  continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply i))

lemma continuous_aeval_torusPt (P : MvPolynomial (Fin n) ℝ) :
    Continuous fun θ => aeval (torusPt θ) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (continuous_torusPt i)

lemma continuous_torusWeight (hD : 0 < D) :
    Continuous fun θ : Fin n → UnitAddCircle => torusWeight D θ := by
  refine continuous_finsetProd _ fun p _ => ?_
  exact ((continuous_torusPt p.1).sub (continuous_torusPt p.2)).norm.rpow_const
    fun _ => Or.inr (by positivity)

lemma integrable_of_continuous {E : Type*} [NormedAddCommGroup E] {f : (Fin n → UnitAddCircle) → E}
    (hf : Continuous f) : Integrable f (haarT n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma torusWeight_nonneg (θ : Fin n → UnitAddCircle) : 0 ≤ torusWeight D θ :=
  prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

lemma torusWeight_le (hD : 0 < D) (θ : Fin n → UnitAddCircle) :
    torusWeight D θ ≤ (2 : ℝ) ^ (2 * D * (pairs n).card) := by
  refine (prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    (g := fun _ => (2 : ℝ) ^ (2 * D)) fun p _ => ?_).trans ?_
  · refine Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans ?_) (by positivity)
    rw [norm_torusPt, norm_torusPt]; norm_num
  · rw [prod_const, Real.rpow_mul (by norm_num) (2 * D), Real.rpow_natCast]

lemma torusPt_neg (θ : Fin n → UnitAddCircle) (i : Fin n) :
    torusPt (-θ) i = starRingEnd ℂ (torusPt θ i) := by
  rw [torusPt, Pi.neg_apply, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, torusPt]

lemma aeval_conj (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℂ) :
    aeval (fun i => starRingEnd ℂ (x i)) P = starRingEnd ℂ (aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma torusForm_conj (D : ℝ) (P Q : MvPolynomial (Fin n) ℝ) :
    starRingEnd ℂ (torusForm D P Q) = torusForm D Q P := by
  rw [torusForm, torusForm, ← integral_conj]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

/-- The scalar product of two real polynomials is real. -/
lemma torusForm_re (D : ℝ) (P Q : MvPolynomial (Fin n) ℝ) :
    ((torusForm D P Q).re : ℂ) = torusForm D P Q := by
  rw [← Complex.conj_eq_iff_re, torusForm, ← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  have h1 : torusPt (-θ) = fun i => starRingEnd ℂ (torusPt θ i) := funext (torusPt_neg θ)
  have h2 : torusWeight D (-θ) = torusWeight D θ := by
    refine prod_congr rfl fun p _ => ?_
    rw [torusPt_neg, torusPt_neg, ← map_sub, RCLike.norm_conj]
  simp only [h1, h2, aeval_conj, map_mul, Complex.conj_conj, Complex.conj_ofReal]

lemma torusForm_symm (D : ℝ) (P Q : MvPolynomial (Fin n) ℝ) :
    torusForm D P Q = torusForm D Q P := by
  rw [← torusForm_conj, ← torusForm_re D Q P, Complex.conj_ofReal]

lemma integrable_form (hD : 0 < D) (P Q : MvPolynomial (Fin n) ℝ) : Integrable (fun θ =>
    aeval (torusPt θ) P * starRingEnd ℂ (aeval (torusPt θ) Q) * torusWeight D θ) (haarT n) :=
  integrable_of_continuous (((continuous_aeval_torusPt P).mul
    (Complex.continuous_conj.comp (continuous_aeval_torusPt Q))).mul
      (Complex.continuous_ofReal.comp (continuous_torusWeight hD)))

/-- The scalar product as a real bilinear form. -/
noncomputable def torusBilin (hD : 0 < D) (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun P Q => (torusForm D P Q).re)
    (fun P P' Q => by
      rw [← Complex.add_re, torusForm, torusForm, torusForm, ← integral_add
        (integrable_form hD P Q) (integrable_form hD P' Q)]
      simp only [map_add, add_mul])
    (fun c P Q => by
      rw [smul_eq_mul, ← Complex.re_ofReal_mul, torusForm, torusForm, ← integral_const_mul]
      simp only [map_smul, Complex.real_smul, mul_assoc])
    (fun P Q Q' => by
      rw [← Complex.add_re, torusForm, torusForm, torusForm, ← integral_add
        (integrable_form hD P Q) (integrable_form hD P Q')]
      simp only [map_add, mul_add, add_mul])
    (fun c P Q => by
      rw [smul_eq_mul, ← Complex.re_ofReal_mul, torusForm, torusForm, ← integral_const_mul]
      simp only [map_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
      congr 2; ext θ; ring)

lemma torusBilin_apply (hD : 0 < D) (P Q : MvPolynomial (Fin n) ℝ) :
    torusBilin hD n P Q = (torusForm D P Q).re := rfl

/-- The square of the norm. -/
lemma torusBilin_self (hD : 0 < D) (P : MvPolynomial (Fin n) ℝ) :
    torusBilin hD n P P = ∫ θ, ‖aeval (torusPt θ) P‖ ^ 2 * torusWeight D θ ∂haarT n := by
  rw [torusBilin_apply, torusForm, ← Complex.ofReal_re (∫ θ, _ ∂haarT n), ← integral_complex_ofReal]
  congr 1
  refine integral_congr_ae (.of_forall fun θ => ?_)
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

/-! ### Coefficients -/

lemma integral_monomial (b c : Fin n → ℕ) :
    ∫ θ, (∏ i, torusPt θ i ^ b i) * starRingEnd ℂ (∏ i, torusPt θ i ^ c i) ∂haarT n =
      if b = c then 1 else 0 := by
  have h1 : ∀ θ : Fin n → UnitAddCircle, (∏ i, torusPt θ i ^ b i) *
      starRingEnd ℂ (∏ i, torusPt θ i ^ c i) = ∏ i, fourier ((b i : ℤ) - c i) (θ i) := fun θ => by
    rw [map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [sub_eq_add_neg, fourier_add, fourier_neg, fourier_apply, fourier_apply, natCast_zsmul,
      natCast_zsmul, AddCircle.toCircle_nsmul, AddCircle.toCircle_nsmul, Circle.coe_pow,
      Circle.coe_pow, torusPt]
  simp only [h1, haarT]
  rw [integral_fintype_prod_eq_prod (fun i x => fourier ((b i : ℤ) - c i) x)]
  have h2 : ∀ k : ℤ, ∫ x : UnitAddCircle, fourier k x ∂AddCircle.haarAddCircle =
      if k = 0 then 1 else 0 := fun k => by
    split_ifs with h
    · simp [h]
    · have h3 := (orthonormal_iff_ite.1 (orthonormal_fourier (T := (1 : ℝ)))) 0 k
      rw [ContinuousMap.inner_toLp] at h3
      simpa [Ne.symm h] using h3
  simp only [h2]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ i) (by rw [ite_eq_right]; omega)

lemma aeval_eq_sum' (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℂ) :
    aeval x P = ∑ b ∈ P.support, (P.coeff b : ℂ) * ∏ i, x i ^ b i := by
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq']
  rfl

lemma coeff_eq_integral (P : MvPolynomial (Fin n) ℝ) (b : Fin n →₀ ℕ) :
    ∫ θ, aeval (torusPt θ) P * starRingEnd ℂ (∏ i, torusPt θ i ^ b i) ∂haarT n =
      (P.coeff b : ℂ) := by
  simp only [aeval_eq_sum', sum_mul]
  rw [integral_finsetSum]
  · simp only [mul_assoc, integral_const_mul, integral_monomial, DFunLike.coe_fn_eq, mul_ite,
      mul_one, mul_zero, sum_ite_eq', mem_support_iff, ne_eq]
    split_ifs with h
    · rw [h, Complex.ofReal_zero]
    · rfl
  · refine fun c _ => integrable_of_continuous ?_
    refine (continuous_const.mul (continuous_finsetProd _ fun i _ =>
      (continuous_torusPt i).pow _)).mul (Complex.continuous_conj.comp
        (continuous_finsetProd _ fun i _ => (continuous_torusPt i).pow _))

/-- A coefficient is at most the norm on the unweighted torus. -/
lemma coeff_le_of_integral (P : MvPolynomial (Fin n) ℝ) (b : Fin n →₀ ℕ) {ε : ℝ} (hε : 0 < ε) :
    |P.coeff b| ≤ (ε + (∫ θ, ‖aeval (torusPt θ) P‖ ^ 2 ∂haarT n) / ε) / 2 := by
  have h1 : |P.coeff b| ≤ ∫ θ, ‖aeval (torusPt θ) P‖ ∂haarT n := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← coeff_eq_integral]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (.of_forall fun θ => ?_)
    simp only [norm_mul, RCLike.norm_conj, norm_prod, norm_pow, norm_torusPt, one_pow,
      prod_const_one, mul_one]
  have h2 : Continuous fun θ : Fin n → UnitAddCircle => ‖aeval (torusPt θ) P‖ :=
    (continuous_aeval_torusPt P).norm
  refine h1.trans ?_
  calc ∫ θ, ‖aeval (torusPt θ) P‖ ∂haarT n
      ≤ ∫ θ, (ε / 2 + ‖aeval (torusPt θ) P‖ ^ 2 * (1 / (2 * ε))) ∂haarT n := by
        refine integral_mono (integrable_of_continuous h2)
          (integrable_of_continuous (by fun_prop)) fun θ => ?_
        have h3 := sq_nonneg (‖aeval (torusPt θ) P‖ - ε)
        dsimp only
        rw [mul_one_div, div_add_div _ _ two_ne_zero (by positivity), le_div_iff₀ (by positivity)]
        nlinarith
    _ = _ := by
        rw [integral_add (integrable_const _) (integrable_of_continuous (by fun_prop)),
          integral_mul_const, integral_const, probReal_univ, one_smul]
        field_simp

/-! ### Division by linear factors -/

lemma coeff_div_step (P : MvPolynomial (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j) {K : ℝ}
    (h : ∀ b, |((X i - X j) * P).coeff b| ≤ K) (q : ℕ) :
    ∀ b : Fin n →₀ ℕ, b j = q → |P.coeff b| ≤ (q + 1) * K := by
  induction q with
  | zero =>
    intro b hb
    have h1 := h (Finsupp.single i 1 + b)
    rw [sub_mul, coeff_sub, coeff_X_mul, coeff_X_mul', ite_eq_right, sub_zero] at h1
    · simpa using h1
    · simp [hb, hij]
  | succ q ih =>
    intro b hb
    obtain ⟨b', rfl⟩ : ∃ b', b = Finsupp.single j 1 + b' :=
      ⟨b - Finsupp.single j 1, (add_tsub_cancel_of_le (by
        rw [Finsupp.single_le_iff]; omega)).symm⟩
    have h1 := h (Finsupp.single i 1 + (Finsupp.single j 1 + b'))
    rw [sub_mul, coeff_sub, coeff_X_mul, add_left_comm, coeff_X_mul] at h1
    have h2 := ih (Finsupp.single i 1 + b') (by simp [hij] at hb ⊢; omega)
    have h3 := abs_le.1 h1
    have h4 := abs_le.1 h2
    rw [abs_le]
    push_cast
    constructor <;> linarith

lemma le_totalDegree_of_coeff (P : MvPolynomial (Fin n) ℝ) {b : Fin n →₀ ℕ} (hb : P.coeff b ≠ 0)
    (j : Fin n) : b j ≤ P.totalDegree := by
  refine le_trans ?_ (le_totalDegree (mem_support_iff.2 hb))
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  exact single_le_sum (f := fun i => b i) (fun _ _ => Nat.zero_le _) (mem_univ j)

lemma coeff_div_list (L : List (Fin n × Fin n)) (hL : ∀ p ∈ L, p.1 ≠ p.2) {N : ℕ} {K : ℝ}
    (hK : 0 ≤ K) : ∀ P : MvPolynomial (Fin n) ℝ, P.totalDegree + L.length ≤ N →
      (∀ b, |((L.map fun p => (X p.1 - X p.2 : MvPolynomial (Fin n) ℝ)).prod * P).coeff b| ≤ K) →
        ∀ b, |P.coeff b| ≤ ((N : ℝ) + 1) ^ L.length * K := by
  induction L with
  | nil => intro P _ h b; simpa using h b
  | cons p L ih =>
    intro P hN h b
    rw [List.length_cons] at hN
    have h1 : ((X p.1 - X p.2 : MvPolynomial (Fin n) ℝ) * P).totalDegree ≤ 1 + P.totalDegree := by
      refine (totalDegree_mul _ _).trans (Nat.add_le_add_right ?_ _)
      refine (totalDegree_sub _ _).trans ?_
      rw [totalDegree_X, totalDegree_X, max_self]
    have h2 := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) ((X p.1 - X p.2) * P) (by omega)
      (fun b => by
        have := h b
        rw [List.map_cons, List.prod_cons] at this
        rwa [← mul_assoc, mul_comm _ (X p.1 - X p.2)])
    have h0 : 0 ≤ ((N : ℝ) + 1) ^ L.length * K := by positivity
    by_cases hb : P.coeff b = 0
    · rw [hb, abs_zero]; positivity
    refine (coeff_div_step P (hL p List.mem_cons_self) h2 (b p.2) b rfl).trans ?_
    rw [List.length_cons, pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h0
    have : b p.2 ≤ N := (le_totalDegree_of_coeff P hb p.2).trans (by omega)
    have : (b p.2 : ℝ) ≤ N := by exact_mod_cast this
    linarith

/-- The coefficients of a polynomial of degree at most `m` are bounded by its norm, with a constant
that grows like a power of `m`. -/
theorem exists_coeff_le (hD : 0 < D) (n : ℕ) : ∃ (A : ℕ) (C : ℝ), 0 < C ∧
    ∀ (P : MvPolynomial (Fin n) ℝ) (ε : ℝ), 0 < ε → ∀ b,
      |P.coeff b| ≤ ((P.totalDegree : ℝ) + A + 1) ^ A *
        ((ε + C * torusBilin hD n P P / ε) / 2) := by
  set k := ⌈D⌉₊ with hk
  have hkD : D ≤ k := Nat.le_ceil D
  set L : List (Fin n × Fin n) := ((List.replicate k (pairs n).toList).flatten) with hL
  have hL1 : ∀ p ∈ L, p.1 ≠ p.2 := fun p hp => by
    obtain ⟨l, hl, hp⟩ := List.mem_flatten.1 hp
    rw [List.eq_of_mem_replicate hl, mem_toList, pairs, mem_filter] at hp
    exact hp.2.ne
  set C : ℝ := (2 : ℝ) ^ ((2 * k - 2 * D) * (pairs n).card) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨L.length, C, hC0, fun P ε hε => ?_⟩
  set Δ : MvPolynomial (Fin n) ℝ := (L.map fun p => (X p.1 - X p.2 : MvPolynomial (Fin n) ℝ)).prod
    with hΔ
  have h1 : ∀ θ : Fin n → UnitAddCircle, ‖aeval (torusPt θ) Δ‖ ^ 2 ≤ C * torusWeight D θ := by
    intro θ
    have e1 : aeval (torusPt θ) Δ = ∏ p ∈ pairs n, (torusPt θ p.1 - torusPt θ p.2) ^ k := by
      rw [hΔ, hL, map_list_prod, List.map_map, List.map_flatten, List.map_replicate,
        List.prod_flatten, List.map_replicate, List.prod_replicate, prod_pow]
      congr 1
      rw [← prod_map_toList]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      simp
    rw [e1, norm_prod, ← prod_pow, hC, Real.rpow_mul (by norm_num), Real.rpow_natCast,
      ← prod_const, torusWeight, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun p _ => ?_
    have h2 : ‖torusPt θ p.1 - torusPt θ p.2‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_torusPt, norm_torusPt]; norm_num
    rw [norm_pow]
    generalize hx : ‖torusPt θ p.1 - torusPt θ p.2‖ = x at h2
    have hx0 : 0 ≤ x := hx ▸ norm_nonneg _
    have e2 : (x ^ k) ^ 2 = x ^ (2 * (k : ℝ) - 2 * D) * x ^ (2 * D) := by
      rcases hx0.eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow (by positivity : 2 * D ≠ 0), mul_zero, zero_pow,
          zero_pow two_ne_zero]
        intro hk0
        rw [hk0, Nat.cast_zero] at hkD
        linarith
      · rw [← Real.rpow_add h0, sub_add_cancel, ← pow_mul, ← Real.rpow_natCast]
        push_cast; ring_nf
    rw [e2]
    gcongr
    linarith
  have h2 : ∫ θ, ‖aeval (torusPt θ) (Δ * P)‖ ^ 2 ∂haarT n ≤ C * torusBilin hD n P P := by
    rw [torusBilin_self, ← integral_const_mul]
    refine integral_mono (integrable_of_continuous ((continuous_aeval_torusPt _).norm.pow 2))
      (integrable_of_continuous (continuous_const.mul (((continuous_aeval_torusPt _).norm.pow 2).mul
        (continuous_torusWeight hD)))) fun θ => ?_
    dsimp only
    rw [map_mul, norm_mul, mul_pow, ← mul_assoc, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (h1 θ) (by positivity)
  have h3 : 0 ≤ torusBilin hD n P P := by
    rw [torusBilin_self]
    exact integral_nonneg fun θ => mul_nonneg (sq_nonneg _) (torusWeight_nonneg θ)
  have h4 := coeff_div_list L hL1 (N := P.totalDegree + L.length)
    (K := (ε + C * torusBilin hD n P P / ε) / 2) (by positivity) P le_rfl fun b =>
      (coeff_le_of_integral _ b hε).trans (by gcongr)
  push_cast at h4
  exact h4

/-- The scalar product is positive definite. -/
theorem torusBilin_definite (hD : 0 < D) {P : MvPolynomial (Fin n) ℝ}
    (h : torusBilin hD n P P = 0) : P = 0 := by
  obtain ⟨A, C, -, h1⟩ := exists_coeff_le hD n
  ext b
  change P.coeff b = 0
  rw [← abs_nonpos_iff]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h2 := h1 P (2 * δ / ((P.totalDegree : ℝ) + A + 1) ^ A) (by positivity) b
  rw [h, mul_zero, zero_div, add_zero] at h2
  refine h2.trans (le_of_eq ?_)
  field_simp
  ring

end GindikinRank
