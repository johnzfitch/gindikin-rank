/-
"The Barnes--Gindikin Symbol at Fractional Rank", Proposition 6.4: the `b`-function of the
determinantal cubic `g` of `J₃(ℍ)` is `(σ + 1)(σ + 3)(σ + 5)`, as in eq. (26) for the rank `3` and
the multiplicity `4`, and so is the `b`-function of the cubic `f` of `J₃(𝕊)`, eq. (29).

The paper cites this value. The proof here has two parts.

1. `g` is its own dual (`DualCubic.lean`), so the polynomial is in the Bernstein ideal. In
   particular `-1` and `-5` are roots of every element of the ideal.
2. With `a₂ = x₁ α₂`, `a₃ = x₁ α₃` and the shifted coordinates `y₂ = x₂ - x₁ n(α₃)`,
   `y₃ = x₃ - x₁ n(α₂)`, `b = a₁ - x₁ conj(α₂ α₃)` the cubic is `x₁ (y₂ y₃ - n(b))`. The quadratic
   form has six variables, so `-3` is a root too (`LocalQuadric.lean`).
-/
import GindikinRank.DualCubic
import GindikinRank.LocalQuadric
import GindikinRank.SextonionCubic
import GindikinRank.ShiftQuotient

namespace GindikinRank

open Matrix
open Polynomial (C X)
open scoped Polynomial

/-- The lists of the entries of `∂_i g`: the variable `x_i` has `x_{i+1} x_{i+2} - n(a_i)`, and the
entry `(j, k)` of `a_i` has the entry `(k, j)` of `a_{i+1} a_{i+2}` minus `x_i` times a cofactor. -/
def quatTerms : QuatIdx → List (ℤ × QuatIdx × QuatIdx)
  | .inl i => [(1, .inl (i + 1), .inl (i + 2)), (-1, .inr (i, 0, 0), .inr (i, 1, 1)),
      (1, .inr (i, 0, 1), .inr (i, 1, 0))]
  | .inr (i, j, k) => [(1, .inr (i + 1, k, 0), .inr (i + 2, 0, j)),
      (1, .inr (i + 1, k, 1), .inr (i + 2, 1, j)),
      (if j = k then -1 else 1, .inl i, .inr (i, j + 1, k + 1))]

lemma quatPoly_eq : quatPoly = MvPolynomial.X (.inl 0) * MvPolynomial.X (.inl 1) *
      MvPolynomial.X (.inl 2) - ∑ i : Fin 3, MvPolynomial.X (.inl i) *
        (MvPolynomial.X (.inr (i, 0, 0)) * MvPolynomial.X (.inr (i, 1, 1)) -
          MvPolynomial.X (.inr (i, 0, 1)) * MvPolynomial.X (.inr (i, 1, 0))) +
      ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2, MvPolynomial.X (.inr (0, j, k)) *
        MvPolynomial.X (.inr (1, k, l)) * MvPolynomial.X (.inr (2, l, j)) := by
  simp only [quatPoly, quatCubic, det_fin_two, trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply]
  ring

lemma quatPoly_pderiv (i : QuatIdx) : MvPolynomial.pderiv i quatPoly =
    ((quatTerms i).map fun t => t.1 • (MvPolynomial.X t.2.1 * MvPolynomial.X t.2.2)).sum := by
  rw [quatPoly_eq]
  rcases i with i | ⟨i, j, k⟩
  · fin_cases i <;>
      simp [quatTerms, MvPolynomial.pderiv_X, Fin.sum_univ_three] <;> ring
  · fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [quatTerms, MvPolynomial.pderiv_X, Fin.sum_univ_three] <;> ring

/-- The quaternionic cubic is its own dual, with the constant `c = 3`. -/
theorem quatPoly_isDualCubic : IsDualCubic quatPoly quatTerms 3 where
  pderiv_eq := quatPoly_pderiv
  second i := by
    simp only [quatPoly_pderiv]
    rcases i with i | ⟨i, j, k⟩
    · fin_cases i <;> simp [quatTerms, MvPolynomial.pderiv_X] <;> ring
    · fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [quatTerms, MvPolynomial.pderiv_X] <;> ring
  adjoint i := by
    simp only [quatPoly_pderiv]
    rw [quatPoly_eq]
    rcases i with i | ⟨i, j, k⟩
    · fin_cases i <;> simp [quatTerms, Fin.sum_univ_three] <;> ring
    · fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [quatTerms, Fin.sum_univ_three] <;> ring
  euler := by
    simp only [quatPoly_pderiv]
    rw [quatPoly_eq]
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, quatTerms, Fin.sum_univ_three]
    ring

lemma quatPoly_ne_zero : quatPoly ≠ 0 ∧ ¬ IsUnit quatPoly := by
  have h1 : MvPolynomial.eval (Sum.elim (fun _ => (1 : ℂ)) fun _ => 0) quatPoly = 1 := by
    rw [quatPoly_eq]; simp
  have h2 : MvPolynomial.eval (fun _ => (0 : ℂ)) quatPoly = 0 := by
    rw [quatPoly_eq]; simp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, map_zero] at h1; exact zero_ne_one h1
  · exact (h.map (MvPolynomial.eval fun _ => (0 : ℂ))).ne_zero h2

/-! ### The cubic near a point with `x₁ ≠ 0` -/

/-- The six coordinates of the quadratic form `y₂ y₃ - n(b)`. -/
abbrev QuadIdx := Fin 2 ⊕ Fin 2 × Fin 2

/-- The polynomials in `t` and in the entries of two quaternions `α₂`, `α₃`. -/
abbrev Coeffs := MvPolynomial (Option (Fin 2 × Fin 2 × Fin 2)) ℂ

/-- The quadratic form `y₂ y₃ - n(b)`. -/
noncomputable def quadForm : MvPolynomial QuadIdx ℂ :=
  MvPolynomial.X (.inl 0) * MvPolynomial.X (.inl 1) -
    (MvPolynomial.X (.inr (0, 0)) * MvPolynomial.X (.inr (1, 1)) -
      MvPolynomial.X (.inr (0, 1)) * MvPolynomial.X (.inr (1, 0)))

/-- The involution of the variables of `quadForm`. -/
def quadInvol : QuadIdx → QuadIdx
  | .inl i => .inl (i + 1)
  | .inr (j, k) => .inr (j + 1, k + 1)

/-- The signs of the derivatives of `quadForm`. -/
def quadSign : QuadIdx → ℤ
  | .inl _ => 1
  | .inr (j, k) => if j = k then -1 else 1

lemma quadForm_isDualQuadric : IsDualQuadric quadForm quadInvol quadSign where
  pderiv_eq k := by
    rcases k with i | ⟨j, k⟩
    · fin_cases i <;> simp [quadForm, quadInvol, quadSign, MvPolynomial.pderiv_X]
    · fin_cases j <;> fin_cases k <;>
        simp [quadForm, quadInvol, quadSign, MvPolynomial.pderiv_X]
  invol := by decide
  sign := by decide
  euler := by
    simp [quadForm, Fintype.sum_sum_type, Fintype.sum_prod_type, MvPolynomial.pderiv_X]
    ring

/-- The variable `t`. -/
noncomputable def varT : Coeffs := MvPolynomial.X none

/-- The quaternions `α₂` and `α₃`. -/
noncomputable def varA (i : Fin 2) : Quat Coeffs :=
  Matrix.of fun j k => MvPolynomial.X (some (i, j, k))

/-- The images of the coordinates without the variables `y₂`, `y₃`, `b`. -/
noncomputable def quatShift : QuatIdx → Coeffs :=
  Sum.elim ![varT, varT * (varA 1).det, varT * (varA 0).det] fun p =>
    ![varT * (varA 0 * varA 1).adjugate p.2.1 p.2.2, varT * varA 0 p.2.1 p.2.2,
      varT * varA 1 p.2.1 p.2.2] p.1

/-- The part of the images of the coordinates in `y₂`, `y₃`, `b`. -/
def quatActive : QuatIdx → Option QuadIdx :=
  Sum.elim ![none, some (.inl 0), some (.inl 1)] fun p => ![some (.inr p.2), none, none] p.1

/-- The substitution `x₁ = t`, `a₂ = t α₂`, `a₃ = t α₃`, `x₂ = y₂ + t n(α₃)`, `x₃ = y₃ + t n(α₂)`,
`a₁ = b + t conj(α₂ α₃)`. -/
noncomputable def quatLocal : MvPolynomial QuatIdx ℂ →ₐ[ℂ] MvPolynomial QuadIdx Coeffs :=
  MvPolynomial.aeval fun i =>
    (quatActive i).elim 0 MvPolynomial.X + MvPolynomial.C (quatShift i)

lemma quatLocal_quatPoly : quatLocal quatPoly = MvPolynomial.C varT *
    MvPolynomial.map (algebraMap ℂ Coeffs) quadForm := by
  rw [quatPoly_eq, quadForm]
  simp [quatLocal, quatActive, quatShift, Fin.sum_univ_three, det_fin_two, Matrix.mul_apply,
    adjugate_fin_two]
  ring

/-- The derivation of the coefficients that belongs to `t ∂_i`. -/
noncomputable def quatDer : QuatIdx → Derivation ℂ Coeffs Coeffs :=
  Sum.elim ![varT • MvPolynomial.pderiv none - ∑ v : Fin 2 × Fin 2 × Fin 2,
      (MvPolynomial.X (some v) : Coeffs) • MvPolynomial.pderiv (some v), 0, 0] fun p =>
    ![0, MvPolynomial.pderiv (some (0, p.2)), MvPolynomial.pderiv (some (1, p.2))] p.1

/-- On the coordinates that are coefficients, `t ∂_i` is this derivation. -/
lemma quatDer_shift (i k : QuatIdx) (hk : quatActive k = none) :
    quatDer i (quatShift k) = if i = k then varT else 0 := by
  have h1 : ∀ v : Fin 2 × Fin 2 × Fin 2, quatDer (.inl 0) (MvPolynomial.X (some v)) =
      -MvPolynomial.X (some v) := fun v => by
    simp [quatDer, varT, MvPolynomial.pderiv_X, Pi.single_apply]
  have h2 : quatDer (.inl 0) varT = varT := by
    simp [quatDer, varT, MvPolynomial.pderiv_X]
  have h3 : ∀ j k l, varA j k l = MvPolynomial.X (some (j, k, l)) := fun _ _ _ => rfl
  rcases k with k | ⟨k, j', k'⟩
  · fin_cases k
    · rcases i with i | ⟨i, j, k⟩
      · fin_cases i
        · simpa [quatShift] using h2
        · simp [quatShift, quatDer]
        · simp [quatShift, quatDer]
      · fin_cases i <;> simp [quatShift, quatDer, varT]
    · simp [quatActive] at hk
    · simp [quatActive] at hk
  · fin_cases k
    · simp [quatActive] at hk
    all_goals
      rcases i with i | ⟨i, j, k⟩
      · fin_cases i
        · simp [quatShift, Derivation.leibniz, h1, h2, h3]
          try ring
        · simp [quatShift, quatDer]
        · simp [quatShift, quatDer]
      · fin_cases i <;>
          simp [quatShift, quatDer, varT, h3, Derivation.leibniz, MvPolynomial.pderiv_X,
            Pi.single_apply, eq_comm]

lemma quatLocal_X (k : QuatIdx) : quatLocal (MvPolynomial.X k) =
    (quatActive k).elim 0 MvPolynomial.X + MvPolynomial.C (quatShift k) := by
  rw [quatLocal, MvPolynomial.aeval_X]

/-- Under the substitution `t ∂_i` becomes a derivation of the coefficients plus a combination of
the derivatives in `y₂`, `y₃`, `b`. -/
lemma quatLocal_pderiv (i : QuatIdx) :
    ∃ (d : Derivation ℂ Coeffs Coeffs) (c : QuadIdx → MvPolynomial QuadIdx Coeffs), ∀ k,
      MvPolynomial.C varT * quatLocal (MvPolynomial.pderiv i (MvPolynomial.X k)) =
        coeffDer d (quatLocal (MvPolynomial.X k)) +
          ∑ l, c l * MvPolynomial.pderiv l (quatLocal (MvPolynomial.X k)) := by
  classical
  have h0 : ∀ k, MvPolynomial.C varT * quatLocal (MvPolynomial.pderiv i (MvPolynomial.X k)) =
      MvPolynomial.C (if i = k then varT else 0) := fun k => by
    rw [MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases h : i = k
    · simp [h]
    · simp [h, Ne.symm h]
  -- the coordinate of `J₃(ℍ)` that belongs to an active variable
  let back : QuadIdx → QuatIdx := Sum.elim (fun j => .inl (j.succ)) fun p => .inr (0, p)
  have hback : ∀ k l, quatActive k = some l → back l = k := by decide
  refine ⟨quatDer i, fun l => MvPolynomial.C ((if i = back l then varT else 0) -
    quatDer i (quatShift (back l))), fun k => ?_⟩
  rw [h0, quatLocal_X]
  rcases h : quatActive k with _ | l
  · simp [coeffDer_C, quatDer_shift i k h]
  · have h1 := hback k l h
    simp [coeffDer_C, coeffDer_X, MvPolynomial.pderiv_X, Pi.single_apply, h1]

/-! ### The value of the `b`-function -/

/-- Eq. (26) for `J₃(ℍ)`: the Bernstein ideal of the quaternionic cubic is generated by
`(σ + 1)(σ + 3)(σ + 5)`. -/
theorem quatPoly_bernsteinIdeal : bernsteinIdeal quatPoly =
    Ideal.span {(X + 1) * (X + 3) * (X + 5)} := by
  have h1 := quatPoly_isDualCubic.mem_bernsteinIdeal (e := 5) (by decide) quatPoly_ne_zero.1
  rw [map_natCast, map_natCast, Nat.cast_ofNat, Nat.cast_ofNat] at h1
  refine le_antisymm (fun b hb => ?_) ((Ideal.span_singleton_le_iff_mem _).2 h1)
  have r1 := eval_neg_one quatPoly_ne_zero.1 quatPoly_ne_zero.2 hb
  have r3 := quadForm_isDualQuadric.eval_neg quatLocal (MvPolynomial.X_ne_zero none)
    quatLocal_quatPoly (e := 3) (by decide) (by norm_num) quatLocal_pderiv hb
  have r5 := quatPoly_isDualCubic.eval_neg (e := 5) (by decide) (by norm_num) (by norm_num) hb
  rw [Ideal.mem_span_singleton]
  have hd : ∀ a : ℂ, b.eval (-a) = 0 → X + C a ∣ b := fun a h => by
    have := Polynomial.dvd_iff_isRoot.2 h
    rwa [map_neg, sub_neg_eq_add] at this
  have hc : ∀ a a' : ℂ, a ≠ a' → IsCoprime (X + C a) (X + C a') := fun a a' h => by
    have := Polynomial.isCoprime_X_sub_C_of_isUnit_sub (a := -a) (b := -a')
      (IsUnit.mk0 _ (by rw [neg_sub_neg]; exact sub_ne_zero.2 h.symm))
    simpa using this
  have e1 : (X + 1 : ℂ[X]) = X + C 1 := by simp
  have e3 : (X + 3 : ℂ[X]) = X + C 3 := by rw [map_ofNat]
  have e5 : (X + 5 : ℂ[X]) = X + C 5 := by rw [map_ofNat]
  rw [e1, e3, e5]
  refine IsCoprime.mul_dvd (IsCoprime.mul_left (hc _ _ (by norm_num)) (hc _ _ (by norm_num)))
    (IsCoprime.mul_dvd (hc _ _ (by norm_num)) (hd 1 r1) (hd 3 (by simpa using r3)))
    (hd 5 (by simpa using r5))

/-- Eq. (26) for `J₃(ℍ)`, of rank `3` and multiplicity `4`: `b_g(σ) = (σ + 1)(σ + 3)(σ + 5)`. -/
theorem quatPoly_bFunction : bFunction quatPoly = (X + 1) * (X + 3) * (X + 5) := by
  have hm : ((X + 1) * (X + 3) * (X + 5) : ℂ[X]).Monic := by
    have e1 : (X + 1 : ℂ[X]) = X + C 1 := by simp
    have e3 : (X + 3 : ℂ[X]) = X + C 3 := by rw [map_ofNat]
    have e5 : (X + 5 : ℂ[X]) = X + C 5 := by rw [map_ofNat]
    rw [e1, e3, e5]
    exact ((Polynomial.monic_X_add_C 1).mul (Polynomial.monic_X_add_C 3)).mul
      (Polynomial.monic_X_add_C 5)
  rw [bFunction, monicGenerator, quatPoly_bernsteinIdeal]
  refine Eq.trans ?_ hm.normalize_eq_self
  refine (normalize_eq_normalize_iff_associated.2 ?_)
  exact Ideal.span_singleton_eq_span_singleton.1 (Ideal.span_singleton_generator _)

/-- Eqs. (26) and (28) for `J₃(ℍ)`: `b_g` is the polynomial of eq. (26) for the step `h = 2` and the
rank `N = 3`, so that `b_g(σ) = -R_{3,2}(-σ - 1)`. The cubic is an example for Corollary 6.2. -/
theorem quatPoly_compat : bFunction quatPoly = detBPoly 2 3 ∧
    (fun u => (bFunction quatPoly).eval u) =ᶠ[Filter.codiscrete ℂ]
      fun u => (-1) ^ 3 * shiftQ 2 3 (-1 * u + -1) := by
  have h1 : bFunction quatPoly = detBPoly 2 3 := by
    rw [quatPoly_bFunction]
    refine Polynomial.funext fun s => ?_
    simp only [detBPoly, Finset.prod_range_succ, Finset.prod_range_zero, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, one_mul,
      Polynomial.eval_ofNat]
    push_cast
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  exact_mod_cast detBPoly_eq (h := 2) two_pos 3

/-- Proposition 6.4, eq. (29): `b_f(σ) = b_g(σ) = (σ + 1)(σ + 3)(σ + 5)` for the cubics `f` of
`J₃(𝕊)` and `g` of `J₃(ℍ)`. -/
theorem sextPoly_bFunction_eq : bFunction sextPoly = bFunction quatPoly ∧
    bFunction quatPoly = (X + 1) * (X + 3) * (X + 5) :=
  ⟨sextPoly_bFunction, quatPoly_bFunction⟩

/-- Proposition 6.4, last sentence: the `b`-function of the sextonionic cubic is not
`(σ + 1)(σ + 4)(σ + 7)`, the polynomial of eq. (26) for the formal multiplicity `d = 6`. -/
theorem sextPoly_bFunction_ne : bFunction sextPoly ≠ detBPoly 3 3 := fun h => by
  have h1 := congrArg (Polynomial.eval (-4)) h
  rw [sextPoly_bFunction_eq.1, sextPoly_bFunction_eq.2, (detBPoly_eval_three (-4)).2] at h1
  norm_num at h1

end GindikinRank
