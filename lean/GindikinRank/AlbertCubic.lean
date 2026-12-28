/-
"The Barnes--Gindikin Symbol at Fractional Rank", eq. (26) for the Albert algebra `J₃(𝕆)`, of rank
`3` and multiplicity `8`: the `b`-function of the determinant is `(σ + 1)(σ + 5)(σ + 9)`. The paper
quotes this value from Kimura's table.

The determinant is its own dual cubic form (`GindikinRank.AlbertTerms`), which gives an operator for
`(σ + 1)(σ + 5)(σ + 9)` and the root `-9`. The root `-5` comes from the points of rank `1`, where
the determinant is `t` times a quadratic form in 10 variables.
-/
import GindikinRank.AlbertTerms
import GindikinRank.QuadricRoots

namespace GindikinRank

open Polynomial (C X)
open scoped Polynomial

/-! ### The points of rank `1` -/

/-- The variables near the element `t e₀`: the entry `x₀ = t`, the octonions `a₁` and `a₂`, which
are multiples of `t`, and the 10 variables `x₁`, `x₂`, `a₀`. -/
def albertSplit : AlbertIdx →
    Option (Fin 2 × Fin 2 × Fin 2 × Fin 2) ⊕ (Fin 2 ⊕ Fin 2 × Fin 2 × Fin 2)
  | .inl i => Fin.cases (.inl none) (fun j => .inr (.inl j)) i
  | .inr (i, p) => Fin.cases (.inr (.inr p)) (fun j => .inl (some (j, p))) i

lemma albertSplit_diag_zero : albertSplit (.inl 0) = .inl none := rfl

lemma albertSplit_diag_one : albertSplit (.inl 1) = .inr (.inl 0) := rfl

lemma albertSplit_diag_two : albertSplit (.inl 2) = .inr (.inl 1) := rfl

lemma albertSplit_zero (p : Fin 2 × Fin 2 × Fin 2) : albertSplit (.inr (0, p)) = .inr (.inr p) :=
  rfl

lemma albertSplit_one (p : Fin 2 × Fin 2 × Fin 2) :
    albertSplit (.inr (1, p)) = .inl (some (0, p)) := rfl

lemma albertSplit_two (p : Fin 2 × Fin 2 × Fin 2) :
    albertSplit (.inr (2, p)) = .inl (some (1, p)) := rfl

/-- The quadratic form `y₀ y₁ - n(b)` in 10 variables. -/
noncomputable def albertForm : MvPolynomial (Fin 2 ⊕ Fin 2 × Fin 2 × Fin 2) ℂ :=
  MvPolynomial.X (.inl 0) * MvPolynomial.X (.inl 1) -
    octNorm (octOf fun p => MvPolynomial.X (.inr p))

/-- The involution `k ↦ k*` for this form. -/
def albertDual : Fin 2 ⊕ Fin 2 × Fin 2 × Fin 2 → Fin 2 ⊕ Fin 2 × Fin 2 × Fin 2
  | .inl i => .inl (i + 1)
  | .inr (h, j, k) => .inr (h, j + 1, k + 1)

/-- The signs `w_k` for this form. -/
def albertSign : Fin 2 ⊕ Fin 2 × Fin 2 × Fin 2 → ℤ
  | .inl _ => 1
  | .inr (h, j, k) => if h = 0 then (if j = k then -1 else 1) else if j = k then 1 else -1

lemma albertForm_isWeightedQuadric :
    IsWeightedQuadric albertForm albertDual (fun k => (albertSign k : ℂ)) 1 := by
  have h1 : ∀ k, MvPolynomial.pderiv k albertForm =
      MvPolynomial.C (albertSign k : ℂ) * MvPolynomial.X (albertDual k) := by
    rintro (i | ⟨h, j, k⟩)
    · fin_cases i <;> simp [albertForm, octNorm, octOf, Matrix.det_fin_two, albertSign, albertDual,
        MvPolynomial.pderiv_X]
    · fin_cases h <;> fin_cases j <;> fin_cases k <;>
        simp [albertForm, octNorm, octOf, Matrix.det_fin_two, albertSign, albertDual,
          MvPolynomial.pderiv_X]
  refine ⟨h1, by decide, fun k => ?_, fun k => ?_, ?_⟩
  · have h2 : ∀ k, albertSign (albertDual k) = albertSign k := by decide
    rw [h2]
  · have h2 : ∀ k, albertSign k ^ 2 = 1 := by decide
    exact_mod_cast h2 k
  · simp only [h1]
    simp [albertForm, octNorm, octOf, Matrix.det_fin_two, albertSign, albertDual,
      Fintype.sum_sum_type, Fintype.sum_prod_type]
    ring

/-- The shifts of the 10 variables: `x₁ = y₀ + t n(α₂)`, `x₂ = y₁ + t n(α₁)` and
`a₀ = b + t conj(α₁α₂)`, for `a₁ = t α₁` and `a₂ = t α₂`. -/
noncomputable def albertShift :
    Fin 2 ⊕ Fin 2 × Fin 2 × Fin 2 → MvPolynomial (Option (Fin 2 × Fin 2 × Fin 2 × Fin 2)) ℂ
  | .inl i => MvPolynomial.X none * octNorm (octOf fun p => MvPolynomial.X (some (i + 1, p)))
  | .inr p => MvPolynomial.X none *
      octCoord (octConj (octMul (octOf fun p => MvPolynomial.X (some (0, p)))
        (octOf fun p => MvPolynomial.X (some (1, p))))) p

/-- The identity behind the substitution: near `t e₀` the determinant is `t (y₀ y₁ - n(b))`. -/
lemma albertCubic_local {R : Type*} [CommRing R] (t y₀ y₁ : R)
    (b α₁ α₂ : Fin 2 × Fin 2 × Fin 2 → R) (x : Fin 3 → R) (a : Fin 3 → Quat R × Quat R)
    (h0 : x 0 = t)
    (h1 : x 1 = y₀ + t * octNorm (octOf α₂)) (h2 : x 2 = y₁ + t * octNorm (octOf α₁))
    (h3 : a 0 = octOf fun p => b p + t * octCoord (octConj (octMul (octOf α₁) (octOf α₂))) p)
    (h4 : a 1 = octOf fun p => t * α₁ p) (h5 : a 2 = octOf fun p => t * α₂ p) :
    albertCubic x a = t * (y₀ * y₁ - octNorm (octOf b)) := by
  simp only [albertCubic, Fin.sum_univ_three, h0, h1, h2, h3, h4, h5]
  simp only [octOf, octNorm, octTrace, octMul, octConj, octCoord, Matrix.adjugate_fin_two,
    Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ite_true, one_ne_zero, ite_false]
  ring

lemma map_albertCubic {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (φ : F) (x : Fin 3 → R)
    (a : Fin 3 → Fin 2 × Fin 2 × Fin 2 → R) : φ (albertCubic x fun i => octOf (a i)) =
      albertCubic (fun i => φ (x i)) fun i => octOf fun p => φ (a i p) := by
  simp only [albertCubic, octOf, octNorm, octTrace, octMul, Matrix.adjugate_fin_two,
    Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_sub, map_mul, map_neg]

lemma map_octNorm {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a : Fin 2 × Fin 2 × Fin 2 → R) :
    φ (octNorm (octOf a)) = octNorm (octOf fun p => φ (a p)) := by
  simp only [octOf, octNorm, Matrix.det_fin_two, Matrix.of_apply, map_sub, map_mul]

lemma map_octCoord_conj_mul {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b : Fin 2 × Fin 2 × Fin 2 → R) (p : Fin 2 × Fin 2 × Fin 2) :
    φ (octCoord (octConj (octMul (octOf a) (octOf b))) p) =
      octCoord (octConj (octMul (octOf fun p => φ (a p)) (octOf fun p => φ (b p)))) p := by
  obtain ⟨h, j, k⟩ := p
  fin_cases h <;> fin_cases j <;> fin_cases k <;>
    simp only [octOf, octMul, octConj, octCoord, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Matrix.add_apply, Matrix.neg_apply, Fin.sum_univ_two] <;>
    simp

/-- `-5` is a root of every element of the Bernstein ideal. -/
lemma albertPoly_eval_five {b : ℂ[X]} (hb : b ∈ bernsteinIdeal albertPoly) : b.eval (-5) = 0 := by
  have h := eval_neg_of_local albertForm_isWeightedQuadric one_ne_zero (f := albertPoly) albertSplit
    (by decide) albertShift ?_ hb
  · norm_num [Fintype.card_sum, Fintype.card_prod] at h
    exact h
  · rw [albertPoly, map_albertCubic]
    rw [albertCubic_local (R := MvPolynomial (Fin 2 ⊕ Fin 2 × Fin 2 × Fin 2)
        (MvPolynomial (Option (Fin 2 × Fin 2 × Fin 2 × Fin 2)) ℂ))
      (MvPolynomial.C (MvPolynomial.X none)) (MvPolynomial.X (.inl 0))
      (MvPolynomial.X (.inl 1)) (fun p => MvPolynomial.X (.inr p))
      (fun p => MvPolynomial.C (MvPolynomial.X (some (0, p))))
      (fun p => MvPolynomial.C (MvPolynomial.X (some (1, p))))]
    · rw [albertForm, map_sub, map_mul, map_octNorm]
      simp only [MvPolynomial.map_X]
    · simp [localSub, albertSplit_diag_zero]
    · simp [localSub, albertSplit_diag_one, albertShift, map_octNorm]
    · simp [localSub, albertSplit_diag_two, albertShift, map_octNorm]
    · simp [localSub, albertSplit_zero, albertShift, map_octCoord_conj_mul]
    · simp [localSub, albertSplit_one]
    · simp [localSub, albertSplit_two]

/-! ### The value of the `b`-function -/

lemma albertPoly_ne_zero : albertPoly ≠ 0 ∧ ¬ IsUnit albertPoly := by
  constructor
  · intro h
    have := congrArg (MvPolynomial.eval (Sum.elim (fun _ => (1 : ℂ)) fun _ => 0)) h
    rw [← cubicOf_albertTerms] at this
    simp [cubicOf, albertTerms] at this
  · intro h
    have := (h.map (MvPolynomial.constantCoeff (R := ℂ))).ne_zero
    exact this albertPoly_isDualCubic.coeff_zero

/-- Eq. (26) for the Albert algebra, of rank `3` and multiplicity `8`: the Bernstein ideal of the
determinant is generated by `(σ + 1)(σ + 5)(σ + 9)`, and this is the `b`-function. The paper quotes
it from Kimura. -/
theorem albertPoly_bFunction :
    bernsteinIdeal albertPoly = Ideal.span {(X + 1) * (X + 5) * (X + 9)} ∧
      bFunction albertPoly = (X + 1) * (X + 5) * (X + 9) := by
  have h1 := albertPoly_isDualCubic.mem_bernsteinIdeal (e := 9) (by decide) albertPoly_ne_zero.1
  rw [Nat.cast_ofNat, Nat.cast_ofNat] at h1
  have h2 := bFunction_eq_of_roots h1 (by norm_num) (by norm_num) (by norm_num)
    (fun p hp => eval_neg_one albertPoly_ne_zero.1 albertPoly_ne_zero.2 hp)
    (fun p hp => albertPoly_eval_five hp)
    (fun p hp => by simpa using
      albertPoly_isDualCubic.eval_neg (e := 9) (by decide) (by norm_num) (by norm_num) hp)
  rwa [map_ofNat, map_ofNat] at h2

/-- Eqs. (26) and (28) for the Albert algebra: the `b`-function is the polynomial of eq. (26) for
the step `h = 4` and the rank `N = 3`, so that `b(σ) = -R_{3,4}(-σ - 1)`. -/
theorem albertPoly_compat : bFunction albertPoly = detBPoly 4 3 ∧
    (fun u => (bFunction albertPoly).eval u) =ᶠ[Filter.codiscrete ℂ]
      fun u => (-1) ^ 3 * shiftQ 4 3 (-1 * u + -1) := by
  have h1 : bFunction albertPoly = detBPoly 4 3 := by
    rw [albertPoly_bFunction.2]
    refine Polynomial.funext fun s => ?_
    rw [(detBPoly_eval_three s).1]
    simp
  refine ⟨h1, ?_⟩
  rw [h1]
  exact_mod_cast detBPoly_eq (h := 4) four_pos 3

end GindikinRank
