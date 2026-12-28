/-
"The Barnes--Gindikin Symbol at Fractional Rank", eq. (26) for the Albert algebra `J₃(𝕆)`: the
determinant as a polynomial in 27 variables.

Over `ℂ` the octonions are the pairs of `2 × 2` matrices with the product `octMul` and the norm
`det a - det b` of `SextonionCubic.lean`. The determinant is the cubic form
`x₀x₁x₂ - ∑ x_i n(a_i) + t((a₀a₁)a₂)` in 27 variables, with 45 terms. This file shows that it is its
own dual cubic form. `GindikinRank.AlbertCubic` deduces the `b`-function.
-/
import GindikinRank.CubicTerms
import GindikinRank.SextonionCubic

namespace GindikinRank

/-! ### The determinant of the Albert algebra -/

section Oct

variable {R : Type*} [CommRing R]

/-- The norm `det a - det b` of a split octonion. -/
def octNorm (x : Quat R × Quat R) : R := x.1.det - x.2.det

/-- The trace of a split octonion. -/
def octTrace (x : Quat R × Quat R) : R := x.1.trace

/-- The conjugate `(adj a, -b)` of a split octonion. -/
def octConj (x : Quat R × Quat R) : Quat R × Quat R := (x.1.adjugate, -x.2)

/-- `x x̄ = n(x)`, and the trace is `x + x̄`. -/
theorem octMul_conj (x : Quat R × Quat R) : octMul x (octConj x) = (octNorm x • 1, 0) ∧
    x + octConj x = (octTrace x • 1, 0) := by
  constructor
  · refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [octMul, octConj, octNorm, Matrix.mul_apply, Matrix.adjugate_fin_two,
        Matrix.det_fin_two, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        Fin.sum_univ_two] <;>
      simp <;> ring
  · refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [octConj, octTrace, Matrix.adjugate_fin_two, Matrix.trace_fin_two, add_comm]

/-- The determinant of the Albert algebra `J₃(𝕆)`: `x₀x₁x₂ - ∑ x_i n(a_i) + t((a₀a₁)a₂)`. -/
def albertCubic (x : Fin 3 → R) (a : Fin 3 → Quat R × Quat R) : R :=
  x 0 * x 1 * x 2 - ∑ i, x i * octNorm (a i) + octTrace (octMul (octMul (a 0) (a 1)) (a 2))

end Oct

/-- The coordinates on the Albert algebra, of dimension 27: three on the diagonal, and for each of
the three octonions the entries of two `2 × 2` matrices. -/
abbrev AlbertIdx := Fin 3 ⊕ Fin 3 × Fin 2 × Fin 2 × Fin 2

/-- A split octonion with given coordinates. -/
def octOf {R : Type*} (f : Fin 2 × Fin 2 × Fin 2 → R) : Quat R × Quat R :=
  (Matrix.of fun j k => f (0, j, k), Matrix.of fun j k => f (1, j, k))

/-- The coordinates of a split octonion. -/
def octCoord {R : Type*} (x : Quat R × Quat R) (p : Fin 2 × Fin 2 × Fin 2) : R :=
  if p.1 = 0 then x.1 p.2.1 p.2.2 else x.2 p.2.1 p.2.2

/-- The determinant of the Albert algebra, as a polynomial in 27 variables. -/
noncomputable def albertPoly : MvPolynomial AlbertIdx ℂ :=
  albertCubic (fun i => MvPolynomial.X (.inl i))
    fun i => octOf fun p => MvPolynomial.X (.inr (i, p))

/-- The 45 terms of the determinant. -/
def albertTerms : List (ℤ × AlbertIdx × AlbertIdx × AlbertIdx) :=
  [(1, .inl 0, .inl 1, .inl 2), (-1, .inl 0, .inr (0, 0, 0, 0), .inr (0, 0, 1, 1)),
    (1, .inl 0, .inr (0, 0, 0, 1), .inr (0, 0, 1, 0)),
    (1, .inl 0, .inr (0, 1, 0, 0), .inr (0, 1, 1, 1)),
    (-1, .inl 0, .inr (0, 1, 0, 1), .inr (0, 1, 1, 0)),
    (-1, .inl 1, .inr (1, 0, 0, 0), .inr (1, 0, 1, 1)),
    (1, .inl 1, .inr (1, 0, 0, 1), .inr (1, 0, 1, 0)),
    (1, .inl 1, .inr (1, 1, 0, 0), .inr (1, 1, 1, 1)),
    (-1, .inl 1, .inr (1, 1, 0, 1), .inr (1, 1, 1, 0)),
    (-1, .inl 2, .inr (2, 0, 0, 0), .inr (2, 0, 1, 1)),
    (1, .inl 2, .inr (2, 0, 0, 1), .inr (2, 0, 1, 0)),
    (1, .inl 2, .inr (2, 1, 0, 0), .inr (2, 1, 1, 1)),
    (-1, .inl 2, .inr (2, 1, 0, 1), .inr (2, 1, 1, 0)),
    (1, .inr (0, 0, 0, 0), .inr (1, 0, 0, 0), .inr (2, 0, 0, 0)),
    (1, .inr (1, 1, 1, 1), .inr (0, 1, 0, 0), .inr (2, 0, 0, 0)),
    (1, .inr (2, 1, 1, 1), .inr (1, 1, 0, 0), .inr (0, 0, 0, 0)),
    (1, .inr (2, 1, 1, 1), .inr (0, 1, 0, 0), .inr (1, 0, 1, 1)),
    (1, .inr (0, 0, 0, 0), .inr (1, 0, 0, 1), .inr (2, 0, 1, 0)),
    (1, .inr (1, 1, 1, 1), .inr (0, 1, 0, 1), .inr (2, 0, 1, 0)),
    (1, .inr (2, 1, 1, 1), .inr (1, 1, 0, 1), .inr (0, 0, 1, 0)),
    (-1, .inr (2, 1, 1, 1), .inr (0, 1, 0, 1), .inr (1, 0, 1, 0)),
    (1, .inr (0, 0, 0, 1), .inr (1, 0, 1, 0), .inr (2, 0, 0, 0)),
    (-1, .inr (1, 1, 0, 1), .inr (0, 1, 1, 0), .inr (2, 0, 0, 0)),
    (-1, .inr (2, 1, 0, 1), .inr (1, 1, 1, 0), .inr (0, 0, 0, 0)),
    (-1, .inr (2, 1, 0, 1), .inr (0, 1, 1, 0), .inr (1, 0, 1, 1)),
    (1, .inr (0, 0, 0, 1), .inr (1, 0, 1, 1), .inr (2, 0, 1, 0)),
    (-1, .inr (1, 1, 0, 1), .inr (0, 1, 1, 1), .inr (2, 0, 1, 0)),
    (-1, .inr (2, 1, 0, 1), .inr (1, 1, 1, 1), .inr (0, 0, 1, 0)),
    (1, .inr (2, 1, 0, 1), .inr (0, 1, 1, 1), .inr (1, 0, 1, 0)),
    (1, .inr (0, 0, 1, 0), .inr (1, 0, 0, 0), .inr (2, 0, 0, 1)),
    (-1, .inr (1, 1, 1, 0), .inr (0, 1, 0, 0), .inr (2, 0, 0, 1)),
    (-1, .inr (2, 1, 1, 0), .inr (1, 1, 0, 0), .inr (0, 0, 0, 1)),
    (1, .inr (2, 1, 1, 0), .inr (0, 1, 0, 0), .inr (1, 0, 0, 1)),
    (1, .inr (0, 0, 1, 0), .inr (1, 0, 0, 1), .inr (2, 0, 1, 1)),
    (-1, .inr (1, 1, 1, 0), .inr (0, 1, 0, 1), .inr (2, 0, 1, 1)),
    (-1, .inr (2, 1, 1, 0), .inr (1, 1, 0, 1), .inr (0, 0, 1, 1)),
    (-1, .inr (2, 1, 1, 0), .inr (0, 1, 0, 1), .inr (1, 0, 0, 0)),
    (1, .inr (0, 0, 1, 1), .inr (1, 0, 1, 0), .inr (2, 0, 0, 1)),
    (1, .inr (1, 1, 0, 0), .inr (0, 1, 1, 0), .inr (2, 0, 0, 1)),
    (1, .inr (2, 1, 0, 0), .inr (1, 1, 1, 0), .inr (0, 0, 0, 1)),
    (-1, .inr (2, 1, 0, 0), .inr (0, 1, 1, 0), .inr (1, 0, 0, 1)),
    (1, .inr (0, 0, 1, 1), .inr (1, 0, 1, 1), .inr (2, 0, 1, 1)),
    (1, .inr (1, 1, 0, 0), .inr (0, 1, 1, 1), .inr (2, 0, 1, 1)),
    (1, .inr (2, 1, 0, 0), .inr (1, 1, 1, 1), .inr (0, 0, 1, 1)),
    (1, .inr (2, 1, 0, 0), .inr (0, 1, 1, 1), .inr (1, 0, 0, 0))]

/-- A numbering of the coordinates. -/
def albertCode : AlbertIdx → ℕ
  | .inl i => i
  | .inr (i, h, j, k) => 3 + 8 * i + 4 * h + 2 * j + k

lemma albertCode_injective : Function.Injective albertCode := by decide

lemma cubicOf_albertTerms : cubicOf albertTerms = albertPoly := by
  simp only [cubicOf, albertTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    zsmul_eq_mul, albertPoly, albertCubic, octOf, octNorm, octTrace, octMul,
    Matrix.adjugate_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one, Int.cast_neg]
  ring

lemma albert_second : ∀ i, vanishes albertCode (secondTerms albertCode albertTerms 5 i) = true := by
  decide +kernel

lemma albert_adjoint_diag : ∀ i : Fin 3,
    vanishesKey (adjointTerms albertCode albertTerms (.inl i)) = true := by
  decide +kernel

lemma albert_adjoint_zero : ∀ p : Fin 2 × Fin 2 × Fin 2,
    vanishesKey (adjointTerms albertCode albertTerms (.inr (0, p))) = true := by
  decide +kernel

lemma albert_adjoint_one : ∀ p : Fin 2 × Fin 2 × Fin 2,
    vanishesKey (adjointTerms albertCode albertTerms (.inr (1, p))) = true := by
  decide +kernel

lemma albert_adjoint_two : ∀ p : Fin 2 × Fin 2 × Fin 2,
    vanishesKey (adjointTerms albertCode albertTerms (.inr (2, p))) = true := by
  decide +kernel

lemma albert_adjoint (i : AlbertIdx) :
    vanishesKey (adjointTerms albertCode albertTerms i) = true := by
  rcases i with i | ⟨i, p⟩
  · exact albert_adjoint_diag i
  · fin_cases i
    · exact albert_adjoint_zero p
    · exact albert_adjoint_one p
    · exact albert_adjoint_two p

/-- The determinant of the Albert algebra is its own dual cubic form. -/
theorem albertPoly_isDualCubic :
    IsDualCubic albertPoly (derivTerms albertCode albertTerms) 5 := by
  rw [← cubicOf_albertTerms]
  exact isDualCubic_cubicOf albertCode_injective _ (by decide) albert_second albert_adjoint

end GindikinRank
