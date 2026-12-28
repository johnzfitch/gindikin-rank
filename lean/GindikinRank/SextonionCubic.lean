/-
"The Barnes--Gindikin Symbol at Fractional Rank", Proposition 6.4: the determinantal cubics of
`J₃(𝕊)`, `𝕊` the sextonions, and of `J₃(ℍ)`, `ℍ` the quaternions, over `ℂ`, and `b_f = b_g`. Remark
6.1: the radical of the first cubic form.

Over `ℂ` the quaternions are the `2 × 2` matrices with conjugation `adj`, trace `tr` and norm
`det`. The split octonions are the pairs `(a, b)` of such matrices with the product
`(a, b)(c, d) = (ac + adj(d) b, da + b adj(c))`. The sextonions are the pairs in which the second
row of `b` is zero. They are written here as `(a, u)`, `u` a row vector, with the product
`(a, u)(c, v) = (ac, v a + u adj(c))`, and `sextToOct_mul` says that this is the product of the
octonions. The `u` form the two-dimensional ideal `N = ℍ^⊥` of the paper, with `N · N = 0`.
-/
import GindikinRank.LinearQuotient
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

namespace GindikinRank

open Matrix

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The split quaternions over `R`. -/
abbrev Quat (R : Type*) := Matrix (Fin 2) (Fin 2) R

/-- The product of the split octonions, on pairs of split quaternions. -/
def octMul (x y : Quat R × Quat R) : Quat R × Quat R :=
  (x.1 * y.1 + y.2.adjugate * x.2, y.2 * x.1 + x.2 * y.1.adjugate)

/-- The norm `n(a, b) = det a - det b` of the split octonions is multiplicative. -/
theorem octNorm_mul (x y : Quat R × Quat R) :
    (octMul x y).1.det - (octMul x y).2.det =
      (x.1.det - x.2.det) * (y.1.det - y.2.det) := by
  simp only [octMul, adjugate_fin_two, det_fin_two, Matrix.add_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The sextonions over `R`, as a module: pairs of a quaternion and a vector in `N`. -/
abbrev Sext (R : Type*) := Quat R × (Fin 2 → R)

/-- The product of the sextonions. -/
def sextMul (x y : Sext R) : Sext R := (x.1 * y.1, y.2 ᵥ* x.1 + x.2 ᵥ* y.1.adjugate)

/-- The norm of a sextonion: `n(q + η) = n(q)`. -/
def sextNorm (x : Sext R) : R := x.1.det

/-- The trace of a sextonion: `t(q + η) = t(q)`. -/
def sextTrace (x : Sext R) : R := x.1.trace

/-- The embedding of the sextonions in the split octonions. -/
def sextToOct (x : Sext R) : Quat R × Quat R := (x.1, Matrix.of ![x.2, 0])

/-- The sextonions are a subalgebra of the split octonions. -/
theorem sextToOct_mul (x y : Sext R) :
    sextToOct (sextMul x y) = octMul (sextToOct x) (sextToOct y) := by
  refine Prod.ext ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sextToOct, sextMul, octMul, Matrix.mul_apply, adjugate_fin_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sextToOct, sextMul, octMul, adjugate_fin_two]

/-- The norm of the sextonions is multiplicative. -/
theorem sextNorm_mul (x y : Sext R) : sextNorm (sextMul x y) = sextNorm x * sextNorm y := by
  rw [sextNorm, sextMul, det_mul, sextNorm, sextNorm]

/-- The orthogonal space of the quaternions in the sextonions, for the polar form of the norm, is
`N = {(0, u)}`. -/
theorem sext_perp (x : Sext R) :
    (∀ a : Quat R, sextNorm (x + (a, 0)) - sextNorm x - sextNorm (a, 0) = 0) ↔ x.1 = 0 := by
  constructor
  · intro h
    have h1 := h !![0, 0; 0, 1]
    have h2 := h !![1, 0; 0, 0]
    have h3 := h !![0, 1; 0, 0]
    have h4 := h !![0, 0; 1, 0]
    simp only [sextNorm, det_fin_two, Prod.fst_add, Matrix.add_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      at h1 h2 h3 h4
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.zero_apply]
    · linear_combination h1
    · linear_combination -h4
    · linear_combination -h3
    · linear_combination h2
  · intro h a
    simp [sextNorm, h]

/-- The ideal `N` has square zero. -/
theorem sext_radical (u v : Fin 2 → R) : sextMul (0, u) (0, v) = 0 := by
  refine Prod.ext ?_ ?_
  · simp [sextMul]
  · ext i
    fin_cases i <;> simp [sextMul]

/-- The determinant of `J₃(ℍ)`: `x₁x₂x₃ - ∑ x_i n(a_i) + t((a₁a₂)a₃)`. -/
def quatCubic (x : Fin 3 → R) (a : Fin 3 → Quat R) : R :=
  x 0 * x 1 * x 2 - ∑ i, x i * (a i).det + (a 0 * a 1 * a 2).trace

/-- The determinant of `J₃(𝕊)`: `x₁x₂x₃ - ∑ x_i n(a_i) + t((a₁a₂)a₃)`. -/
def sextCubic (x : Fin 3 → R) (a : Fin 3 → Sext R) : R :=
  x 0 * x 1 * x 2 - ∑ i, x i * sextNorm (a i) + sextTrace (sextMul (sextMul (a 0) (a 1)) (a 2))

/-- The coordinates on `J₃(ℍ)`, of dimension 15. -/
abbrev QuatIdx := Fin 3 ⊕ Fin 3 × Fin 2 × Fin 2

/-- The coordinates on `J₃(𝕊)`, of dimension 21: those of `J₃(ℍ)` and six more. -/
abbrev SextIdx := QuatIdx ⊕ Fin 3 × Fin 2

/-- The quaternionic cubic `g`, as a polynomial in 15 variables. -/
noncomputable def quatPoly : MvPolynomial QuatIdx ℂ :=
  quatCubic (fun i => MvPolynomial.X (.inl i))
    fun i => Matrix.of fun j k => MvPolynomial.X (.inr (i, j, k))

/-- The sextonionic cubic `f`, as a polynomial in 21 variables. -/
noncomputable def sextPoly : MvPolynomial SextIdx ℂ :=
  sextCubic (fun i => MvPolynomial.X (.inl (.inl i)))
    fun i => (Matrix.of fun j k => MvPolynomial.X (.inl (.inr (i, j, k))),
      fun j => MvPolynomial.X (.inr (i, j)))

/-- The quotient map `π : J₃(𝕊) → J₃(ℍ)` in coordinates. It forgets the six coordinates in
`A₃(ℍ^⊥)`. -/
def sextQuot : (SextIdx → ℂ) →ₗ[ℂ] (QuatIdx → ℂ) := LinearMap.funLeft ℂ ℂ Sum.inl

/-- `J₃(ℍ)` has dimension 15 and `J₃(𝕊)` has dimension 21. -/
theorem card_idx : Fintype.card QuatIdx = 15 ∧ Fintype.card SextIdx = 21 := by decide

/-- Proposition 6.4: `f = g ∘ π`. -/
theorem sextCubic_eq (x : Fin 3 → R) (a : Fin 3 → Sext R) :
    sextCubic x a = quatCubic x fun i => (a i).1 := rfl

/-- Proposition 6.4: `f = g ∘ π`, for the polynomials. -/
theorem sextPoly_eval (x : SextIdx → ℂ) :
    MvPolynomial.eval x sextPoly = MvPolynomial.eval (sextQuot x) quatPoly := by
  simp [sextPoly, quatPoly, sextCubic_eq, quatCubic, sextQuot, det_fin_two, trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]

/-- Proposition 6.4: the sextonionic cubic has the `b`-function of the quaternionic cubic. The value
of the latter is in `QuaternionicCubic.lean`. -/
theorem sextPoly_bFunction : bFunction sextPoly = bFunction quatPoly :=
  bFunction_comp_surjective sextQuot (LinearMap.funLeft_surjective_of_injective _ _ _
    Sum.inl_injective) one_ne_zero fun x => by rw [one_mul, sextPoly_eval]

/-! ### The radical of the cubic form -/

/-- The full polarization of a cubic form. -/
def polarCubic {M : Type*} [AddCommGroup M] (N : M → R) (u v w : M) : R :=
  N (u + v + w) - N (u + v) - N (u + w) - N (v + w) + N u + N v + N w

/-- Remark 6.1: the radical of the polarized cubic of `J₃(𝕊)` is the space `A₃(ℍ^⊥)` of the elements
with zero diagonal and entries in `N`, the kernel of `π`. -/
theorem sextCubic_radical (x : Fin 3 → R) (a : Fin 3 → Sext R) :
    (∀ v w : (Fin 3 → R) × (Fin 3 → Sext R),
      polarCubic (fun p => sextCubic p.1 p.2) (x, a) v w = 0) ↔
        x = 0 ∧ ∀ i, (a i).1 = 0 := by
  constructor
  · intro h
    -- test vectors: `e_i` on the diagonal, and one entry
    have h1 : ∀ i, polarCubic (fun p : (Fin 3 → R) × (Fin 3 → Sext R) => sextCubic p.1 p.2) (x, a)
        (Pi.single (i + 1) 1, 0) (Pi.single (i + 2) 1, 0) = x i := fun i => by
      fin_cases i <;> simp [polarCubic, sextCubic_eq, quatCubic, det_fin_two, trace_fin_two,
        Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    have h2 : ∀ i (b : Quat R), polarCubic (fun p : (Fin 3 → R) × (Fin 3 → Sext R) =>
        sextCubic p.1 p.2) (x, a) (Pi.single i 1, 0) (0, Pi.single i (b, 0)) =
          (a i).1 0 1 * b 1 0 + (a i).1 1 0 * b 0 1 - (a i).1 0 0 * b 1 1 -
            (a i).1 1 1 * b 0 0 := fun i b => by
      fin_cases i <;> simp [polarCubic, sextCubic_eq, quatCubic, det_fin_two, trace_fin_two,
        Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    refine ⟨funext fun i => (h1 i).symm.trans (h _ _), fun i => ?_⟩
    have h3 := fun b => (h2 i b).symm.trans (h _ _)
    have b00 := h3 !![1, 0; 0, 0]
    have b01 := h3 !![0, 1; 0, 0]
    have b10 := h3 !![0, 0; 1, 0]
    have b11 := h3 !![0, 0; 0, 1]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at b00 b01 b10 b11
    ext j k
    fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.zero_apply]
    · linear_combination -b11
    · linear_combination b10
    · linear_combination b01
    · linear_combination -b00
  · rintro ⟨rfl, h⟩ v w
    have h1 : ∀ v : (Fin 3 → R) × (Fin 3 → Sext R),
        sextCubic (0 + v.1) (a + v.2) = sextCubic v.1 v.2 := fun v => by
      simp [sextCubic_eq, h]
    have h2 : sextCubic (0 : Fin 3 → R) a = 0 := by
      simp [sextCubic_eq, h, quatCubic]
    have h3 := h1 (v + w)
    simp only [polarCubic, add_assoc, Prod.fst_add, Prod.snd_add] at h1 h3 ⊢
    rw [h3, h1, h1, h2]
    ring

end GindikinRank
