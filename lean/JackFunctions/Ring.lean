/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3: the ring `Λ` of symmetric functions
and its scalar product with parameter `α`.

`Λ` is the polynomial ring in the power sums `p₁, p₂, …`. The variable `X k` is `p_{k+1}`. The
scalar product is `⟨p_ρ, p_σ⟩ = δ_{ρσ} z_ρ α^{ℓ(ρ)}` (Macdonald, *Symmetric Functions and Hall
Polynomials*, Ch. VI, Section 10). The file proves that it is symmetric and positive definite for
`α > 0`, and that multiplication by `p_l` is adjoint to `α l ∂/∂p_l`. The polynomial ring `Λ[w]`
carries the scalar product for which the powers of `w` are orthonormal over `Λ`.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace JackFunctions

open Finset MvPolynomial

/-- The ring `Λ` of symmetric functions, as the polynomial ring in the power sums. The variable
`X k` is `p_{k+1}`. -/
abbrev SymF := MvPolynomial ℕ ℝ

variable {α : ℝ}

/-! ### The scalar product -/

/-- `z_ρ α^{ℓ(ρ)}`, where `ρ` has `a k` parts equal to `k + 1`. -/
noncomputable def zNorm (α : ℝ) (a : ℕ →₀ ℕ) : ℝ :=
  a.prod fun k m => (m.factorial : ℝ) * (α * (k + 1)) ^ m

/-- The scalar product of `Λ` with `⟨p_ρ, p_σ⟩ = δ_{ρσ} z_ρ α^{ℓ(ρ)}`. -/
noncomputable def zForm (α : ℝ) : SymF →ₗ[ℝ] SymF →ₗ[ℝ] ℝ :=
  (basisMonomials ℕ ℝ).constr ℝ fun a => zNorm α a • lcoeff ℝ a

lemma zForm_monomial (α : ℝ) (a : ℕ →₀ ℕ) (r : ℝ) (g : SymF) :
    zForm α (monomial a r) g = r * zNorm α a * g.coeff a := by
  have h1 : (monomial a r : SymF) = r • basisMonomials ℕ ℝ a := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul, zForm, Module.Basis.constr_basis]
  simp [lcoeff, mul_assoc]

/-- The scalar product as a sum over the monomials in the power sums. -/
theorem zForm_apply (α : ℝ) (f g : SymF) :
    zForm α f g = ∑ a ∈ f.support, f.coeff a * g.coeff a * zNorm α a := by
  conv_lhs => rw [f.as_sum, map_sum, LinearMap.sum_apply]
  exact sum_congr rfl fun a _ => by rw [zForm_monomial]; ring

lemma zForm_comm (α : ℝ) (f g : SymF) : zForm α f g = zForm α g f := by
  classical
  have h1 : ∀ f g : SymF, zForm α f g =
      ∑ a ∈ f.support ∪ g.support, f.coeff a * g.coeff a * zNorm α a := fun f g => by
    rw [zForm_apply]
    refine sum_subset subset_union_left fun a _ ha => ?_
    rw [notMem_support_iff.1 ha]; ring
  rw [h1, h1, union_comm]
  exact sum_congr rfl fun a _ => by ring

lemma zNorm_pos (hα : 0 < α) (a : ℕ →₀ ℕ) : 0 < zNorm α a :=
  prod_pos fun _ _ => by positivity

lemma zForm_self_nonneg (hα : 0 < α) (f : SymF) : 0 ≤ zForm α f f := by
  rw [zForm_apply]
  exact sum_nonneg fun a _ => mul_nonneg (mul_self_nonneg _) (zNorm_pos hα a).le

/-- The scalar product is positive definite for `α > 0`. -/
theorem zForm_self_eq_zero (hα : 0 < α) {f : SymF} (h : zForm α f f = 0) : f = 0 := by
  rw [zForm_apply, sum_eq_zero_iff_of_nonneg fun a _ =>
    mul_nonneg (mul_self_nonneg _) (zNorm_pos hα a).le] at h
  by_contra h1
  obtain ⟨a, ha⟩ := support_nonempty.2 h1
  exact mul_ne_zero (mul_self_ne_zero.2 (mem_support_iff.1 ha)) (zNorm_pos hα a).ne' (h a ha)

lemma zForm_self_pos (hα : 0 < α) {f : SymF} (h : f ≠ 0) : 0 < zForm α f f :=
  lt_of_le_of_ne (zForm_self_nonneg hα f) fun h1 => h (zForm_self_eq_zero hα h1.symm)

lemma zNorm_add_single (α : ℝ) (a : ℕ →₀ ℕ) (k : ℕ) :
    zNorm α (Finsupp.single k 1 + a) = zNorm α a * ((a k + 1) * (α * (k + 1))) := by
  have h0 : ∀ i : ℕ, (Nat.factorial 0 : ℝ) * (α * (i + 1)) ^ 0 = 1 := by simp
  have h1 : (Finsupp.single k 1 + a).erase k = a.erase k := by
    ext i
    by_cases h : i = k
    · simp [h]
    · simp [Finsupp.erase_ne h]
  rw [zNorm, zNorm, ← Finsupp.mul_prod_erase' _ k _ h0, ← Finsupp.mul_prod_erase' a k _ h0, h1]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same]
  rw [add_comm 1 (a k), Nat.factorial_succ, pow_succ]
  push_cast
  ring

/-- Multiplication by `p_{k+1}` is adjoint to `α (k + 1) ∂/∂p_{k+1}`. -/
theorem zForm_X_mul (α : ℝ) (k : ℕ) (f g : SymF) :
    zForm α (X k * f) g = zForm α f ((α * (k + 1)) • pderiv k g) := by
  induction f using MvPolynomial.induction_on' with
  | monomial a r =>
    rw [X, monomial_mul_monomial, one_mul, zForm_monomial, zForm_monomial, zNorm_add_single,
      coeff_smul, coeff_pderiv, add_comm a, smul_eq_mul]
    ring
  | add p q hp hq => rw [mul_add, map_add, LinearMap.add_apply, hp, hq, map_add,
      LinearMap.add_apply]

/-! ### The scalar product of `Λ[w]` -/

/-- The scalar product of `Λ[w]` with `⟨w^i f, w^j g⟩ = δ_{ij} ⟨f, g⟩`. -/
noncomputable def wForm (α : ℝ) : Polynomial SymF →ₗ[ℝ] Polynomial SymF →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun i => (zForm α).compl₂ ((Polynomial.lcoeff SymF i).restrictScalars ℝ)

lemma wForm_monomial (α : ℝ) (i : ℕ) (f : SymF) (G : Polynomial SymF) :
    wForm α (Polynomial.monomial i f) G = zForm α f (G.coeff i) := by
  rw [wForm, Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp)]
  rfl

lemma wForm_C (α : ℝ) (f : SymF) (G : Polynomial SymF) :
    wForm α (Polynomial.C f) G = zForm α f (G.coeff 0) := wForm_monomial α 0 f G

lemma wForm_apply (α : ℝ) (F G : Polynomial SymF) :
    wForm α F G = ∑ i ∈ F.support, zForm α (F.coeff i) (G.coeff i) := by
  conv_lhs => rw [F.as_sum_support, map_sum, LinearMap.sum_apply]
  exact sum_congr rfl fun i _ => wForm_monomial α i _ G

lemma wForm_comm (α : ℝ) (F G : Polynomial SymF) : wForm α F G = wForm α G F := by
  classical
  have h1 : ∀ F G : Polynomial SymF, wForm α F G =
      ∑ i ∈ F.support ∪ G.support, zForm α (F.coeff i) (G.coeff i) := fun F G => by
    rw [wForm_apply]
    refine sum_subset subset_union_left fun i _ hi => ?_
    rw [Polynomial.notMem_support_iff.1 hi, map_zero, LinearMap.zero_apply]
  rw [h1, h1, union_comm]
  exact sum_congr rfl fun i _ => zForm_comm _ _ _

lemma wForm_self_nonneg (hα : 0 < α) (F : Polynomial SymF) : 0 ≤ wForm α F F := by
  rw [wForm_apply]
  exact sum_nonneg fun i _ => zForm_self_nonneg hα _

lemma wForm_self_eq_zero (hα : 0 < α) {F : Polynomial SymF} (h : wForm α F F = 0) : F = 0 := by
  rw [wForm_apply, sum_eq_zero_iff_of_nonneg fun i _ => zForm_self_nonneg hα _] at h
  refine Polynomial.ext fun i => ?_
  by_cases hi : i ∈ F.support
  · rw [zForm_self_eq_zero hα (h i hi), Polynomial.coeff_zero]
  · rw [Polynomial.notMem_support_iff.1 hi, Polynomial.coeff_zero]

/-- A linear operator on `Λ[w]` that is symmetric on the elements `w^i f` is symmetric. -/
lemma wForm_symm_of_monomial {T : Polynomial SymF →ₗ[ℝ] Polynomial SymF}
    (h : ∀ i f j g, wForm α (T (Polynomial.monomial i f)) (Polynomial.monomial j g) =
      wForm α (Polynomial.monomial i f) (T (Polynomial.monomial j g))) (F G : Polynomial SymF) :
    wForm α (T F) G = wForm α F (T G) := by
  induction F using Polynomial.induction_on' with
  | add F₁ F₂ h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2]
  | monomial i f =>
    induction G using Polynomial.induction_on' with
    | add G₁ G₂ h1 h2 => simp only [map_add, h1, h2]
    | monomial j g => exact h i f j g

end JackFunctions
