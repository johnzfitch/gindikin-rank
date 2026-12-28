/-
"The Barnes--Gindikin Symbol at Fractional Rank", Proposition 6.4: the step `b_f = b_g` for
`f = g ∘ π` up to a nonzero scalar, where `π` is a linear surjection.

With `M` the matrix of `π`, `B` a right inverse of `M` and `N = (B, 1 - BM)`, the substitution `N`
turns `g ∘ M` into `g` with irrelevant variables. So one inclusion comes from the substitution `M`,
and the other from the substitution `N` and Lemma 6.3.
-/
import GindikinRank.IrrelevantVariables
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace GindikinRank

open Polynomial (C X)
open scoped Polynomial

/-! ### Linear surjections and nonzero scalars -/

section Linear

variable {ι κ : Type*} [Fintype ι]

/-- The substitution `x_i ↦ ∑_j M_{ij} x_j` in the polynomials over `ℂ[σ]`. -/
noncomputable def linSub (M : Matrix κ ι ℂ) : PolyS κ →ₐ[ℂ[X]] PolyS ι :=
  MvPolynomial.aeval fun i => ∑ j, MvPolynomial.C (C (M i j)) * MvPolynomial.X j

lemma pderiv_linSub [Fintype κ] (M : Matrix κ ι ℂ) (j : ι) (p : PolyS κ) :
    MvPolynomial.pderiv j (linSub M p) =
      ∑ i, linSub M (MvPolynomial.pderiv i p) * MvPolynomial.C (C (M i j)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [linSub]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [map_add, map_add, add_mul]
  | mul_X p i hp =>
    have h1 : MvPolynomial.pderiv j (linSub M (MvPolynomial.X i)) =
        MvPolynomial.C (C (M i j)) := by
      rw [linSub, MvPolynomial.aeval_X, map_sum, Finset.sum_eq_single j]
      · rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_self, mul_one]
      · intro k _ hk
        rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne hk, mul_zero]
      · simp
    rw [map_mul, MvPolynomial.pderiv_mul, hp, h1]
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_eq_single i]
      · rw [MvPolynomial.pderiv_X_self, map_one, mul_one]
      · intro k _ hk
        rw [MvPolynomial.pderiv_X_of_ne hk.symm, map_zero, mul_zero, zero_mul]
      · simp

lemma linSub_linSub {ι' : Type*} [Fintype ι'] (M : Matrix κ ι ℂ) (N : Matrix ι ι' ℂ)
    (p : PolyS κ) : linSub N (linSub M p) = linSub (M * N) p := by
  have : (linSub N).comp (linSub M) = linSub (M * N) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [linSub, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_mul,
      MvPolynomial.algHom_C, Matrix.mul_apply, MvPolynomial.algebraMap_eq]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  exact AlgHom.congr_fun this p

lemma linSub_one [Fintype κ] [DecidableEq κ] (p : PolyS κ) : linSub (1 : Matrix κ κ ℂ) p = p := by
  have : linSub (1 : Matrix κ κ ℂ) = AlgHom.id _ _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [linSub, MvPolynomial.aeval_X, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [Matrix.one_apply_ne hj.symm]; simp
    · simp
  rw [this, AlgHom.id_apply]

/-- If `f = g ∘ M` with a matrix `M` that has a right inverse, then `B_g ⊆ B_f`. -/
lemma bernsteinIdeal_le_linSub [Finite κ] [DecidableEq κ] {M : Matrix κ ι ℂ} {B : Matrix ι κ ℂ}
    (hMB : M * B = 1) {g : MvPolynomial κ ℂ} {f : MvPolynomial ι ℂ}
    (hfg : linSub M (MvPolynomial.map C g) = MvPolynomial.map C f) :
    bernsteinIdeal g ≤ bernsteinIdeal f := by
  have := Fintype.ofFinite κ
  have hinj : Function.Injective (linSub M) := Function.LeftInverse.injective (g := linSub B)
    fun p => by rw [linSub_linSub, hMB, linSub_one]
  refine bernsteinIdeal_le hinj (fun i => ⟨Finsupp.equivFunOnFinite.symm fun j => C (B j i),
    fun p => ?_⟩) hfg
  rw [Finsupp.sum_fintype _ (fun j c => c • MvPolynomial.pderiv j (linSub M p))
    fun j => zero_smul _ _]
  simp only [Finsupp.coe_equivFunOnFinite_symm, pderiv_linSub, Finset.smul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ k, ∑ j, C (B j i) • (linSub M (MvPolynomial.pderiv k p) *
      MvPolynomial.C (C (M k j))) = linSub M (MvPolynomial.pderiv k p) *
        MvPolynomial.C (C ((M * B) k i)) := fun k => by
    rw [Matrix.mul_apply, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul, map_mul]; ring
  rw [Finset.sum_congr rfl fun k _ => h1 k, hMB, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    rw [Matrix.one_apply_ne hk]; simp
  · simp

lemma linSub_map (M : Matrix κ ι ℂ) {g : MvPolynomial κ ℂ} {f : MvPolynomial ι ℂ}
    (h : ∀ x, MvPolynomial.eval x f = MvPolynomial.eval (M.mulVec x) g) :
    linSub M (MvPolynomial.map C g) = MvPolynomial.map C f := by
  have h1 : f = MvPolynomial.aeval
      (fun i => ∑ j, MvPolynomial.C (M i j) * MvPolynomial.X j) g := by
    refine MvPolynomial.funext fun x => ?_
    have h2 : (MvPolynomial.eval x).comp ((MvPolynomial.aeval fun i => ∑ j,
        MvPolynomial.C (M i j) * MvPolynomial.X j : MvPolynomial κ ℂ →ₐ[ℂ] MvPolynomial ι ℂ) :
          MvPolynomial κ ℂ →+* MvPolynomial ι ℂ) = MvPolynomial.eval (M.mulVec x) := by
      refine MvPolynomial.ringHom_ext (fun a => by simp) fun i => ?_
      simp [Matrix.mulVec, dotProduct]
    rw [h, ← h2]
    rfl
  rw [h1]
  clear h1 h f
  induction g using MvPolynomial.induction_on with
  | C a => simp [linSub]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, map_mul, MvPolynomial.map_X, linSub, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, map_sum]
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.map_C]

omit [Fintype ι] in
lemma nabla_scalar {c : ℂ} (hc : c ≠ 0) (f : MvPolynomial ι ℂ) :
    diffOps (MvPolynomial.C c * f) = diffOps f ∧
      toFrac (MvPolynomial.C c * f) = algebraMap ℂ[X] (FracS ι) (C c) * toFrac f := by
  have h1 : toFrac (MvPolynomial.C c * f) = algebraMap ℂ[X] (FracS ι) (C c) * toFrac f := by
    rw [toFrac, map_mul, MvPolynomial.map_C, map_mul, toFrac,
      IsScalarTower.algebraMap_apply ℂ[X] (PolyS ι) (FracS ι), MvPolynomial.algebraMap_eq]
  have h2 : algebraMap ℂ[X] (FracS ι) (C c) ≠ 0 := by
    rw [ne_eq, FaithfulSMul.algebraMap_eq_zero_iff]
    exact Polynomial.C_ne_zero.2 hc
  refine ⟨?_, h1⟩
  have h3 : nabla (MvPolynomial.C c * f) = nabla f := by
    funext i
    have h4 : dFrac i (algebraMap ℂ[X] (FracS ι) (C c) * toFrac f) =
        algebraMap ℂ[X] (FracS ι) (C c) * dFrac i (toFrac f) := by
      rw [← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def]
    rw [nabla, nabla, h1, h4, mul_div_mul_left _ _ h2]
  rw [diffOps, h3, diffOps]

omit [Fintype ι] in
lemma bernsteinIdeal_le_scalar {c : ℂ} (hc : c ≠ 0) (f : MvPolynomial ι ℂ) :
    bernsteinIdeal f ≤ bernsteinIdeal (MvPolynomial.C c * f) := by
  obtain ⟨h1, h2⟩ := nabla_scalar hc f
  rintro b ⟨P, hP, h3⟩
  refine ⟨C c⁻¹ • P, by rw [h1]; exact Subalgebra.smul_mem _ hP _, ?_⟩
  rw [h2, ← Algebra.smul_def, map_smul, LinearMap.smul_apply, h3, smul_smul, ← map_mul,
    mul_inv_cancel₀ hc, map_one, one_smul]

omit [Fintype ι] in
/-- The Bernstein ideal does not change under a nonzero scalar. -/
theorem bernsteinIdeal_scalar {c : ℂ} (hc : c ≠ 0) (f : MvPolynomial ι ℂ) :
    bernsteinIdeal (MvPolynomial.C c * f) = bernsteinIdeal f := by
  refine le_antisymm ?_ (bernsteinIdeal_le_scalar hc f)
  have h1 := bernsteinIdeal_le_scalar (inv_ne_zero hc) (MvPolynomial.C c * f)
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h1

end Linear

/-- The general step of Proposition 6.4: if `f = c · (g ∘ π)` with a linear surjection `π` and a
scalar `c ≠ 0`, then `B_f = B_g`. -/
theorem bernsteinIdeal_comp_surjective {ι κ : Type*} [Finite ι] [Finite κ]
    (π : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (hπ : Function.Surjective π)
    {c : ℂ} (hc : c ≠ 0) {f : MvPolynomial ι ℂ} {g : MvPolynomial κ ℂ}
    (hfg : ∀ x, MvPolynomial.eval x f = c * MvPolynomial.eval (π x) g) :
    bernsteinIdeal f = bernsteinIdeal g := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain ⟨B', hB'⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  set M := LinearMap.toMatrix' π with hM
  set B := LinearMap.toMatrix' B' with hB
  have hMB : M * B = 1 := by rw [hM, hB, ← LinearMap.toMatrix'_comp, hB', LinearMap.toMatrix'_id]
  have hπM : ∀ x, π x = M.mulVec x := fun x => by rw [hM, LinearMap.toMatrix'_mulVec]
  -- `f₀ = g ∘ π`
  set f₀ : MvPolynomial ι ℂ := MvPolynomial.C c⁻¹ * f with hf₀
  have h0 : ∀ x, MvPolynomial.eval x f₀ = MvPolynomial.eval (M.mulVec x) g := fun x => by
    rw [hf₀, map_mul, MvPolynomial.eval_C, hfg, inv_mul_cancel_left₀ hc, hπM]
  rw [← bernsteinIdeal_scalar (inv_ne_zero hc) f]
  refine le_antisymm ?_ (bernsteinIdeal_le_linSub hMB (linSub_map M h0))
  -- the substitution `N = (B, 1 - BM)` turns `f₀` into `g` with irrelevant variables
  have hN : Matrix.fromCols B (1 - B * M) * Matrix.fromRows M (1 : Matrix ι ι ℂ) = 1 := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, add_sub_cancel]
  have hMN : M * Matrix.fromCols B (1 - B * M) = Matrix.fromCols (1 : Matrix κ κ ℂ) 0 := by
    rw [Matrix.mul_fromCols, hMB, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hMB,
      Matrix.one_mul, sub_self]
  refine (bernsteinIdeal_le_linSub (f := MvPolynomial.rename Sum.inl g) hN
    (linSub_map _ fun y => ?_)).trans (bernsteinIdeal_irrelevant g).le
  rw [h0, Matrix.mulVec_mulVec, hMN, MvPolynomial.eval_rename, Matrix.fromCols_mulVec,
    Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]

/-- The general step of Proposition 6.4: if `f = c · (g ∘ π)` with a linear surjection `π` and a
scalar `c ≠ 0`, then `b_f = b_g`. -/
theorem bFunction_comp_surjective {ι κ : Type*} [Finite ι] [Finite κ]
    (π : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (hπ : Function.Surjective π)
    {c : ℂ} (hc : c ≠ 0) {f : MvPolynomial ι ℂ} {g : MvPolynomial κ ℂ}
    (hfg : ∀ x, MvPolynomial.eval x f = c * MvPolynomial.eval (π x) g) :
    bFunction f = bFunction g := by
  exact congrArg monicGenerator (bernsteinIdeal_comp_surjective π hπ hc hfg)

end GindikinRank
