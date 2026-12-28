/-
"The Barnes--Gindikin Symbol at Fractional Rank", eq. (26) for the ranks `1` and `2`. The
`b`-function of a variable is `σ + 1`, and the `b`-function of any nondegenerate quadratic form over
`ℂ` in `m ≠ 2` variables is `(σ + 1)(σ + m/2)`. The second statement follows from the case of a sum
of squares in `QuadricRoots.lean`, since over `ℂ` every nondegenerate form becomes a sum of squares
after a linear change of the variables, and the `b`-function does not change under such a change.
-/
import GindikinRank.LinearQuotient
import GindikinRank.QuadricRoots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed

namespace GindikinRank

open Polynomial (C X)
open scoped Polynomial

/-- The sum of the squares of the variables. -/
noncomputable def sumSq (κ : Type*) [Fintype κ] : MvPolynomial κ ℂ := ∑ k, MvPolynomial.X k ^ 2

lemma sumSq_isWeightedQuadric (κ : Type*) [Fintype κ] :
    IsWeightedQuadric (sumSq κ) id (fun _ => 2) 4 := by
  classical
  have h1 : ∀ k, MvPolynomial.pderiv k (sumSq κ) = MvPolynomial.C 2 * MvPolynomial.X k := by
    intro k
    rw [sumSq, map_sum, Finset.sum_eq_single k]
    · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, map_ofNat]; simp
    · intro j _ hj
      rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hj, mul_zero]
    · simp
  refine ⟨h1, fun _ => rfl, fun _ => rfl, fun _ => by norm_num, ?_⟩
  simp only [h1]
  rw [sumSq, Finset.mul_sum, map_ofNat]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The `b`-function of a nondegenerate quadratic form `Q` on `ℂ^m`, `m ≠ 2`, is
`(σ + 1)(σ + m/2)`. Here `q` is the polynomial with the values of `Q`. For the determinant of a
simple Euclidean Jordan algebra of rank `2` and multiplicity `d` one has `m = d + 2`, and this is
eq. (26) for `N = 2`. -/
theorem quadraticForm_bFunction {ι : Type*} [Fintype ι] [Nonempty ι]
    {Q : QuadraticForm ℂ (ι → ℂ)} (hQ : (QuadraticMap.associated (R := ℂ) Q).SeparatingLeft)
    {q : MvPolynomial ι ℂ} (hq : ∀ x, MvPolynomial.eval x q = Q x) (hm : Fintype.card ι ≠ 2) :
    bernsteinIdeal q = Ideal.span {(X + 1) * (X + C (Fintype.card ι / 2 : ℂ))} ∧
      bFunction q = (X + 1) * (X + C (Fintype.card ι / 2 : ℂ)) := by
  obtain ⟨e⟩ := Q.equivalent_weightedSumSquares_of_isAlgClosed hQ
  have hn : Module.finrank ℂ (ι → ℂ) = Fintype.card ι := Module.finrank_pi ℂ
  have h1 : ∀ x, MvPolynomial.eval x q =
      1 * MvPolynomial.eval (e.toLinearEquiv x) (sumSq (Fin (Module.finrank ℂ (ι → ℂ)))) :=
    fun x => by
      rw [hq, one_mul, ← e.map_app' x, QuadraticMap.weightedSumSquares_apply, sumSq, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_pow, MvPolynomial.eval_X, Pi.one_apply, one_smul, pow_two]
      rfl
  have h2 : Nonempty (Fin (Module.finrank ℂ (ι → ℂ))) := by
    rw [hn]; exact ⟨⟨0, Fintype.card_pos⟩⟩
  have h3 := (sumSq_isWeightedQuadric (Fin (Module.finrank ℂ (ι → ℂ)))).bFunction_eq (by norm_num)
    (by rwa [Fintype.card_fin, hn])
  rw [show Fintype.card (Fin (Module.finrank ℂ (ι → ℂ))) = Fintype.card ι by
    rw [Fintype.card_fin, hn]] at h3
  have h4 := bernsteinIdeal_comp_surjective e.toLinearEquiv.toLinearMap e.toLinearEquiv.surjective
    one_ne_zero h1
  rw [bFunction, h4]
  exact h3

/-- Eq. (26) for the rank `N = 1`: the determinant of the Jordan algebra `ℝ` is the variable `x`,
and its `b`-function is `σ + 1`. -/
theorem variable_bFunction {ι : Type*} (i : ι) :
    bFunction (MvPolynomial.X i : MvPolynomial ι ℂ) = X + 1 ∧
      ∀ h : ℝ, bFunction (MvPolynomial.X i : MvPolynomial ι ℂ) = detBPoly h 1 := by
  set f : MvPolynomial ι ℂ := MvPolynomial.X i with hf
  have h0 : f ≠ 0 := MvPolynomial.X_ne_zero i
  have hu : ¬ IsUnit f := fun h => by
    have := (h.map (MvPolynomial.constantCoeff (R := ℂ))).ne_zero
    simp [hf] at this
  have hF : toFrac f ≠ 0 := by
    rw [toFrac, ne_eq, FaithfulSMul.algebraMap_eq_zero_iff]
    exact fun h => h0 (MvPolynomial.map_injective C Polynomial.C_injective (by rw [h, map_zero]))
  have h1 : X + 1 ∈ bernsteinIdeal f := by
    refine ⟨nabla f i, Algebra.subset_adjoin (.inr ⟨i, rfl⟩), ?_⟩
    have h2 : dFrac i (toFrac f) = 1 := by
      rw [toFrac, dFrac_algebraMap, MvPolynomial.pderiv_map, hf, MvPolynomial.pderiv_X_self,
        map_one, map_one]
    change dFrac i (toFrac f) + algebraMap ℂ[X] (FracS ι) X * (dFrac i (toFrac f) / toFrac f) *
      toFrac f = _
    rw [h2, map_add, map_one]
    field_simp
    ring
  have h3 : bernsteinIdeal f = Ideal.span {X + 1} := by
    refine le_antisymm (fun p hp => ?_) ((Ideal.span_singleton_le_iff_mem _).2 h1)
    rw [Ideal.mem_span_singleton]
    simpa using Polynomial.dvd_iff_isRoot.2 (eval_neg_one h0 hu hp)
  have h4 : bFunction f = X + 1 := by
    have hm : (X + 1 : ℂ[X]).Monic := by simpa using Polynomial.monic_X_add_C (1 : ℂ)
    rw [bFunction, monicGenerator, h3]
    refine Eq.trans ?_ hm.normalize_eq_self
    refine (normalize_eq_normalize_iff_associated.2 ?_)
    exact Ideal.span_singleton_eq_span_singleton.1 (Ideal.span_singleton_generator _)
  exact ⟨h4, fun h => by rw [h4, detBPoly, Finset.prod_range_one]; simp⟩

end GindikinRank
