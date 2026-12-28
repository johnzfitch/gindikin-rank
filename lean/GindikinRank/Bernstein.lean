/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 6: Bernstein ideals and `b`-functions of
polynomials over `ℂ`, Corollary 6.2, and the behaviour of the Bernstein ideal under injective linear
substitutions. Lemma 6.3 is in `IrrelevantVariables.lean`, and Proposition 6.4 is in
`LinearQuotient.lean`, `SextonionCubic.lean` and `QuaternionicCubic.lean`.

The functional equation `P(x, ∂, σ) f^{σ+1} = b(σ) f^σ` is read in the module of all `u f^σ`, where
`u` is a rational function in `x` and `σ`. An element `u f^σ` is represented by `u`, and
`∂_i (u f^σ) = (∂_i u + σ (∂_i f / f) u) f^σ` becomes the operator `nabla f i`. So `f^σ` is `1` and
`f^{σ+1}` is `f`.
-/
import GindikinRank.ShiftQuotient
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Module

namespace GindikinRank

open Polynomial (C X)
open scoped Polynomial

/-! ### Derivations of a fraction field -/

section Extend

variable {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A]

local notation "K" => FractionRing A

/-- The ring homomorphism `a ↦ a + ε d(a)` to the dual numbers over the fraction field. -/
noncomputable def dualHom (d : Derivation R A A) : A →+* TrivSqZeroExt K K where
  toFun a := .inl (algebraMap A K a) + .inr (algebraMap A K (d a))
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by
    ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [mul_comm]

lemma dualHom_isUnit (d : Derivation R A A) (y : nonZeroDivisors A) : IsUnit (dualHom d y) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  simp [dualHom, nonZeroDivisors.coe_ne_zero]

/-- The extension of `dualHom` to the fraction field. -/
noncomputable def dualLift (d : Derivation R A A) : K →+* TrivSqZeroExt K K :=
  IsLocalization.lift (M := nonZeroDivisors A) (dualHom_isUnit d)

lemma dualLift_algebraMap (d : Derivation R A A) (a : A) :
    dualLift d (algebraMap A K a) = dualHom d a := IsLocalization.lift_eq _ _

lemma dualLift_fst (d : Derivation R A A) (x : K) : (dualLift d x).fst = x := by
  have : (TrivSqZeroExt.fstHom K K K).toRingHom.comp (dualLift d) = RingHom.id K := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors A) (RingHom.ext fun a => ?_)
    simp [dualLift_algebraMap, dualHom]
  exact RingHom.congr_fun this x

/-- The extension of a derivation of a domain to its fraction field. -/
noncomputable def extD (d : Derivation R A A) : Derivation R K K :=
  Derivation.mk'
    { toFun := fun x => (dualLift d x).snd
      map_add' := fun x y => by simp
      map_smul' := fun r x => by
        rw [Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, dualLift_fst, dualLift_fst,
          IsScalarTower.algebraMap_apply R A K, dualLift_algebraMap]
        simp [dualHom, Algebra.smul_def, IsScalarTower.algebraMap_apply R A K] }
    fun x y => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_mul, TrivSqZeroExt.snd_mul, dualLift_fst, dualLift_fst]
      simp [mul_comm]

lemma extD_algebraMap (d : Derivation R A A) (a : A) :
    extD d (algebraMap A K a) = algebraMap A K (d a) := by
  change (dualLift d (algebraMap A K a)).snd = _
  rw [dualLift_algebraMap]
  simp [dualHom]

end Extend

/-! ### The functional equation -/

/-- The polynomials in the variables `x_i` and `σ`, with `σ` in the coefficients. -/
abbrev PolyS (ι : Type*) := MvPolynomial ι ℂ[X]

/-- The rational functions in the variables `x_i` and `σ`. -/
abbrev FracS (ι : Type*) := FractionRing (PolyS ι)

variable {ι κ : Type*}

/-- A polynomial in the `x_i`, as a rational function in the `x_i` and `σ`. -/
noncomputable def toFrac (f : MvPolynomial ι ℂ) : FracS ι :=
  algebraMap (PolyS ι) (FracS ι) (MvPolynomial.map C f)

/-- The partial derivative `∂_i` on rational functions. -/
noncomputable def dFrac (i : ι) : Derivation ℂ[X] (FracS ι) (FracS ι) :=
  extD (MvPolynomial.pderiv i)

/-- The operator `∂_i` on the elements `u f^σ`, that is, `u ↦ ∂_i u + σ (∂_i f / f) u`. -/
noncomputable def nabla (f : MvPolynomial ι ℂ) (i : ι) : Module.End ℂ[X] (FracS ι) :=
  (dFrac i).toLinearMap +
    LinearMap.mulLeft ℂ[X] (algebraMap ℂ[X] (FracS ι) X * (dFrac i (toFrac f) / toFrac f))

/-- The algebra of the operators `P(x, ∂, σ)` acting on the elements `u f^σ`. It is generated over
`ℂ[σ]` by the multiplications with the variables and by the `∂_i`. -/
noncomputable def diffOps (f : MvPolynomial ι ℂ) : Subalgebra ℂ[X] (Module.End ℂ[X] (FracS ι)) :=
  Algebra.adjoin ℂ[X]
    (Set.range (fun i => LinearMap.mulLeft ℂ[X]
      (algebraMap (PolyS ι) (FracS ι) (MvPolynomial.X i))) ∪ Set.range (nabla f))

/-- `b` satisfies the functional equation `P(x, ∂, σ) f^{σ+1} = b(σ) f^σ` with some operator
`P`. -/
def IsBernstein (f : MvPolynomial ι ℂ) (b : ℂ[X]) : Prop :=
  ∃ P ∈ diffOps f, P (toFrac f) = algebraMap ℂ[X] (FracS ι) b

/-- The Bernstein ideal `B_f ⊆ ℂ[σ]`. -/
noncomputable def bernsteinIdeal (f : MvPolynomial ι ℂ) : Ideal ℂ[X] where
  carrier := {b | IsBernstein f b}
  add_mem' := by
    rintro a b ⟨P, hP, h1⟩ ⟨Q, hQ, h2⟩
    exact ⟨P + Q, add_mem hP hQ, by rw [LinearMap.add_apply, h1, h2, map_add]⟩
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  smul_mem' := by
    rintro c b ⟨P, hP, h1⟩
    exact ⟨c • P, Subalgebra.smul_mem _ hP c, by
      rw [LinearMap.smul_apply, h1, Algebra.smul_def, smul_eq_mul, map_mul]⟩

/-- The monic generator of an ideal of `ℂ[σ]`, and `0` for the zero ideal. -/
noncomputable def monicGenerator (I : Ideal ℂ[X]) : ℂ[X] :=
  normalize (Submodule.IsPrincipal.generator I)

/-- The `b`-function `b_f`: the monic generator of the Bernstein ideal. By Bernstein's theorem,
which is not used here, this ideal is not zero for `f ≠ 0`. -/
noncomputable def bFunction (f : MvPolynomial ι ℂ) : ℂ[X] := monicGenerator (bernsteinIdeal f)

/-- Corollary 6.2: if the `b`-function of a polynomial `f` is compatible with the shift quotient of
rank `r` in the sense of eq. (28), then `r` is a natural number and `deg b_f = r`. No assumption on
`f` is needed; the paper names relative invariants of prehomogeneous vector spaces as the main
examples. -/
theorem carrier_rank {h : ℝ} (hh : 0 < h) (f : MvPolynomial ι ℂ) {r a c β : ℂ} (ha : a ≠ 0)
    (hc : c ≠ 0) (H : (fun u => (bFunction f).eval u) =ᶠ[Filter.codiscrete ℂ]
      fun u => c * shiftQ h r (a * u + β)) : ∃ N : ℕ, r = N ∧ (bFunction f).natDegree = N :=
  bernstein_quotient hh ha hc H

/-! ### Substitutions -/

section Substitution

variable {φ : PolyS κ →ₐ[ℂ[X]] PolyS ι}

lemma comp_injective (hφ : Function.Injective φ) :
    Function.Injective ((IsScalarTower.toAlgHom ℂ[X] (PolyS ι) (FracS ι)).comp φ) := fun _ _ h =>
  hφ (IsFractionRing.injective (PolyS ι) (FracS ι) h)

/-- The extension of an injective substitution to the rational functions. -/
noncomputable def fracMap (hφ : Function.Injective φ) : FracS κ →ₐ[ℂ[X]] FracS ι :=
  IsFractionRing.liftAlgHom (comp_injective hφ)

lemma fracMap_algebraMap (hφ : Function.Injective φ) (p : PolyS κ) :
    fracMap hφ (algebraMap (PolyS κ) (FracS κ) p) = algebraMap (PolyS ι) (FracS ι) (φ p) := by
  rw [fracMap, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

/-- A derivation of the rational functions that agrees with `∂_i` on substituted polynomials does
so on substituted rational functions. -/
lemma fracMap_dFrac (hφ : Function.Injective φ) (i : κ) (δ : Derivation ℂ[X] (FracS ι) (FracS ι))
    (h : ∀ p, δ (algebraMap (PolyS ι) (FracS ι) (φ p)) =
      algebraMap (PolyS ι) (FracS ι) (φ (MvPolynomial.pderiv i p))) (u : FracS κ) :
    fracMap hφ (dFrac i u) = δ (fracMap hφ u) := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := PolyS κ) u
  rw [Derivation.leibniz_div, map_div₀ (fracMap hφ), Derivation.leibniz_div, fracMap_algebraMap,
    fracMap_algebraMap, h, h, dFrac, extD_algebraMap, extD_algebraMap]
  simp only [smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀, fracMap_algebraMap]

lemma mulLeft_mem_diffOps (f : MvPolynomial ι ℂ) (p : PolyS ι) :
    LinearMap.mulLeft ℂ[X] (algebraMap (PolyS ι) (FracS ι) p) ∈ diffOps f := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : LinearMap.mulLeft ℂ[X] (algebraMap (PolyS ι) (FracS ι) (MvPolynomial.C a)) =
        algebraMap ℂ[X] (Module.End ℂ[X] (FracS ι)) a := by
      ext u
      rw [LinearMap.mulLeft_apply, Module.algebraMap_end_apply, Algebra.smul_def,
        IsScalarTower.algebraMap_apply ℂ[X] (PolyS ι) (FracS ι), MvPolynomial.algebraMap_eq]
    rw [this]
    exact Subalgebra.algebraMap_mem _ a
  | add p q hp hq =>
    have : LinearMap.mulLeft ℂ[X] (algebraMap (PolyS ι) (FracS ι) (p + q)) =
        LinearMap.mulLeft ℂ[X] (algebraMap (PolyS ι) (FracS ι) p) +
          LinearMap.mulLeft ℂ[X] (algebraMap (PolyS ι) (FracS ι) q) := by
      ext u
      simp only [LinearMap.mulLeft_apply, LinearMap.add_apply, map_add, add_mul]
    rw [this]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, LinearMap.mulLeft_mul]
    exact mul_mem hp (Algebra.subset_adjoin (.inl ⟨i, rfl⟩))

lemma derivation_sum_apply {R A α : Type*} [CommRing R] [CommRing A] [Algebra R A] (t : Finset α)
    (δ : α → Derivation R A A) (u : A) : (∑ j ∈ t, δ j) u = ∑ j ∈ t, δ j u := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, ih]

/-- If `f` is obtained from `g` by an injective substitution, under which every `∂_i` is a constant
combination of partial derivatives, then `B_g ⊆ B_f`. -/
theorem bernsteinIdeal_le (hφ : Function.Injective φ)
    (hd : ∀ i, ∃ t : ι →₀ ℂ[X], ∀ p, φ (MvPolynomial.pderiv i p) =
      t.sum fun j c => c • MvPolynomial.pderiv j (φ p))
    {g : MvPolynomial κ ℂ} {f : MvPolynomial ι ℂ}
    (hfg : φ (MvPolynomial.map C g) = MvPolynomial.map C f) :
    bernsteinIdeal g ≤ bernsteinIdeal f := by
  have h0 : fracMap hφ (toFrac g) = toFrac f := by rw [toFrac, fracMap_algebraMap, hfg, toFrac]
  have key : ∀ P ∈ diffOps g, ∃ P' ∈ diffOps f, ∀ u, P' (fracMap hφ u) = fracMap hφ (P u) := by
    intro P hP
    induction hP using Algebra.adjoin_induction with
    | mem P hP =>
      rcases hP with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · refine ⟨_, mulLeft_mem_diffOps f (φ (MvPolynomial.X i)), fun u => ?_⟩
        simp only [LinearMap.mulLeft_apply, map_mul, fracMap_algebraMap]
      · obtain ⟨t, ht⟩ := hd i
        refine ⟨t.sum fun j c => c • nabla f j, sum_mem fun j _ =>
          Subalgebra.smul_mem _ (Algebra.subset_adjoin (.inr ⟨j, rfl⟩)) _, fun u => ?_⟩
        have h1 : ∀ u, fracMap hφ (dFrac i u) = (t.sum fun j c => c • dFrac j) (fracMap hφ u) := by
          refine fracMap_dFrac hφ i _ fun p => ?_
          rw [ht, Finsupp.sum, Finsupp.sum, derivation_sum_apply, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Derivation.smul_apply, dFrac, extD_algebraMap, Algebra.smul_def, Algebra.smul_def,
            map_mul, ← IsScalarTower.algebraMap_apply]
        have h2 : ∀ v, (t.sum fun j c => c • dFrac j : Derivation ℂ[X] (FracS ι) (FracS ι)) v =
            ∑ j ∈ t.support, t j • dFrac j v := fun v => by
          rw [Finsupp.sum, derivation_sum_apply]; rfl
        simp only [nabla, LinearMap.add_apply, LinearMap.mulLeft_apply, map_add, map_mul, map_div₀,
          AlgHom.commutes, h0, Derivation.coeFn_coe, h1, h2]
        rw [Finsupp.sum, LinearMap.sum_apply]
        simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
          Derivation.coeFn_coe, smul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Algebra.smul_def]
        ring
    | algebraMap r =>
      refine ⟨_, Subalgebra.algebraMap_mem _ r, fun u => ?_⟩
      rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
    | add P Q _ _ hP hQ =>
      obtain ⟨P', hP', h1⟩ := hP
      obtain ⟨Q', hQ', h2⟩ := hQ
      exact ⟨P' + Q', add_mem hP' hQ', fun u => by
        rw [LinearMap.add_apply, LinearMap.add_apply, h1, h2, map_add]⟩
    | mul P Q _ _ hP hQ =>
      obtain ⟨P', hP', h1⟩ := hP
      obtain ⟨Q', hQ', h2⟩ := hQ
      exact ⟨P' * Q', mul_mem hP' hQ', fun u => by
        rw [Module.End.mul_apply, Module.End.mul_apply, h2, h1]⟩
  rintro b ⟨P, hP, h1⟩
  obtain ⟨P', hP', h2⟩ := key P hP
  exact ⟨P', hP', by rw [← h0, h2, h1, AlgHom.commutes]⟩

end Substitution

end GindikinRank
