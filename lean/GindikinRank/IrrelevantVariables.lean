/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 6.3: Lemma 6.3 (irrelevant variables do
not change the `b`-function).

For Lemma 6.3 the paper writes operators in normal order. Here, equivalently, the set of all sums
of terms `y^γ P(g)`, `P` an operator in `x`, is shown to be stable under the operators of the larger
ring, and the coefficient of `y^0` is taken.
-/
import GindikinRank.Bernstein

namespace GindikinRank

open Polynomial (C X)
open scoped Polynomial

/-! ### Irrelevant variables -/

section Dummy

variable {m n : Type*}

/-- The inclusion of the rational functions in `x` into those in `(y, x)`. -/
noncomputable def incl (n m : Type*) : FracS m →ₐ[ℂ[X]] FracS (n ⊕ m) :=
  fracMap (φ := MvPolynomial.rename Sum.inr) (MvPolynomial.rename_injective _ Sum.inr_injective)

/-- The monomial `y^γ` as a rational function in `(y, x)`. -/
noncomputable def yMon (γ : n →₀ ℕ) : FracS (n ⊕ m) :=
  algebraMap (PolyS (n ⊕ m)) (FracS (n ⊕ m))
    (MvPolynomial.rename Sum.inl (MvPolynomial.monomial γ 1))

lemma incl_algebraMap (p : PolyS m) : incl n m (algebraMap (PolyS m) (FracS m) p) =
    algebraMap (PolyS (n ⊕ m)) (FracS (n ⊕ m)) (MvPolynomial.rename Sum.inr p) :=
  fracMap_algebraMap _ p

lemma dFrac_inr_incl (i : m) (u : FracS m) :
    dFrac (Sum.inr i) (incl n m u) = incl n m (dFrac i u) := by
  refine (fracMap_dFrac _ i (dFrac (Sum.inr i)) (fun p => ?_) u).symm
  rw [dFrac, extD_algebraMap, MvPolynomial.pderiv_rename Sum.inr_injective]

lemma dFrac_inl_incl (j : n) (u : FracS m) : dFrac (Sum.inl j) (incl n m u) = 0 := by
  have h : ∀ p : PolyS m, MvPolynomial.pderiv (Sum.inl j : n ⊕ m)
      (MvPolynomial.rename Sum.inr p) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.rename_C, MvPolynomial.pderiv_C]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, hp,
        MvPolynomial.pderiv_X_of_ne (by simp), zero_mul, mul_zero, add_zero]
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := PolyS m) u
  rw [map_div₀, Derivation.leibniz_div, incl_algebraMap, incl_algebraMap, dFrac, extD_algebraMap,
    extD_algebraMap, h, h, map_zero, smul_zero, smul_zero, sub_zero, smul_zero]

lemma dFrac_inr_yMon (i : m) (γ : n →₀ ℕ) : dFrac (Sum.inr i) (yMon γ : FracS (n ⊕ m)) = 0 := by
  have h : ∀ p : PolyS n, MvPolynomial.pderiv (Sum.inr i : n ⊕ m)
      (MvPolynomial.rename Sum.inl p) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.rename_C, MvPolynomial.pderiv_C]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, hp,
        MvPolynomial.pderiv_X_of_ne (by simp), zero_mul, mul_zero, add_zero]
  rw [yMon, dFrac, extD_algebraMap, h, map_zero]

lemma dFrac_inl_yMon (j : n) (γ : n →₀ ℕ) : dFrac (Sum.inl j) (yMon γ : FracS (n ⊕ m)) =
    (γ j : ℂ[X]) • yMon (γ - Finsupp.single j 1) := by
  rw [yMon, dFrac, extD_algebraMap, MvPolynomial.pderiv_rename Sum.inl_injective,
    MvPolynomial.pderiv_monomial, one_mul, yMon, Algebra.smul_def,
    IsScalarTower.algebraMap_apply ℂ[X] (PolyS (n ⊕ m)) (FracS (n ⊕ m)), ← map_mul]
  congr 1
  rw [MvPolynomial.algebraMap_eq, ← MvPolynomial.rename_C (f := (Sum.inl : n → n ⊕ m)), ← map_mul,
    MvPolynomial.C_mul_monomial, mul_one]

/-- The monomials `y^γ` are linearly independent over the rational functions in `x`. So there is a
map that takes the coefficient of `y^0`. -/
lemma exists_coeff_zero (n m : Type*) : ∃ l : FracS (n ⊕ m) →ₗ[ℂ[X]] FracS m,
    (∀ e, l (yMon 0 * incl n m e) = e) ∧
      ∀ (γ : n →₀ ℕ) (e : FracS m), γ ≠ 0 → l (yMon γ * incl n m e) = 0 := by
  classical
  let : Algebra (FracS m) (FracS (n ⊕ m)) := (incl n m).toRingHom.toAlgebra
  let : Algebra (PolyS m) (FracS (n ⊕ m)) :=
    ((incl n m).toRingHom.comp (algebraMap (PolyS m) (FracS m))).toAlgebra
  have : IsScalarTower (PolyS m) (FracS m) (FracS (n ⊕ m)) := IsScalarTower.of_algebraMap_eq
    fun _ => rfl
  have : IsScalarTower ℂ[X] (FracS m) (FracS (n ⊕ m)) := IsScalarTower.of_algebraMap_eq
    fun c => ((incl n m).commutes c).symm
  have hli : LinearIndependent (FracS m) (yMon : (n →₀ ℕ) → FracS (n ⊕ m)) := by
    rw [← LinearIndependent.iff_fractionRing (PolyS m) (FracS m), linearIndependent_iff]
    intro t ht
    have h1 : t.sum (fun γ p => MvPolynomial.rename Sum.inr p *
        MvPolynomial.rename Sum.inl (MvPolynomial.monomial γ (1 : ℂ[X]))) =
        (0 : PolyS (n ⊕ m)) := by
      refine IsFractionRing.injective (PolyS (n ⊕ m)) (FracS (n ⊕ m)) ?_
      rw [map_zero, ← ht, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Algebra.smul_def, map_mul, yMon]
      congr 1
      exact (incl_algebraMap _).symm
    have h2 := congrArg (MvPolynomial.sumAlgEquiv ℂ[X] n m) h1
    have h3 : ∀ p : PolyS m, MvPolynomial.sumAlgEquiv ℂ[X] n m (MvPolynomial.rename Sum.inr p) =
        MvPolynomial.C p := fun p =>
      AlgHom.congr_fun (MvPolynomial.sumAlgEquiv_comp_rename_inr (R := ℂ[X]) (S₁ := n) (S₂ := m)) p
    have h4 : ∀ γ : n →₀ ℕ, MvPolynomial.sumAlgEquiv ℂ[X] n m
        (MvPolynomial.rename Sum.inl (MvPolynomial.monomial γ 1)) =
        MvPolynomial.monomial γ 1 := fun γ => by
      refine (AlgHom.congr_fun (MvPolynomial.sumAlgEquiv_comp_rename_inl (R := ℂ[X]) (S₁ := n)
        (S₂ := m)) _).trans ?_
      rw [MvPolynomial.mapAlgHom_apply, MvPolynomial.map_monomial, map_one]
    rw [map_zero, Finsupp.sum, map_sum] at h2
    ext1 γ
    have h5 := congrArg (fun q : MvPolynomial n (PolyS m) => q.coeff γ) h2
    simp only [map_mul, h3, h4, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
      Finset.sum_ite_eq'] at h5
    by_contra h6
    rw [ite_eq_left (Finsupp.mem_support_iff.2 h6)] at h5
    exact h6 h5
  obtain ⟨l, hl⟩ := LinearMap.exists_extend ((Finsupp.lapply (0 : n →₀ ℕ)).comp hli.repr)
  have key : ∀ (γ : n →₀ ℕ) (e : FracS m), l (yMon γ * incl n m e) = if γ = 0 then e else 0 := by
    intro γ e
    have h1 : l (yMon γ) = if γ = 0 then 1 else 0 := by
      have h2 := LinearMap.congr_fun hl ⟨yMon γ, Submodule.subset_span ⟨γ, rfl⟩⟩
      rw [LinearMap.comp_apply, Submodule.subtype_apply] at h2
      rw [h2, LinearMap.comp_apply, hli.repr_eq_single γ _ rfl, Finsupp.lapply_apply,
        Finsupp.single_apply]
    have h3 : yMon γ * incl n m e = e • yMon γ := by
      rw [Algebra.smul_def, mul_comm]; rfl
    rw [h3, map_smul, h1, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact ⟨l.restrictScalars ℂ[X], fun e => (key 0 e).trans (ite_eq_left rfl),
    fun γ e h => (key γ e).trans (ite_eq_right h)⟩

/-- The hard inclusion of Lemma 6.3: a functional equation for `g`, as a polynomial in the variables
`(y, x)`, gives one in the variables `x`. -/
theorem bernsteinIdeal_rename_inr_le (g : MvPolynomial m ℂ) :
    bernsteinIdeal (MvPolynomial.rename (Sum.inr : m → n ⊕ m) g) ≤ bernsteinIdeal g := by
  set f := MvPolynomial.rename (Sum.inr : m → n ⊕ m) g with hf
  have h0 : incl n m (toFrac g) = toFrac f := by
    rw [toFrac, incl_algebraMap, toFrac, hf, MvPolynomial.map_rename]
  -- the values `P(g)` of the operators in `x`
  let E : Submodule ℂ[X] (FracS m) :=
    (Subalgebra.toSubmodule (diffOps g)).map (LinearMap.applyₗ (toFrac g))
  have hE : ∀ P ∈ diffOps g, ∀ e ∈ E, P e ∈ E := by
    rintro P hP _ ⟨Q, hQ, rfl⟩
    exact ⟨P * Q, (Subalgebra.mem_toSubmodule _).2
      (mul_mem hP ((Subalgebra.mem_toSubmodule _).1 hQ)), rfl⟩
  -- the sums of terms `y^γ P(g)`
  let S : Submodule ℂ[X] (FracS (n ⊕ m)) :=
    Submodule.span ℂ[X] {z | ∃ (γ : n →₀ ℕ), ∃ e ∈ E, z = yMon γ * incl n m e}
  have hS : ∀ P ∈ diffOps f, ∀ z ∈ S, P z ∈ S := by
    intro P hP
    induction hP using Algebra.adjoin_induction with
    | mem P hP =>
      intro z hz
      induction hz using Submodule.span_induction with
      | zero => rw [map_zero]; exact zero_mem _
      | add z w _ _ hz hw => rw [map_add]; exact add_mem hz hw
      | smul c z _ hz => rw [map_smul]; exact Submodule.smul_mem _ _ hz
      | mem z hz =>
        obtain ⟨γ, e, he, rfl⟩ := hz
        rcases hP with ⟨j | i, rfl⟩ | ⟨j | i, rfl⟩
        · refine Submodule.subset_span ⟨Finsupp.single j 1 + γ, e, he, ?_⟩
          simp only [LinearMap.mulLeft_apply]
          rw [← mul_assoc, yMon, yMon, ← map_mul,
            ← MvPolynomial.rename_X (f := Sum.inl) (R := ℂ[X]), ← map_mul, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul]
        · refine Submodule.subset_span ⟨γ, _,
            hE _ (mulLeft_mem_diffOps g (MvPolynomial.X i)) e he, ?_⟩
          simp only [LinearMap.mulLeft_apply]
          rw [map_mul, incl_algebraMap, MvPolynomial.rename_X]
          ring
        · have h1 : nabla f (Sum.inl j) (yMon γ * incl n m e) =
              (γ j : ℂ[X]) • (yMon (γ - Finsupp.single j 1) * incl n m e) := by
            rw [nabla, LinearMap.add_apply, LinearMap.mulLeft_apply, ← h0, dFrac_inl_incl,
              zero_div, mul_zero, zero_mul, add_zero, Derivation.coeFn_coe, Derivation.leibniz,
              dFrac_inl_incl, smul_zero, zero_add, dFrac_inl_yMon, smul_eq_mul, mul_smul_comm,
              mul_comm]
          rw [h1]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, e, he, rfl⟩)
        · refine Submodule.subset_span ⟨γ, _, hE _
            (Algebra.subset_adjoin (.inr ⟨i, rfl⟩) : nabla g i ∈ diffOps g) e he, ?_⟩
          rw [nabla, nabla, LinearMap.add_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
            LinearMap.mulLeft_apply, ← h0, dFrac_inr_incl, Derivation.coeFn_coe,
            Derivation.coeFn_coe, Derivation.leibniz, dFrac_inr_yMon, dFrac_inr_incl, map_add,
            map_mul, map_mul, map_div₀, AlgHom.commutes, smul_zero, add_zero, smul_eq_mul]
          ring
    | algebraMap r =>
      intro z hz
      rw [Module.algebraMap_end_apply]
      exact Submodule.smul_mem _ _ hz
    | add P Q _ _ hP hQ =>
      intro z hz
      rw [LinearMap.add_apply]
      exact add_mem (hP z hz) (hQ z hz)
    | mul P Q _ _ hP hQ => exact fun z hz => hP _ (hQ z hz)
  rintro b ⟨P, hP, h1⟩
  have hy : (yMon 0 : FracS (n ⊕ m)) = 1 := by
    rw [yMon, ← MvPolynomial.C_apply, MvPolynomial.C_1, map_one, map_one]
  have h2 : algebraMap ℂ[X] (FracS (n ⊕ m)) b ∈ S := by
    rw [← h1]
    refine hS P hP _ (Submodule.subset_span ⟨0, toFrac g,
      ⟨1, (Subalgebra.mem_toSubmodule _).2 (one_mem _), rfl⟩, ?_⟩)
    rw [hy, one_mul, h0]
  obtain ⟨l, hl, hl'⟩ := exists_coeff_zero n m
  have h3 : ∀ z ∈ S, l z ∈ E := by
    intro z hz
    induction hz using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add z w _ _ hz hw => rw [map_add]; exact add_mem hz hw
    | smul c z _ hz => rw [map_smul]; exact Submodule.smul_mem _ _ hz
    | mem z hz =>
      obtain ⟨γ, e, he, rfl⟩ := hz
      rcases eq_or_ne γ 0 with rfl | hγ
      · rw [hl]; exact he
      · rw [hl' γ e hγ]; exact zero_mem _
  have h4 := hl (algebraMap ℂ[X] (FracS m) b)
  rw [hy, one_mul, AlgHom.commutes] at h4
  obtain ⟨Q, hQ, h5⟩ := h3 _ h2
  exact ⟨Q, hQ, h5.trans h4⟩

end Dummy

/-- Renaming the variables injectively does not make the Bernstein ideal smaller. -/
lemma bernsteinIdeal_le_rename {ι κ : Type*} (e : κ → ι) (he : Function.Injective e)
    (g : MvPolynomial κ ℂ) : bernsteinIdeal g ≤ bernsteinIdeal (MvPolynomial.rename e g) := by
  refine bernsteinIdeal_le (φ := MvPolynomial.rename e) (MvPolynomial.rename_injective _ he)
    (fun i => ⟨Finsupp.single (e i) 1, fun p => ?_⟩) (MvPolynomial.map_rename _ _ _).symm
  rw [Finsupp.sum_single_index (by rw [zero_smul]), one_smul, MvPolynomial.pderiv_rename he]

/-- Lemma 6.3 for the Bernstein ideals: for `f(x, y) = g(x)` one has `B_f = B_g`. The hypothesis
`g ≠ 0` of the paper is not needed. -/
theorem bernsteinIdeal_irrelevant {m n : Type*} (g : MvPolynomial m ℂ) :
    bernsteinIdeal (MvPolynomial.rename (Sum.inl : m → m ⊕ n) g) = bernsteinIdeal g := by
  refine le_antisymm ?_ (bernsteinIdeal_le_rename _ Sum.inl_injective g)
  refine (bernsteinIdeal_le_rename (Equiv.sumComm m n) (Equiv.injective _) _).trans ?_
  rw [MvPolynomial.rename_rename]
  exact bernsteinIdeal_rename_inr_le g

/-- Lemma 6.3: adjoining irrelevant variables does not change the `b`-function. -/
theorem bFunction_irrelevant {m n : Type*} (g : MvPolynomial m ℂ) :
    bFunction (MvPolynomial.rename (Sum.inl : m → m ⊕ n) g) = bFunction g :=
  congrArg monicGenerator (bernsteinIdeal_irrelevant g)

end GindikinRank
