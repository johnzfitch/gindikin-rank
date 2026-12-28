/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3: symmetric functions in finitely many
variables, and the monomial symmetric functions `m_μ ∈ Λ`.

`toVars n` maps a symmetric function to a symmetric polynomial in `n` variables. The coefficient of
a monomial in `toVars n f` depends only on the partition formed by its exponents (`coeff_toVars`).
The products of power sums are triangular for the dominance order with respect to the monomial
symmetric functions, with positive diagonal. So there is exactly one `m_μ ∈ Λ` that restricts to the
monomial symmetric polynomial in every number of variables (`existsUnique_mFun`), the `m_μ` span
`Λ` (`span_mFun`), and a symmetric function is determined by its coefficients (`symF_ext`).
-/
import JackFunctions.Ring
import JackFunctions.Shapes
import Mathlib.Data.Finsupp.Multiset
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

namespace JackFunctions

open Finset MvPolynomial GindikinRank

variable {μ ν : YoungDiagram} {n : ℕ}

/-- The symmetric polynomial in `n` variables of a symmetric function. -/
noncomputable def toVars (n : ℕ) : SymF →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  aeval fun k => psum (Fin n) ℝ (k + 1)

@[simp] lemma toVars_X (n k : ℕ) : toVars n (X k) = psum (Fin n) ℝ (k + 1) := aeval_X _ _

lemma isSymmetric_toVars (n : ℕ) (f : SymF) : (toVars n f).IsSymmetric := fun e => by
  have h : ((rename e : MvPolynomial (Fin n) ℝ →ₐ[ℝ] _).comp (toVars n)) = toVars n :=
    algHom_ext fun k => by rw [AlgHom.comp_apply, toVars_X, rename_psum]
  exact DFunLike.congr_fun h f

/-! ### Coefficients -/

/-- The exponent vector `(μ₁, …, μ_n)` as a finitely supported function. -/
noncomputable def expF (n : ℕ) (μ : YoungDiagram) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (expo n μ)

@[simp] lemma coe_expF (n : ℕ) (μ : YoungDiagram) : ⇑(expF n μ) = expo n μ := rfl

lemma coeff_eq_of_perm {p : MvPolynomial (Fin n) ℝ} (hp : p.IsSymmetric) {a b : Fin n →₀ ℕ}
    (π : Equiv.Perm (Fin n)) (h : ∀ i, a (π i) = b i) : p.coeff a = p.coeff b := by
  have h1 : a = b.mapDomain π := by
    ext i
    obtain ⟨j, rfl⟩ := π.surjective i
    rw [h, Finsupp.mapDomain_apply_of_injective π.injective]
  rw [h1]
  nth_rw 1 [← hp π]
  exact coeff_rename_mapDomain _ π.injective _ _

lemma coeff_zero' {σ : Type*} (a : σ →₀ ℕ) : (0 : MvPolynomial σ ℝ).coeff a = 0 := rfl

lemma coeff_killCompl {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    (g : MvPolynomial τ ℝ) (a : σ →₀ ℕ) : (killCompl hf g).coeff a = g.coeff (a.mapDomain f) := by
  classical
  induction g using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hp, hq]
  | monomial s c =>
    by_cases h : ↑s.support ⊆ Set.range f
    · obtain ⟨s, rfl⟩ : ∃ s' : σ →₀ ℕ, s = s'.mapDomain f :=
        ⟨s.comapDomain f hf.injOn, (Finsupp.mapDomain_comapDomain f hf s h).symm⟩
      rw [killCompl_monomial_mapDomain, coeff_monomial, coeff_monomial]
      exact if_congr (Finsupp.mapDomain_injective hf).eq_iff.symm rfl rfl
    · rw [killCompl_monomial_eq_zero_of_not_subset hf c h, coeff_zero', coeff_monomial,
        ite_eq_right]
      rintro rfl
      exact h fun x hx => by
        obtain ⟨y, -, rfl⟩ := mem_image.1 (Finsupp.mapDomain_support hx)
        exact ⟨y, rfl⟩

lemma coeff_expF_succ (f : SymF) (h : μ.colLen 0 ≤ n) :
    (toVars (n + 1) f).coeff (expF (n + 1) μ) = (toVars n f).coeff (expF n μ) := by
  have h1 : (killCompl (Fin.castSucc_injective n)).comp (toVars (n + 1)) = toVars n :=
    algHom_ext fun k => by
      rw [AlgHom.comp_apply, toVars_X, toVars_X, psum, psum, map_sum, Fin.sum_univ_castSucc]
      have h2 : ∀ i : Fin n, killCompl (R := ℝ) (Fin.castSucc_injective n) (X i.castSucc) = X i :=
        fun i => by rw [← rename_X, killCompl_rename_app]
      have h3 : killCompl (R := ℝ) (Fin.castSucc_injective n) (X (Fin.last n)) = 0 := by
        rw [killCompl, aeval_X, dite_eq_right]
        rintro ⟨i, hi⟩
        exact (Fin.castSucc_lt_last i).ne hi
      simp only [map_pow, h2, h3]
      rw [zero_pow (by omega), add_zero]
  rw [← h1, AlgHom.comp_apply, coeff_killCompl]
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ => (Fin.castSucc_lt_last i).ne hi]
    exact rowLen_eq_zero h le_rfl
  · rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n)]
    rfl

/-- The coefficient of `m_μ` in a symmetric function. -/
noncomputable def mCoeff (μ : YoungDiagram) : SymF →ₗ[ℝ] ℝ :=
  (lcoeff ℝ (expF (μ.colLen 0) μ)).comp (toVars (μ.colLen 0)).toLinearMap

/-- The coefficient of a monomial in `toVars n f` depends only on the partition formed by its
exponents. -/
theorem coeff_toVars (f : SymF) {a : Fin n →₀ ℕ} (h : tail a = dtail μ) :
    (toVars n f).coeff a = mCoeff μ f := by
  obtain ⟨h1, π, h2⟩ := tail_eq_dtail_iff.1 h
  rw [coeff_eq_of_perm (isSymmetric_toVars n f) (b := expF n μ) π.symm fun i => by
    rw [h2]; simp]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, coeff_expF_succ f (Nat.le_add_right _ _)]
    exact ih (a := expF _ μ) (tail_expo (Nat.le_add_right _ _)) (Nat.le_add_right _ _) 1 rfl

/-! ### Products of power sums -/

/-- The product `p_{μ₁} p_{μ₂} ⋯`. -/
noncomputable def pMon (μ : YoungDiagram) : SymF := ∏ i : Fin (μ.colLen 0), X (μ.rowLen i - 1)

lemma expo_pos (i : Fin (μ.colLen 0)) : 0 < μ.rowLen i :=
  Nat.zero_lt_of_lt (YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 i.2))

open scoped Classical in
lemma coeff_pMon (n : ℕ) (μ : YoungDiagram) (a : Fin n →₀ ℕ) : (toVars n (pMon μ)).coeff a =
    ∑ φ : Fin (μ.colLen 0) → Fin n,
      if ∑ i, Finsupp.single (φ i) (μ.rowLen i) = a then (1 : ℝ) else 0 := by
  have h1 : toVars n (pMon μ) = ∑ φ : Fin (μ.colLen 0) → Fin n,
      monomial (∑ i, Finsupp.single (φ i) (μ.rowLen i)) (1 : ℝ) := by
    rw [pMon, map_prod]
    simp only [toVars_X, Nat.sub_add_cancel (expo_pos _), psum, Finset.prod_univ_sum,
      Fintype.piFinset_univ, monomial_sum_one, X_pow_eq_monomial]
  rw [h1, coeff_sum]
  simp only [coeff_monomial]

lemma sum_sub_le_sub {ι : Type*} (s : Finset ι) (f : ι → ℕ) (t : ℕ) :
    ∑ i ∈ s, (f i - t) ≤ (∑ i ∈ s, f i) - t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi]; omega

lemma under_of_coeff_pMon {a : Fin n →₀ ℕ} (h : (toVars n (pMon μ)).coeff a ≠ 0) :
    Under (dtail μ) (tail a) := by
  classical
  rw [coeff_pMon] at h
  obtain ⟨φ, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain rfl : ∑ i, Finsupp.single (φ i) (μ.rowLen i) = a := by
    by_contra h2; exact h1 (ite_eq_right h2)
  have h2 : ∀ j, (∑ i, Finsupp.single (φ i) (μ.rowLen i)) j =
      ∑ i ∈ univ.filter fun i => φ i = j, μ.rowLen i := fun j => by
    rw [Finsupp.finsetSum_apply, sum_filter]
    exact sum_congr rfl fun i _ => Finsupp.single_apply
  have h3 : ∀ t, dtail μ t = ∑ j, ∑ i ∈ univ.filter fun i => φ i = j, (μ.rowLen i - t) :=
    fun t => by
      rw [sum_fiberwise]
      exact (Fin.sum_univ_eq_sum_range (fun i => μ.rowLen i - t) _).symm
  constructor
  · rw [h3, tail]
    simp only [h2, Nat.sub_zero]
  · intro t
    rw [h3, tail]
    simp only [h2]
    exact sum_le_sum fun j _ => sum_sub_le_sub _ _ _

lemma mCoeff_pMon_self (μ : YoungDiagram) : 0 < mCoeff μ (pMon μ) := by
  classical
  rw [← coeff_toVars (pMon μ) (a := expF _ μ) (tail_expo le_rfl), coeff_pMon]
  refine sum_pos' (fun φ _ => by split_ifs <;> norm_num) ⟨id, mem_univ _, ?_⟩
  rw [ite_eq_left]
  · exact one_pos
  · ext j
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, expo]

lemma mCoeff_eq_coeff (ν : YoungDiagram) (f : SymF) :
    mCoeff ν f = (toVars (ν.colLen 0) f).coeff (expF _ ν) := rfl

lemma mCoeff_pMon_eq_zero (h : ν ∉ upperSet μ) (h1 : ν ≠ μ) : mCoeff ν (pMon μ) = 0 := by
  by_contra h2
  have h3 := under_of_coeff_pMon (μ := μ) h2
  rw [coe_expF, tail_expo le_rfl] at h3
  exact h (mem_upperSet.2 ⟨h3, fun h4 => h1 (dtail_injective h4.symm)⟩)

/-- Every monomial in the power sums is a product `p_{μ₁} p_{μ₂} ⋯`. -/
lemma exists_pMon (ρ : ℕ →₀ ℕ) : ∃ μ, monomial ρ (1 : ℝ) = pMon μ := by
  set l := (Finsupp.toMultiset ρ).toList with hl
  obtain ⟨μ, h1, π, h2⟩ := exists_perm fun i : Fin l.length => l.get i + 1
  have h3 : μ.colLen 0 = l.length := by
    refine le_antisymm h1 (not_lt.1 fun h4 => ?_)
    have h5 := congrFun h2 (π.symm ⟨μ.colLen 0, h4⟩)
    simp only [Function.comp, Equiv.apply_symm_apply, expo, rowLen_eq_zero le_rfl le_rfl] at h5
    omega
  refine ⟨μ, ?_⟩
  have h4 : pMon μ = ∏ i : Fin l.length, X (μ.rowLen i - 1) := by
    rw [pMon]
    exact Fintype.prod_equiv (finCongr h3) _ _ fun i => rfl
  have h5 : ∀ i : Fin l.length, μ.rowLen (π i) - 1 = l.get i := fun i => by
    have := congrFun h2 i
    simp only [Function.comp, expo] at this
    omega
  rw [h4, ← Equiv.prod_comp π]
  simp only [h5]
  have h6 : ∏ i : Fin l.length, (X (l.get i) : SymF) = (l.map X).prod := by
    rw [← List.prod_ofFn]
    congr 1
    refine List.ext_get (by simp) fun i _ _ => by simp
  rw [h6, ← Multiset.prod_coe, ← Multiset.map_coe, hl, Multiset.coe_toList,
    Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index
      (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), monomial_eq, C_1, one_mul]

/-! ### The monomial symmetric functions -/

/-- The monomial symmetric function, constructed by recursion downward from the top of the
dominance order. The definition for use is `mFun`. -/
noncomputable def mRec (μ : YoungDiagram) : SymF :=
  (mCoeff μ (pMon μ))⁻¹ • (pMon μ - ∑ ν : upperSet μ, mCoeff ν.1 (pMon μ) • mRec ν.1)
termination_by height μ
decreasing_by exact height_lt ν.2

open scoped Classical in
lemma mCoeff_mRec (μ κ : YoungDiagram) : mCoeff κ (mRec μ) = if κ = μ then 1 else 0 := by
  induction h : height μ using Nat.strong_induction_on generalizing μ with
  | _ N ih =>
  subst h
  have h1 : mCoeff κ (∑ ν : upperSet μ, mCoeff ν.1 (pMon μ) • mRec ν.1) =
      if κ ∈ upperSet μ then mCoeff κ (pMon μ) else 0 := by
    rw [sum_coe_sort (upperSet μ) fun ν => mCoeff ν (pMon μ) • mRec ν, map_sum,
      sum_congr rfl fun ν hν => by
        rw [map_smul, ih _ (height_lt hν) ν rfl, smul_eq_mul, mul_ite, mul_one, mul_zero],
      sum_ite_eq]
  rw [mRec, map_smul, map_sub, h1, smul_eq_mul]
  by_cases h2 : κ = μ
  · subst h2
    rw [ite_eq_right fun h3 => (mem_upperSet.1 h3).2 rfl, sub_zero, ite_eq_left rfl]
    exact inv_mul_cancel₀ (mCoeff_pMon_self κ).ne'
  · rw [ite_eq_right h2]
    by_cases h3 : κ ∈ upperSet μ
    · rw [ite_eq_left h3, sub_self, mul_zero]
    · rw [ite_eq_right h3, mCoeff_pMon_eq_zero h3 h2, sub_zero, mul_zero]

lemma span_mRec : Submodule.span ℝ (Set.range mRec) = ⊤ := by
  have h1 : ∀ μ, pMon μ ∈ Submodule.span ℝ (Set.range mRec) := fun μ => by
    have h2 : pMon μ = mCoeff μ (pMon μ) • mRec μ +
        ∑ ν : upperSet μ, mCoeff ν.1 (pMon μ) • mRec ν.1 := by
      rw [mRec, smul_inv_smul₀ (mCoeff_pMon_self μ).ne', sub_add_cancel]
    rw [h2]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩))
      (Submodule.sum_mem _ fun ν _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν.1, rfl⟩))
  refine Submodule.eq_top_iff'.2 fun f => ?_
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun ρ _ => ?_
  obtain ⟨μ, hμ⟩ := exists_pMon ρ
  rw [show monomial ρ (f.coeff ρ) = f.coeff ρ • (monomial ρ 1 : SymF) by
    rw [smul_monomial, smul_eq_mul, mul_one], hμ]
  exact Submodule.smul_mem _ _ (h1 μ)

/-- A symmetric function is determined by its coefficients. -/
theorem symF_ext {f g : SymF} (h : ∀ μ, mCoeff μ f = mCoeff μ g) : f = g := by
  classical
  rw [← sub_eq_zero]
  have h1 : f - g ∈ Submodule.span ℝ (Set.range mRec) := span_mRec ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 h1
  have h2 : ∀ κ, c κ = 0 := fun κ => by
    have h3 := congrArg (mCoeff κ) hc
    rw [map_sub, h, sub_self, Finsupp.sum, map_sum, sum_congr rfl fun ν _ => by
      rw [map_smul, mCoeff_mRec, smul_eq_mul, mul_ite, mul_one, mul_zero], sum_ite_eq] at h3
    by_cases h4 : κ ∈ c.support
    · rwa [ite_eq_left h4] at h3
    · exact Finsupp.notMem_support_iff.1 h4
  rw [← hc, show c = 0 from Finsupp.ext h2, Finsupp.sum_zero_index]

/-- `toVars n` for all `n` together is injective. -/
theorem toVars_injective {f g : SymF} (h : ∀ n, toVars n f = toVars n g) : f = g :=
  symF_ext fun μ => by rw [mCoeff_eq_coeff, mCoeff_eq_coeff, h]

open scoped Classical in
lemma coeff_mSym' (n : ℕ) (μ : YoungDiagram) (a : Fin n →₀ ℕ) :
    (mSym n μ).coeff a = if tail a = dtail μ then 1 else 0 := by
  rw [mSym]
  split_ifs with h1 h2 h2
  · obtain ⟨-, π, h3⟩ := tail_eq_dtail_iff.1 h2
    simp only [coeff_sum, GindikinRank.prod_X_pow, coeff_monomial]
    have h5 : (a : Fin n → ℕ) ∈ orbit n μ := mem_image.2 ⟨π, mem_univ _, h3.symm⟩
    rw [sum_eq_single_of_mem _ h5 fun b _ hb => ite_eq_right fun (h4 : _ = a) =>
      hb (by rw [← h4]; rfl), ite_eq_left]
    exact Finsupp.ext fun _ => rfl
  · simp only [coeff_sum, GindikinRank.prod_X_pow, coeff_monomial]
    refine sum_eq_zero fun b hb => ite_eq_right fun (h3 : _ = a) => h2 ?_
    obtain ⟨π, -, h4⟩ := mem_image.1 hb
    exact tail_eq_dtail_iff.2 ⟨h1, π, by rw [h4, ← h3]; rfl⟩
  · exact absurd (tail_eq_dtail_iff.1 h2).1 h1
  · exact coeff_zero' a

/-- There is exactly one symmetric function that restricts to the monomial symmetric polynomial
`m_μ(x₁, …, x_n)` for every `n`. -/
theorem existsUnique_mFun (μ : YoungDiagram) : ∃! f : SymF, ∀ n, toVars n f = mSym n μ := by
  classical
  refine ⟨mRec μ, fun n => MvPolynomial.ext _ _ fun a => ?_, fun g hg =>
    toVars_injective fun n => ?_⟩
  · obtain ⟨κ, hκ⟩ := exists_dtail a
    rw [coeff_toVars _ hκ, mCoeff_mRec, coeff_mSym', hκ]
    simp only [dtail_injective.eq_iff]
  · rw [hg]
    refine (MvPolynomial.ext _ _ fun a => ?_)
    obtain ⟨κ, hκ⟩ := exists_dtail a
    rw [coeff_toVars _ hκ, mCoeff_mRec, coeff_mSym', hκ]
    simp only [dtail_injective.eq_iff]

/-- The monomial symmetric function `m_μ`. -/
noncomputable def mFun (μ : YoungDiagram) : SymF := (existsUnique_mFun μ).choose

theorem toVars_mFun (n : ℕ) (μ : YoungDiagram) : toVars n (mFun μ) = mSym n μ :=
  (existsUnique_mFun μ).choose_spec.1 n

open scoped Classical in
lemma mCoeff_mFun (μ κ : YoungDiagram) : mCoeff κ (mFun μ) = if κ = μ then 1 else 0 := by
  rw [mCoeff_eq_coeff, toVars_mFun, coeff_mSym', coe_expF, tail_expo le_rfl]
  simp only [dtail_injective.eq_iff]

lemma mFun_eq_mRec : mFun = mRec := funext fun μ => symF_ext fun κ => by
  classical rw [mCoeff_mFun, mCoeff_mRec]

/-- The monomial symmetric functions span `Λ`. -/
theorem span_mFun : Submodule.span ℝ (Set.range mFun) = ⊤ := by rw [mFun_eq_mRec, span_mRec]

/-- A symmetric function is the sum of its coefficients times the `m_μ`. -/
lemma eq_sum_mFun {f : SymF} {S : Finset YoungDiagram} (h : ∀ μ, mCoeff μ f ≠ 0 → μ ∈ S) :
    f = ∑ μ ∈ S, mCoeff μ f • mFun μ := by
  classical
  refine symF_ext fun κ => ?_
  rw [map_sum, sum_congr rfl fun ν _ => by
    rw [map_smul, mCoeff_mFun, smul_eq_mul, mul_ite, mul_one, mul_zero], sum_ite_eq]
  by_cases h1 : κ ∈ S
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    exact not_not.1 fun h2 => h1 (h κ h2)

end JackFunctions
