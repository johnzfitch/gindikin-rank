/-
"The Barnes--Gindikin Symbol at Fractional Rank", Theorem 12.2: the monic Jack polynomials
`P_λ^{(1/D)}(x₁, …, x_n)` and the properties that the theorem uses. Also the part of Proposition 8.7
on the Jack polynomials in `j` variables.

Mathlib has no Jack polynomials. They are defined here by the two properties that determine them
(Macdonald, Ch. VI, Section 10): `P_λ` is the monomial symmetric polynomial `m_λ` plus a combination
of the `m_μ` with `μ` below `λ` in the dominance order, and `P_λ` is orthogonal to these `m_μ` for
the scalar product of `GindikinRank.TorusForm`. Existence and uniqueness are proved. That `P_λ` and
`P_μ` are orthogonal also when `λ` and `μ` are not comparable is part of Macdonald's theory and is
not used here.

The paper takes the bound on `P_λ(1, …, 1)` from the evaluation formula. Here it follows from the
minimal property: the norm of `P_λ` is at most the norm of `m_λ`, and the coefficients are bounded
by the norm.
-/
import GindikinRank.PivotGrowth
import GindikinRank.TorusForm
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

namespace GindikinRank

open Finset MvPolynomial

variable {D : ℝ} {μ ν : YoungDiagram} {n : ℕ}

/-! ### Monomial symmetric polynomials and the dominance order -/

/-- The exponent vector `(μ₁, …, μ_n)`. -/
def expo (n : ℕ) (μ : YoungDiagram) (i : Fin n) : ℕ := μ.rowLen i

/-- The distinct rearrangements of `(μ₁, …, μ_n)`. -/
def orbit (n : ℕ) (μ : YoungDiagram) : Finset (Fin n → ℕ) :=
  univ.image fun σ : Equiv.Perm (Fin n) => expo n μ ∘ σ

/-- The monomial symmetric polynomial `m_μ(x₁, …, x_n)`: the sum of the distinct rearrangements of
`x₁^{μ₁} ⋯ x_n^{μ_n}`, and zero if `μ` has more than `n` rows. -/
noncomputable def mSym (n : ℕ) (μ : YoungDiagram) : MvPolynomial (Fin n) ℝ :=
  if μ.colLen 0 ≤ n then ∑ b ∈ orbit n μ, ∏ i, X i ^ b i else 0

/-- The dominance order: `|ν| = |μ|` and `ν₁ + ⋯ + ν_k ≤ μ₁ + ⋯ + μ_k` for all `k`. -/
def Dom (ν μ : YoungDiagram) : Prop :=
  ν.card = μ.card ∧ ∀ k, ∑ i ∈ range k, ν.rowLen i ≤ ∑ i ∈ range k, μ.rowLen i

open scoped Classical in
/-- The partitions with at most `n` rows that lie strictly below `μ` in the dominance order. -/
noncomputable def lowerSet (n : ℕ) (μ : YoungDiagram) : Finset YoungDiagram :=
  (finite_card_le μ.card).toFinset.filter fun ν => ν.colLen 0 ≤ n ∧ Dom ν μ ∧ ν ≠ μ

lemma mem_lowerSet : ν ∈ lowerSet n μ ↔ ν.colLen 0 ≤ n ∧ Dom ν μ ∧ ν ≠ μ := by
  simp only [lowerSet, mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    and_iff_right_iff_imp]
  exact fun h => h.2.1.1.le

lemma prod_X_pow (b : Fin n → ℕ) : (∏ i, X i ^ b i : MvPolynomial (Fin n) ℝ) =
    monomial (Finsupp.equivFunOnFinite.symm b) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl

lemma expo_mem_orbit (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n) :
    expo n μ ∈ orbit n ν ↔ μ = ν := by
  constructor
  · intro h
    obtain ⟨σ, -, hσ⟩ := mem_image.1 h
    have h1 : ∀ μ : YoungDiagram, Antitone (expo n μ) := fun μ i j hij => μ.rowLen_anti _ _ hij
    have h2 := Tuple.unique_antitone (f := expo n ν) (σ := σ) (τ := 1) (by
      change Antitone (expo n ν ∘ σ); rw [show expo n ν ∘ σ = expo n μ from hσ]; exact h1 μ) (h1 ν)
    refine ext_rowLen hμ hν fun i hi => ?_
    have h3 := congrFun (hσ.symm.trans h2) ⟨i, hi⟩
    exact h3
  · rintro rfl
    exact mem_image.2 ⟨1, mem_univ _, rfl⟩

open scoped Classical in
lemma coeff_mSym (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n) :
    (mSym n ν).coeff (Finsupp.equivFunOnFinite.symm (expo n μ)) = if μ = ν then 1 else 0 := by
  rw [mSym, ite_eq_left hν, coeff_sum]
  simp only [prod_X_pow, coeff_monomial, EmbeddingLike.apply_eq_iff_eq, sum_ite_eq',
    expo_mem_orbit hμ hν]

lemma sum_orbit (hμ : μ.colLen 0 ≤ n) {b : Fin n → ℕ} (hb : b ∈ orbit n μ) :
    ∑ i, b i = μ.card := by
  obtain ⟨σ, -, rfl⟩ := mem_image.1 hb
  simp only [Function.comp]
  rw [Equiv.sum_comp σ (expo n μ), ← sum_rowLen hμ]
  exact Fin.sum_univ_eq_sum_range (fun i => μ.rowLen i) n

lemma isHomogeneous_mSym (n : ℕ) (μ : YoungDiagram) : (mSym n μ).IsHomogeneous μ.card := by
  rw [mSym]
  split_ifs with h
  · refine IsHomogeneous.sum _ _ _ fun b hb => ?_
    rw [← sum_orbit h hb]
    refine IsHomogeneous.prod _ _ _ fun i _ => ?_
    simpa using (isHomogeneous_X ℝ i).pow (b i)
  · exact isHomogeneous_zero _ _ _

lemma isSymmetric_mSym (n : ℕ) (μ : YoungDiagram) : (mSym n μ).IsSymmetric := by
  intro e
  rw [mSym]
  split_ifs with h
  · rw [map_sum]
    refine sum_nbij' (fun b => b ∘ e.symm) (fun b => b ∘ e) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      obtain ⟨σ, -, rfl⟩ := mem_image.1 hb
      exact mem_image.2 ⟨e.symm.trans σ, mem_univ _, rfl⟩
    · intro b hb
      obtain ⟨σ, -, rfl⟩ := mem_image.1 hb
      exact mem_image.2 ⟨e.trans σ, mem_univ _, rfl⟩
    · intro b _; ext i; simp
    · intro b _; ext i; simp
    · intro b _
      simp only [map_prod, map_pow, rename_X]
      refine Fintype.prod_equiv e _ _ fun i => ?_
      simp
  · exact map_zero _

/-- A strictly monotone rank for the dominance order. -/
def domRank (n : ℕ) (μ : YoungDiagram) : ℕ := ∑ k ∈ range (n + 1), ∑ i ∈ range k, μ.rowLen i

lemma domRank_lt (hμ : μ.colLen 0 ≤ n) (h : ν ∈ lowerSet n μ) : domRank n ν < domRank n μ := by
  obtain ⟨h1, h2, h3⟩ := mem_lowerSet.1 h
  refine lt_of_le_of_ne (sum_le_sum fun k _ => h2.2 k) fun h4 => h3 ?_
  have h5 := (sum_eq_sum_iff_of_le fun k _ => h2.2 k).1 h4
  refine ext_rowLen h1 hμ fun i hi => ?_
  have h6 := h5 i (mem_range.2 (by omega))
  have h7 := h5 (i + 1) (mem_range.2 (by omega))
  rw [sum_range_succ, sum_range_succ, h6] at h7
  exact Nat.add_left_cancel h7

lemma linearIndependent_mSym (S : Finset YoungDiagram) (hS : ∀ ν ∈ S, ν.colLen 0 ≤ n) :
    LinearIndependent ℝ fun ν : S => mSym n ν.1 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc ν
  have h1 := congrArg (fun P => P.coeff (Finsupp.equivFunOnFinite.symm (expo n ν.1))) hc
  simp only [coeff_sum, coeff_smul, coeff_mSym (hS _ ν.2) (hS _ (Subtype.prop _)), smul_eq_mul,
    mul_ite, mul_one, mul_zero] at h1
  rw [sum_eq_single_of_mem ν (mem_univ _) fun κ _ hκ => by
    rw [ite_eq_right fun h => hκ (Subtype.ext h.symm)], ite_eq_left rfl] at h1
  exact h1

/-! ### Definition of the Jack polynomials -/

/-- The two properties that determine the monic Jack polynomial `P_μ^{(1/D)}(x₁, …, x_n)`. -/
structure IsJack (D : ℝ) (n : ℕ) (μ : YoungDiagram) (P : MvPolynomial (Fin n) ℝ) : Prop where
  /-- `P = m_μ + ∑_{ν < μ} c_ν m_ν` in the dominance order. -/
  triangular : ∃ c : YoungDiagram → ℝ, P = mSym n μ + ∑ ν ∈ lowerSet n μ, c ν • mSym n ν
  /-- `P` is orthogonal to `m_ν` for `ν < μ`. -/
  orthogonal : ∀ ν ∈ lowerSet n μ, torusForm D P (mSym n ν) = 0

/-- Orthogonal projection for a positive definite form. -/
lemma exists_orthogonal {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ v, B v v = 0 → v = 0) {u : ι → V}
    (hu : LinearIndependent ℝ u) (v : V) :
    ∃! c : ι → ℝ, ∀ i, B (v + ∑ j, c j • u j) (u i) = 0 := by
  set T : (ι → ℝ) →ₗ[ℝ] ι → ℝ :=
    LinearMap.pi fun i => (B.flip (u i)).comp (Fintype.linearCombination ℝ u) with hT
  have hT1 : ∀ c i, T c i = B (∑ j, c j • u j) (u i) := fun c i => rfl
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun c hc => ?_
    have h1 : ∑ j, c j • u j = 0 := by
      refine hB _ ?_
      rw [map_sum]
      refine sum_eq_zero fun i _ => ?_
      rw [map_smul, ← hT1, hc]; simp
    exact funext (Fintype.linearIndependent_iff.1 hu c h1)
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.1 hinj fun i => -B v (u i)
  refine ⟨c, fun i => ?_, fun c' hc' => hinj (funext fun i => ?_)⟩
  · rw [map_add, LinearMap.add_apply, ← hT1, hc]; ring
  · have h1 := hc' i
    rw [map_add, LinearMap.add_apply, ← hT1] at h1
    rw [hc]; linarith

/-- Existence and uniqueness of the Jack polynomials. -/
theorem existsUnique_isJack (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) : ∃! P, IsJack D n μ P := by
  have hli := linearIndependent_mSym (lowerSet n μ) fun ν hν => (mem_lowerSet.1 hν).1
  obtain ⟨c, hc, huniq⟩ := exists_orthogonal (torusBilin hD n) (fun P => torusBilin_definite hD) hli
    (mSym n μ)
  have h0 : ∀ P ν, torusForm D P (mSym n ν) = 0 ↔ torusBilin hD n P (mSym n ν) = 0 := fun P ν => by
    rw [torusBilin_apply, ← Complex.ofReal_eq_zero, torusForm_re]
  classical
  have h1 : ∀ c : YoungDiagram → ℝ, ∑ ν ∈ lowerSet n μ, c ν • mSym n ν =
      ∑ ν : lowerSet n μ, c ν • mSym n ν.1 := fun c =>
    (sum_coe_sort (lowerSet n μ) fun ν => c ν • mSym n ν).symm
  refine ⟨mSym n μ + ∑ ν : lowerSet n μ, c ν • mSym n ν.1, ⟨⟨fun ν => if h : ν ∈ lowerSet n μ then
    c ⟨ν, h⟩ else 0, ?_⟩, fun ν hν => (h0 _ _).2 (hc ⟨ν, hν⟩)⟩, ?_⟩
  · rw [h1]; simp
  · rintro P ⟨⟨c', rfl⟩, hP⟩
    rw [h1] at hP ⊢
    have h2 := huniq (fun ν => c' ν.1) fun ν => (h0 _ _).1 (hP ν.1 ν.2)
    simp only [← h2]

/-- The monic Jack polynomial `P_μ^{(1/D)}` in `n` variables, with its real coefficients. -/
noncomputable def jackPoly (D : ℝ) (n : ℕ) (μ : YoungDiagram) : MvPolynomial (Fin n) ℝ :=
  Classical.epsilon (IsJack D n μ)

lemma isJack_jackPoly (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) : IsJack D n μ (jackPoly D n μ) :=
  Classical.epsilon_spec (existsUnique_isJack hD n μ).exists

lemma jackPoly_eq_zero (hD : 0 < D) (h : n < μ.colLen 0) : jackPoly D n μ = 0 := by
  obtain ⟨c, hc⟩ := (isJack_jackPoly hD n μ).triangular
  rw [hc, mSym, ite_eq_right (not_le.2 h), zero_add]
  refine sum_eq_zero fun ν hν => absurd ?_ (not_le.2 h)
  obtain ⟨h1, h2, -⟩ := mem_lowerSet.1 hν
  by_contra h3
  -- the first `n` rows of `μ` contain all cells, and row `n + 1` is not empty
  have h4 := h2.2 n
  rw [sum_rowLen h1, h2.1, ← sum_rowLen (le_refl (μ.colLen 0)),
    ← sum_sdiff (range_subset_range.2 h.le), add_le_iff_nonpos_left, nonpos_iff_eq_zero,
    sum_eq_zero_iff] at h4
  have h5 := h4 n (mem_sdiff.2 ⟨mem_range.2 h, notMem_range_self⟩)
  have h6 := YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 h)
  omega

/-- The function `P_μ^{(1/D)}(x₁, …, x_n)` on `ℂⁿ`. -/
noncomputable def jack (D : ℝ) (n : ℕ) (μ : YoungDiagram) (x : Fin n → ℂ) : ℂ :=
  aeval x (jackPoly D n μ)

/-! ### First properties -/

/-- The Jack polynomials are symmetric. -/
theorem isSymmetric_jackPoly (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) :
    (jackPoly D n μ).IsSymmetric := by
  obtain ⟨c, hc⟩ := (isJack_jackPoly hD n μ).triangular
  intro e
  rw [hc, map_add, map_sum, isSymmetric_mSym n μ e]
  congr 1
  exact sum_congr rfl fun ν _ => by rw [map_smul, isSymmetric_mSym n ν e]

lemma jack_comp_perm (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) (e : Equiv.Perm (Fin n))
    (x : Fin n → ℂ) : jack D n μ (x ∘ e) = jack D n μ x := by
  rw [jack, ← aeval_rename, isSymmetric_jackPoly hD n μ e, jack]

lemma isHomogeneous_jackPoly (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) :
    (jackPoly D n μ).IsHomogeneous μ.card := by
  obtain ⟨c, hc⟩ := (isJack_jackPoly hD n μ).triangular
  rw [hc]
  refine (isHomogeneous_mSym n μ).add (IsHomogeneous.sum _ _ _ fun ν hν => ?_)
  have h1 := isHomogeneous_mSym n ν
  rw [(mem_lowerSet.1 hν).2.1.1] at h1
  rw [smul_eq_C_mul]
  exact h1.C_mul _

lemma jackPoly_degree (hD : 0 < D) {b : Fin n →₀ ℕ} (hb : b ∈ (jackPoly D n μ).support) :
    ∑ i, b i = μ.card := by
  rw [← isHomogeneous_jackPoly hD n μ (mem_support_iff.1 hb), Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ fun _ => by simp]
  simp

/-- `P_μ` is zero in fewer variables than `μ` has rows. -/
lemma jack_eq_zero (hD : 0 < D) (h : n < μ.colLen 0) (x : Fin n → ℂ) : jack D n μ x = 0 := by
  rw [jack, jackPoly_eq_zero hD h, map_zero]

/-- `P_μ` is homogeneous of degree `|μ|`. -/
lemma jack_smul (hD : 0 < D) (t : ℂ) (n : ℕ) (μ : YoungDiagram) (x : Fin n → ℂ) :
    jack D n μ (fun i => t * x i) = t ^ μ.card * jack D n μ x := by
  rw [jack, jack, aeval_eq_sum', aeval_eq_sum', mul_sum]
  refine sum_congr rfl fun b hb => ?_
  simp only [mul_pow]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, jackPoly_degree hD hb]
  ring

/-- `P_μ` has real coefficients. -/
lemma jack_conj (D : ℝ) (n : ℕ) (μ : YoungDiagram) (x : Fin n → ℂ) :
    jack D n μ (fun i => starRingEnd ℂ (x i)) = starRingEnd ℂ (jack D n μ x) := aeval_conj _ _

lemma differentiable_jack (D : ℝ) (n : ℕ) (μ : YoungDiagram) : Differentiable ℂ (jack D n μ) := by
  unfold jack
  induction jackPoly D n μ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (differentiable_apply i)

/-! ### Growth -/

lemma torusBilin_mSym_le (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) :
    torusBilin hD n (mSym n μ) (mSym n μ) ≤
      (n.factorial : ℝ) ^ 2 * (2 : ℝ) ^ (2 * D * (pairs n).card) := by
  have h1 : ∀ θ, ‖aeval (torusPt θ) (mSym n μ)‖ ≤ n.factorial := fun θ => by
    rw [mSym]
    split_ifs with h
    · rw [map_sum]
      refine (norm_sum_le _ _).trans ?_
      have h2 : ∀ b ∈ orbit n μ,
          ‖aeval (torusPt θ) (∏ i, X i ^ b i : MvPolynomial (Fin n) ℝ)‖ = 1 :=
        fun b _ => by simp [norm_torusPt]
      rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_one]
      have h3 : (orbit n μ).card ≤ n.factorial := by
        refine card_image_le.trans (le_of_eq ?_)
        rw [card_univ, Fintype.card_perm, Fintype.card_fin]
      exact_mod_cast h3
    · simp
  rw [torusBilin_self]
  calc ∫ θ, ‖aeval (torusPt θ) (mSym n μ)‖ ^ 2 * torusWeight D θ ∂haarT n
      ≤ ∫ _, (n.factorial : ℝ) ^ 2 * (2 : ℝ) ^ (2 * D * (pairs n).card) ∂haarT n := by
        refine MeasureTheory.integral_mono (integrable_of_continuous
          (((continuous_aeval_torusPt _).norm.pow 2).mul (continuous_torusWeight hD)))
          (MeasureTheory.integrable_const _) fun θ => ?_
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h1 θ) 2) (torusWeight_le hD θ)
          (torusWeight_nonneg θ) (by positivity)
    _ = _ := by simp

/-- The norm of `P_μ` is at most the norm of `m_μ`. -/
lemma torusBilin_jack_le (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) :
    torusBilin hD n (jackPoly D n μ) (jackPoly D n μ) ≤
      torusBilin hD n (mSym n μ) (mSym n μ) := by
  obtain ⟨⟨c, hc⟩, ho⟩ := isJack_jackPoly hD n μ
  set P := jackPoly D n μ
  set w := ∑ ν ∈ lowerSet n μ, c ν • mSym n ν with hw
  have h1 : torusBilin hD n P w = 0 := by
    rw [hw, map_sum]
    refine sum_eq_zero fun ν hν => ?_
    rw [map_smul, torusBilin_apply, ho ν hν]; simp
  have h2 : torusBilin hD n w P = 0 := by
    rw [torusBilin_apply, torusForm_symm, ← torusBilin_apply hD, h1]
  have h3 : mSym n μ = P - w := by rw [hc, add_sub_cancel_right]
  have h4 : 0 ≤ torusBilin hD n w w := by
    rw [torusBilin_self]
    exact MeasureTheory.integral_nonneg fun θ => mul_nonneg (sq_nonneg _) (torusWeight_nonneg θ)
  rw [h3]
  simp only [map_sub, LinearMap.sub_apply, h1, h2]
  linarith

/-- Proof of Theorem 12.2, second step: for `|x_i| ≤ ρ` the value `|P_μ(x)|` is at most
`C (m + 1)^A ρ^m` with `m = |μ|`, where `C` and `A` depend on `n` and `D` only. -/
theorem exists_jack_le (hD : 0 < D) (n : ℕ) : ∃ (C : ℝ) (A : ℕ), 0 < C ∧
    ∀ (μ : YoungDiagram) (ρ : ℝ) (x : Fin n → ℂ), 0 ≤ ρ → (∀ i, ‖x i‖ ≤ ρ) →
      ‖jack D n μ x‖ ≤ C * ((μ.card : ℝ) + 1) ^ A * ρ ^ μ.card := by
  obtain ⟨A, C, hC, h⟩ := exists_coeff_le hD n
  set K : ℝ := (1 + C * ((n.factorial : ℝ) ^ 2 * (2 : ℝ) ^ (2 * D * (pairs n).card)) / 1) / 2
    with hK
  refine ⟨((A : ℝ) + 1) ^ A * K, n + A, by positivity, fun μ ρ x hρ hx => ?_⟩
  set m : ℝ := (μ.card : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have h1 : ∀ b, |(jackPoly D n μ).coeff b| ≤ ((A : ℝ) + 1) ^ A * (m + 1) ^ A * K := fun b => by
    refine (h (jackPoly D n μ) 1 one_pos b).trans ?_
    have h2 : ((jackPoly D n μ).totalDegree : ℝ) ≤ m := by
      rw [hm]; exact_mod_cast (isHomogeneous_jackPoly hD n μ).totalDegree_le
    have h3 := (torusBilin_jack_le hD n μ).trans (torusBilin_mSym_le hD n μ)
    have h4 : 0 ≤ torusBilin hD n (jackPoly D n μ) (jackPoly D n μ) := by
      rw [torusBilin_self]
      exact MeasureTheory.integral_nonneg fun θ =>
        mul_nonneg (sq_nonneg _) (torusWeight_nonneg θ)
    rw [← mul_pow, hK]
    gcongr
    nlinarith [mul_nonneg (Nat.cast_nonneg A : (0 : ℝ) ≤ A) hm0]
  have h5 : (jackPoly D n μ).support.card ≤ (μ.card + 1) ^ n := by
    have h6 : (jackPoly D n μ).support.card ≤
        (Fintype.piFinset fun _ : Fin n => range (μ.card + 1)).card := by
      refine card_le_card_of_injOn (fun b => ⇑b) (fun b hb => ?_)
        fun b _ b' _ h => DFunLike.coe_injective h
      refine mem_coe.2 (Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_of_le ?_))
      rw [← jackPoly_degree hD hb]
      exact single_le_sum (f := fun i => b i) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rwa [Fintype.card_piFinset_const, card_range] at h6
  rw [jack, aeval_eq_sum']
  calc ‖∑ b ∈ (jackPoly D n μ).support, ((jackPoly D n μ).coeff b : ℂ) * ∏ i, x i ^ b i‖
      ≤ ∑ b ∈ (jackPoly D n μ).support, ((A : ℝ) + 1) ^ A * (m + 1) ^ A * K * ρ ^ μ.card := by
        refine norm_sum_le_of_le _ fun b hb => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod, ← jackPoly_degree hD hb,
          ← prod_pow_eq_pow_sum]
        refine mul_le_mul (h1 b) (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
          (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _
    _ ≤ (m + 1) ^ n * (((A : ℝ) + 1) ^ A * (m + 1) ^ A * K * ρ ^ μ.card) := by
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [hm]; exact_mod_cast h5
    _ = _ := by rw [pow_add]; ring

/-! ### Linear independence -/

open scoped Classical in
lemma coeff_jackPoly (hD : 0 < D) (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n)
    (h : domRank n ν ≤ domRank n μ) :
    (jackPoly D n ν).coeff (Finsupp.equivFunOnFinite.symm (expo n μ)) = if μ = ν then 1 else 0 := by
  obtain ⟨c, hc⟩ := (isJack_jackPoly hD n ν).triangular
  rw [hc, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mSym hμ hν,
    coeff_sum, sum_eq_zero, add_zero]
  intro κ hκ
  rw [coeff_smul, coeff_mSym hμ (mem_lowerSet.1 hκ).1, ite_eq_right, smul_zero]
  rintro rfl
  exact absurd (domRank_lt hν hκ) (not_lt.2 h)

/-- The Jack polynomials in `n` variables of the partitions with at most `n` rows are linearly
independent. -/
theorem jack_independent (hD : 0 < D) (n : ℕ) (F : Finset YoungDiagram) (c : YoungDiagram → ℂ)
    (hF : ∀ μ ∈ F, μ.colLen 0 ≤ n) (h : ∀ x, ∑ μ ∈ F, c μ * jack D n μ x = 0) :
    ∀ μ ∈ F, c μ = 0 := by
  by_contra! h0
  obtain ⟨μ₁, hμ₁, hc₁⟩ := h0
  obtain ⟨μ₀, hμ₀, hmax⟩ := exists_max_image (F.filter fun μ => c μ ≠ 0) (domRank n)
    ⟨μ₁, mem_filter.2 ⟨hμ₁, hc₁⟩⟩
  obtain ⟨hμ₀F, hc₀⟩ := mem_filter.1 hμ₀
  set q : MvPolynomial (Fin n) ℂ := ∑ μ ∈ F, C (c μ) * map (algebraMap ℝ ℂ) (jackPoly D n μ) with hq
  have h1 : q = 0 := by
    refine MvPolynomial.funext fun x => ?_
    rw [map_zero, ← h x, hq, map_sum]
    refine sum_congr rfl fun μ _ => ?_
    rw [map_mul, eval_C, eval_map, jack, aeval_def]
  have h2 := congrArg (fun P => P.coeff (Finsupp.equivFunOnFinite.symm (expo n μ₀))) h1
  simp only [hq, coeff_sum, coeff_C_mul, coeff_map] at h2
  rw [sum_eq_single_of_mem μ₀ hμ₀F fun μ hμ hne => ?_] at h2
  · rw [coeff_jackPoly hD (hF _ hμ₀F) (hF _ hμ₀F) le_rfl] at h2
    rw [ite_eq_left rfl, map_one, mul_one] at h2
    exact hc₀ h2
  · by_cases hcμ : c μ = 0
    · rw [hcμ, zero_mul]
    · rw [coeff_jackPoly hD (hF _ hμ₀F) (hF _ hμ) (hmax μ (mem_filter.2 ⟨hμ, hcμ⟩)),
        ite_eq_right (Ne.symm hne), map_zero, mul_zero]

/-- Linear independence over `ℝ` of the polynomials. -/
theorem linearIndependent_jackPoly (hD : 0 < D) {ι : Type*} [Finite ι] {e : ι → YoungDiagram}
    (he : Function.Injective e) (hn : ∀ i, (e i).colLen 0 ≤ n) :
    LinearIndependent ℝ fun i => jackPoly D n (e i) := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h1 := jack_independent hD n (univ.map ⟨e, he⟩)
    (Function.extend e (fun i => (c i : ℂ)) 0)
    (fun μ hμ => by
      obtain ⟨i, -, rfl⟩ := mem_map.1 hμ
      exact hn i)
    (fun x => by
      rw [sum_map, ← map_zero (aeval (R := ℝ) x), ← hc, map_sum]
      exact sum_congr rfl fun i _ => by
        rw [Function.Embedding.coeFn_mk, he.extend_apply, map_smul, Complex.real_smul, jack])
    (e i) (mem_map.2 ⟨i, mem_univ i, rfl⟩)
  rwa [he.extend_apply, Complex.ofReal_eq_zero] at h1

/-! ### The model spaces of Definition 8.1 and Proposition 8.7 -/

lemma colLen_le_card (μ : YoungDiagram) : μ.colLen 0 ≤ μ.card := by
  rw [← sum_rowLen (le_refl (μ.colLen 0))]
  refine le_trans (by simp) (card_nsmul_le_sum (range (μ.colLen 0)) (fun i => μ.rowLen i) 1
    fun i hi => ?_)
  exact Nat.zero_lt_of_lt (YoungDiagram.mem_iff_lt_rowLen.1
    (YoungDiagram.mem_iff_lt_colLen.2 (mem_range.1 hi)))

/-- The model of Definition 8.1 in `n ≥ N` variables: the Jack polynomials `P_λ(x₁, …, x_n)` with
`|λ| ≤ N` form a basis of their span. The pairing of `GindikinRank.Pairing` is defined for every
space with a basis indexed by these partitions, so it applies to this one. -/
noncomputable def jackBasis (hD : 0 < D) {N : ℕ} (hN : N ≤ n) : Module.Basis (Diag N) ℝ
    (Submodule.span ℝ (Set.range fun μ : Diag N => jackPoly D n μ.1)) :=
  Module.Basis.span (linearIndependent_jackPoly hD Subtype.val_injective fun μ =>
    (colLen_le_card μ.1).trans (μ.2.trans hN))

lemma jackBasis_apply (hD : 0 < D) {N : ℕ} (hN : N ≤ n) (μ : Diag N) :
    (jackBasis hD hN μ : MvPolynomial (Fin n) ℝ) = jackPoly D n μ.1 :=
  congrArg Subtype.val (Module.Basis.span_apply _ _)

/-- Proposition 8.7, "the Jack polynomials in `j` variables": in the cases of equality the null
space of the pairing at `s = jD` is the kernel of the map that sends the basis vector `P_λ` to the
Jack polynomial `P_λ(x₁, …, x_j)`. So the quotient of the model by the null space is the span of the
Jack polynomials in `j` variables of degree at most `N`. -/
theorem collapse_jack {N j : ℕ} {r : ℝ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : Module.Basis (Diag N) ℝ V) (hD : 0 < D)
    (h : r * D ∉ contentSet D ∨ (0 < r ∧ j ≤ ⌈r⌉₊)) :
    LinearMap.ker (P.constr ℝ fun μ : Diag N => jackPoly D j μ.1) =
      LinearMap.ker (pairing P r D (j * D)) := by
  classical
  rw [collapse_ker P hD h]
  refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
  · rw [LinearMap.mem_ker, Module.Basis.constr_apply_fintype] at hv
    simp only [Module.Basis.equivFun_apply] at hv
    have hli := linearIndependent_jackPoly (D := D) (n := j) hD
      (e := fun μ : {μ : Diag N // μ.1.colLen 0 ≤ j} => μ.1.1)
      (Subtype.val_injective.comp Subtype.val_injective) fun μ => μ.2
    have h1 := Fintype.linearIndependent_iff.1 hli (fun μ => P.repr v μ.1) (by
      rw [← hv, ← sum_filter_of_ne (p := fun μ : Diag N => μ.1.colLen 0 ≤ j) fun μ _ hne => ?_]
      · exact (sum_subtype (univ.filter fun μ : Diag N => μ.1.colLen 0 ≤ j) (by simp)
          fun μ => P.repr v μ • jackPoly D j μ.1).symm
      · by_contra h2
        exact hne (by rw [jackPoly_eq_zero hD (not_le.1 h2), smul_zero]))
    rw [← P.sum_repr v]
    refine Submodule.sum_mem _ fun μ _ => ?_
    by_cases h2 : μ.1.colLen 0 ≤ j
    · rw [h1 ⟨μ, h2⟩, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_image_of_mem _ (not_le.1 h2)))
  · rintro _ ⟨μ, hμ, rfl⟩
    change P.constr ℝ _ (P μ) = 0
    rw [Module.Basis.constr_basis]
    exact jackPoly_eq_zero hD hμ

end GindikinRank
