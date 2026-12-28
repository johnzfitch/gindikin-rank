/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3: the Jack symmetric functions
`P_λ^{(α)} ∈ Λ`.

Mathlib has no Jack symmetric functions. They are defined here by two properties: `P_λ` is the
monomial symmetric function `m_λ` plus a combination of the `m_μ` with `μ` below `λ` in the
dominance order, and `P_λ` is orthogonal to these `m_μ` for the scalar product
`⟨p_ρ, p_σ⟩ = δ_{ρσ} z_ρ α^{ℓ(ρ)}`. Existence and uniqueness are elementary. Macdonald (*Symmetric
Functions and Hall Polynomials*, Ch. VI, Section 10) asks in place of the second property that `P_λ`
and `P_μ` are orthogonal for all `λ ≠ μ`. That this holds is the content of `Spectrum.lean`, and
`Characterization.lean` shows that Macdonald's conditions determine the same family.
-/
import JackFunctions.MarkedVariable

namespace JackFunctions

open Finset MvPolynomial GindikinRank

variable {α : ℝ} {μ ν : YoungDiagram}

/-- The two properties that determine the monic Jack symmetric function `P_μ^{(α)}`. -/
structure IsJackFun (α : ℝ) (μ : YoungDiagram) (P : SymF) : Prop where
  /-- `P = m_μ + ∑_{ν < μ} c_ν m_ν` in the dominance order. -/
  triangular : ∃ c : YoungDiagram → ℝ, P = mFun μ + ∑ ν ∈ lowerSet μ.card μ, c ν • mFun ν
  /-- `P` is orthogonal to `m_ν` for `ν < μ`. -/
  orthogonal : ∀ ν ∈ lowerSet μ.card μ, zForm α P (mFun ν) = 0

lemma linearIndependent_mFun (S : Finset YoungDiagram) :
    LinearIndependent ℝ fun ν : S => mFun ν.1 := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc ν
  have h1 := congrArg (mCoeff ν.1) hc
  simp only [map_sum, map_smul, mCoeff_mFun, smul_eq_mul, mul_ite, mul_one, mul_zero,
    map_zero] at h1
  rw [sum_eq_single_of_mem ν (mem_univ _) fun κ _ hκ => by
    rw [ite_eq_right fun h => hκ (Subtype.ext h.symm)], ite_eq_left rfl] at h1
  exact h1

/-- Existence and uniqueness of the Jack symmetric functions. -/
theorem existsUnique_isJackFun (hα : 0 < α) (μ : YoungDiagram) : ∃! P, IsJackFun α μ P := by
  classical
  obtain ⟨c, hc, huniq⟩ := exists_orthogonal (zForm α) (fun P => zForm_self_eq_zero hα)
    (linearIndependent_mFun (lowerSet μ.card μ)) (mFun μ)
  have h1 : ∀ c : YoungDiagram → ℝ, ∑ ν ∈ lowerSet μ.card μ, c ν • mFun ν =
      ∑ ν : lowerSet μ.card μ, c ν • mFun ν.1 := fun c =>
    (sum_coe_sort (lowerSet μ.card μ) fun ν => c ν • mFun ν).symm
  refine ⟨mFun μ + ∑ ν : lowerSet μ.card μ, c ν • mFun ν.1, ⟨⟨fun ν =>
    if h : ν ∈ lowerSet μ.card μ then c ⟨ν, h⟩ else 0, ?_⟩, fun ν hν => hc ⟨ν, hν⟩⟩, ?_⟩
  · rw [h1]; simp
  · rintro P ⟨⟨c', rfl⟩, hP⟩
    rw [h1] at hP ⊢
    have h2 := huniq (fun ν => c' ν.1) fun ν => hP ν.1 ν.2
    simp only [← h2]

/-- The monic Jack symmetric function `P_μ^{(α)}`. All statements about it have the hypothesis
`0 < α`. -/
noncomputable def jackFun (α : ℝ) (μ : YoungDiagram) : SymF := Classical.epsilon (IsJackFun α μ)

theorem isJackFun_jackFun (hα : 0 < α) (μ : YoungDiagram) : IsJackFun α μ (jackFun α μ) :=
  Classical.epsilon_spec (existsUnique_isJackFun hα μ).exists

theorem IsJackFun.eq_jackFun (hα : 0 < α) {P : SymF} (h : IsJackFun α μ P) : P = jackFun α μ :=
  (existsUnique_isJackFun hα μ).unique h (isJackFun_jackFun hα μ)

/-- The restriction to `n` variables is `m_μ` plus lower terms, with coefficients that do not depend
on `n`. -/
theorem toVars_jackFun (hα : 0 < α) (μ : YoungDiagram) : ∃ c : YoungDiagram → ℝ, ∀ n,
    toVars n (jackFun α μ) = mSym n μ + ∑ ν ∈ lowerSet μ.card μ, c ν • mSym n ν := by
  obtain ⟨c, hc⟩ := (isJackFun_jackFun hα μ).triangular
  refine ⟨c, fun n => ?_⟩
  rw [hc, map_add, map_sum, toVars_mFun]
  exact congrArg _ (sum_congr rfl fun ν _ => by rw [map_smul, toVars_mFun])

/-! ### The leading term -/

/-- The elements of `Λ[w]` with exponents at most `μ` in the dominance order. -/
noncomputable abbrev leW (μ : YoungDiagram) : Submodule ℝ (Polynomial SymF) :=
  suppW fun x => Under x (dtail μ)

/-- The elements of `Λ[w]` with exponents strictly below `μ` in the dominance order. -/
noncomputable abbrev ltW (μ : YoungDiagram) : Submodule ℝ (Polynomial SymF) :=
  suppW fun x => SUnder x (dtail μ)

lemma mCoeff_jackFun_self (hα : 0 < α) (μ : YoungDiagram) : mCoeff μ (jackFun α μ) = 1 := by
  classical
  obtain ⟨c, hc⟩ := (isJackFun_jackFun hα μ).triangular
  rw [hc, map_add, map_sum, mCoeff_mFun, ite_eq_left rfl, sum_eq_zero, add_zero]
  intro ν hν
  rw [map_smul, mCoeff_mFun, ite_eq_right, smul_zero]
  rintro rfl
  exact (mem_lowerSet_iff.1 hν).2 rfl

lemma C_jackFun_mem (hα : 0 < α) (μ : YoungDiagram) : Polynomial.C (jackFun α μ) ∈ leW μ := by
  classical
  refine C_mem_suppW.2 fun κ hκ => ?_
  obtain ⟨c, hc⟩ := (isJackFun_jackFun hα μ).triangular
  by_contra h1
  refine hκ ?_
  rw [hc, map_add, map_sum, mCoeff_mFun, ite_eq_right, sum_eq_zero, add_zero]
  · intro ν hν
    rw [map_smul, mCoeff_mFun, ite_eq_right, smul_zero]
    rintro rfl
    exact h1 (mem_lowerSet_iff.1 hν).1
  · rintro rfl
    exact h1 ⟨rfl, le_rfl⟩

/-- `P_μ` is orthogonal to all symmetric functions with exponents strictly below `μ`. -/
lemma zForm_jackFun_of_mem_ltW (hα : 0 < α) {f : SymF} (hf : Polynomial.C f ∈ ltW μ) :
    zForm α (jackFun α μ) f = 0 := by
  rw [eq_sum_mFun (f := f) (S := lowerSet μ.card μ) fun κ hκ =>
    mem_lowerSet_iff.2 (C_mem_suppW.1 hf κ hκ), map_sum]
  exact sum_eq_zero fun ν hν => by
    rw [map_smul, (isJackFun_jackFun hα μ).orthogonal ν hν, smul_zero]

/-- An element at most `μ` whose coefficient at `μ` is zero is strictly below `μ`. -/
lemma C_mem_ltW {f : SymF} (hf : Polynomial.C f ∈ leW μ) (h : mCoeff μ f = 0) :
    Polynomial.C f ∈ ltW μ :=
  C_mem_suppW.2 fun κ hκ => ⟨C_mem_suppW.1 hf κ hκ, fun h1 => by
    rw [dtail_injective h1] at hκ
    exact hκ h⟩

lemma lead_C {n i : ℕ} (hi : i < n) (h : μ.colLen 0 ≤ n) (f : SymF) :
    lead n μ i (Polynomial.C f) = mCoeff μ f := by
  rw [lead_of_lt hi, mark_C, coeff_toVars f (tail_expo h)]

/-- If all leading coefficients of an element at most `μ` are zero, it is strictly below `μ`. -/
lemma mem_ltW_of_lead {F : Polynomial SymF} (hF : F ∈ leW μ)
    (h : ∀ n i, μ.colLen 0 ≤ n → i < n → lead n μ i F = 0) : F ∈ ltW μ := by
  refine mem_suppW.2 fun n o a ha => ⟨mem_suppW.1 hF n o a ha, fun h1 => ha ?_⟩
  obtain ⟨h2, π, h3⟩ := tail_eq_dtail_iff.1 h1
  rw [coeff_mark_perm π o F (b := expF n μ) fun i => congrFun h3 i, ← lead_of_lt (π o).2]
  exact h n _ h2 (π o).2

end JackFunctions
