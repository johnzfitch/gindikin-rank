/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3: the grading `Λ = ⨁ Λ_n`.

The power sum `p_k` has degree `k`. The parts `Λ_n` of different degrees are orthogonal, `m_μ` and
`P_μ` belong to `Λ_n` for `n = |μ|`, and the `P_μ` with `|μ| = n` form a basis of `Λ_n`. The file
also shows that `toVars n` maps `Λ` onto the symmetric polynomials in `n` variables and is
injective on `Λ_m` for `m ≤ n`.
-/
import GindikinRank.Stabilize
import JackFunctions.Spectrum
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

namespace JackFunctions

open Finset MvPolynomial GindikinRank

variable {α : ℝ} {μ ν : YoungDiagram} {m n : ℕ}

/-- The part `Λ_n` of degree `n` of the ring of symmetric functions; `p_{k+1}` has degree
`k + 1`. -/
noncomputable def symDeg (n : ℕ) : Submodule ℝ SymF :=
  weightedHomogeneousSubmodule ℝ (fun k : ℕ => k + 1) n

lemma mem_symDeg {f : SymF} :
    f ∈ symDeg n ↔ IsWeightedHomogeneous (fun k : ℕ => k + 1) f n := Iff.rfl

/-- The parts of different degrees are orthogonal. -/
theorem zForm_of_degree_ne (α : ℝ) (h : m ≠ n) {f g : SymF} (hf : f ∈ symDeg m)
    (hg : g ∈ symDeg n) : zForm α f g = 0 := by
  rw [zForm_apply]
  refine sum_eq_zero fun a ha => ?_
  have h1 : g.coeff a = 0 := by_contra fun h1 => h ((hf (mem_support_iff.1 ha)).symm.trans (hg h1))
  rw [h1]; simp

lemma card_eq_of_mem_lowerSet (h : ν ∈ lowerSet μ.card μ) : ν.card = μ.card := by
  have h1 := (mem_lowerSet_iff.1 h).1.1
  rwa [dtail_zero, dtail_zero] at h1

lemma pMon_mem (μ : YoungDiagram) : pMon μ ∈ symDeg μ.card := by
  have h1 := IsWeightedHomogeneous.prod (w := fun k : ℕ => k + 1) univ
    (fun i : Fin (μ.colLen 0) => (X (μ.rowLen i - 1) : SymF)) (fun i => μ.rowLen i) fun i _ => by
      have h2 := isWeightedHomogeneous_X ℝ (fun k : ℕ => k + 1) (μ.rowLen i - 1)
      have h3 := expo_pos i
      rwa [Nat.sub_add_cancel h3] at h2
  rwa [Fin.sum_univ_eq_sum_range (fun i => μ.rowLen i), sum_rowLen le_rfl] at h1

/-- `m_μ` has degree `|μ|`. -/
theorem mFun_mem (μ : YoungDiagram) : mFun μ ∈ symDeg μ.card := by
  rw [mFun_eq_mRec]
  induction h : height μ using Nat.strong_induction_on generalizing μ with
  | _ k ih =>
    rw [mRec]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (pMon_mem μ)
      (Submodule.sum_mem _ fun ν _ => Submodule.smul_mem _ _ ?_))
    have h1 : μ.card = ν.1.card := by
      have h2 := (mem_upperSet.1 ν.2).1.1
      rwa [dtail_zero, dtail_zero] at h2
    rw [h1]
    exact ih _ (h ▸ height_lt ν.2) ν.1 rfl

/-- `P_μ` has degree `|μ|`. -/
theorem jackFun_mem (hα : 0 < α) (μ : YoungDiagram) : jackFun α μ ∈ symDeg μ.card := by
  obtain ⟨c, hc⟩ := (isJackFun_jackFun hα μ).triangular
  rw [hc]
  refine Submodule.add_mem _ (mFun_mem μ) (Submodule.sum_mem _ fun ν hν =>
    Submodule.smul_mem _ _ ?_)
  rw [← card_eq_of_mem_lowerSet hν]
  exact mFun_mem ν

/-- The Jack symmetric functions are linearly independent. -/
theorem linearIndependent_jackFun (hα : 0 < α) : LinearIndependent ℝ (jackFun α) := by
  rw [linearIndependent_iff']
  intro s c hc ν hν
  have h1 := congrArg (fun f => zForm α f (jackFun α ν)) hc
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_zero,
    LinearMap.zero_apply, smul_eq_mul] at h1
  rw [sum_eq_single_of_mem ν hν fun κ _ hκ => by rw [jackFun_orthogonal hα hκ, mul_zero]] at h1
  exact (mul_eq_zero.1 h1).resolve_right (normSq_pos hα ν).ne'

/-- The Jack symmetric functions `P_μ` with `|μ| = n` span `Λ_n`. With
`linearIndependent_jackFun` they form a basis of `Λ_n`. -/
theorem span_jackFun_degree (hα : 0 < α) (n : ℕ) :
    Submodule.span ℝ (jackFun α '' {μ | μ.card = n}) = symDeg n := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) fun f hf => ?_
  · rintro _ ⟨μ, rfl, rfl⟩
    exact jackFun_mem hα μ
  · obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
      (span_jackFun hα ▸ Submodule.mem_top : f ∈ Submodule.span ℝ (Set.range (jackFun α)))
    have h1 := weightedHomogeneousComponent_of_mem (m := n) hf
    rw [ite_eq_left rfl, ← hc, Finsupp.sum, map_sum] at h1
    rw [← hc, Finsupp.sum, ← h1]
    refine Submodule.sum_mem _ fun ν _ => ?_
    rw [map_smul, weightedHomogeneousComponent_of_mem (jackFun_mem hα ν)]
    refine Submodule.smul_mem _ _ ?_
    split_ifs with h2
    · exact Submodule.subset_span ⟨ν, h2.symm, rfl⟩
    · exact Submodule.zero_mem _

/-- `Λ_n` has finite dimension. -/
theorem finiteDimensional_symDeg (n : ℕ) : FiniteDimensional ℝ (symDeg n) := by
  rw [← span_jackFun_degree one_pos n]
  refine FiniteDimensional.span_of_finite ℝ (((finite_card_le n).subset ?_).image _)
  exact fun μ hμ => le_of_eq hμ

/-- The space `V_N` of Definition 8.1 inside `Λ`: the `P_μ` with `|μ| ≤ N` form a basis of their
span. The pairing of `GindikinRank.Pairing` is defined for every space with a basis indexed by these
diagrams, so it applies to this one. -/
noncomputable def jackFunBasis (hα : 0 < α) (N : ℕ) : Module.Basis (Diag N) ℝ
    (Submodule.span ℝ (Set.range fun μ : Diag N => jackFun α μ.1)) :=
  Module.Basis.span ((linearIndependent_jackFun hα).comp _ Subtype.val_injective)

lemma jackFunBasis_apply (hα : 0 < α) {N : ℕ} (μ : Diag N) :
    (jackFunBasis hα N μ : SymF) = jackFun α μ.1 :=
  congrArg Subtype.val (Module.Basis.span_apply _ _)

/-! ### The symmetric polynomials -/

lemma mCoeff_of_degree {f : SymF} (hf : f ∈ symDeg m) (h : ν.card ≠ m) : mCoeff ν f = 0 := by
  rw [← span_jackFun_degree one_pos m] at hf
  refine (Submodule.span_le (p := LinearMap.ker (mCoeff ν))).2 ?_ hf
  rintro _ ⟨μ, rfl, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  by_contra h1
  have h2 := (C_mem_suppW.1 (C_jackFun_mem one_pos μ) ν h1).1
  rw [dtail_zero, dtail_zero] at h2
  exact h h2

/-- On the part of degree `m ≤ n` the map `toVars n` is injective. -/
theorem toVars_injOn_degree (h : m ≤ n) : Set.InjOn (toVars n) (symDeg m : Set SymF) := by
  intro f hf g hg hfg
  refine symF_ext fun ν => ?_
  by_cases h1 : ν.card = m
  · have h2 : tail (expF n ν) = dtail ν := tail_expo ((colLen_le_card ν).trans (h1.trans_le h))
    rw [← coeff_toVars f h2, ← coeff_toVars g h2, hfg]
  · rw [mCoeff_of_degree hf h1, mCoeff_of_degree hg h1]

/-- `toVars n` maps `Λ` onto the symmetric polynomials in `n` variables. -/
theorem exists_toVars_eq (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    ∃ f : SymF, toVars n f = p := by
  classical
  choose κ hκ using fun a : Fin n →₀ ℕ => exists_dtail a
  refine ⟨∑ ν ∈ p.support.image κ, p.coeff (expF n ν) • mFun ν, MvPolynomial.ext _ _ fun a => ?_⟩
  have h1 : p.coeff a = p.coeff (expF n (κ a)) := by
    obtain ⟨-, π, h2⟩ := tail_eq_dtail_iff.1 (hκ a)
    exact (coeff_eq_of_perm hp π fun i => (congrFun h2 i).symm).symm
  rw [coeff_toVars _ (hκ a), map_sum, sum_congr rfl fun ν _ => by
    rw [map_smul, mCoeff_mFun, smul_eq_mul, mul_ite, mul_one, mul_zero], sum_ite_eq, h1]
  split_ifs with h2
  · rfl
  · refine (by_contra fun h3 => h2 (mem_image_of_mem κ (mem_support_iff.2 ?_)))
    rw [h1]
    exact fun h4 => h3 h4.symm

end JackFunctions
