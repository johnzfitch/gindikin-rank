/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3: the Jack symmetric functions as a
family, and the edge weights of the Jack graph as coefficients.

Macdonald (*Symmetric Functions and Hall Polynomials*, Ch. VI, Section 10) characterizes the `P_μ`
as the family with `P_μ = m_μ + ∑_{ν < μ} c_ν m_ν` for all `μ` and `⟨P_μ, P_ν⟩ = 0` for all
`μ ≠ ν`. The structure `IsJackFun` asks for one `μ` at a time that `P_μ` is orthogonal to the `m_ν`
with `ν < μ`. The first part shows that there is exactly one family as in Macdonald, and that it is
`jackFun` (`existsUnique_jackFamily`, `eq_jackFun_of_family`). The second part shows that
`jackEdge α μ ν` is the coefficient of `P_ν` in every expansion of `p_1 P_μ` in Jack symmetric
functions (`jackEdge_eq_of_sum`), and that it is zero if `ν` is not `μ` with one more cell.
-/
import JackFunctions.Grading
import JackFunctions.Pieri

namespace JackFunctions

open Finset MvPolynomial GindikinRank

variable {α : ℝ} {μ ν : YoungDiagram}

/-! ### The family of the Jack symmetric functions -/

/-- A family with `P_μ = m_μ + ∑_{ν < μ} c_ν m_ν` for all `μ` and `⟨P_μ, P_ν⟩ = 0` for all `μ ≠ ν`
is the family of the Jack symmetric functions. -/
theorem eq_jackFun_of_family (hα : 0 < α) {P : YoungDiagram → SymF}
    (h1 : ∀ μ, ∃ c : YoungDiagram → ℝ, P μ = mFun μ + ∑ ν ∈ lowerSet μ.card μ, c ν • mFun ν)
    (h2 : ∀ μ ν, μ ≠ ν → zForm α (P μ) (P ν) = 0) : P = jackFun α := by
  funext μ
  refine IsJackFun.eq_jackFun hα ⟨h1 μ, fun ν hν => ?_⟩
  -- induction from below in the dominance order
  induction h : level ν using Nat.strong_induction_on generalizing ν with
  | _ k ih =>
    subst h
    obtain ⟨c, hc⟩ := h1 ν
    have h3 := mem_lowerSet_iff.1 hν
    rw [eq_sub_iff_add_eq.2 hc.symm, map_sub, h2 μ ν fun h4 => h3.2 (h4 ▸ rfl), map_sum, zero_sub,
      neg_eq_zero]
    refine sum_eq_zero fun κ hκ => ?_
    have h4 := mem_lowerSet_iff.1 hκ
    rw [map_smul, ih _ (level_lt h4) κ (mem_lowerSet_iff.2 (downClosed_sUnder _ _ _ h4.1 h3)) rfl,
      smul_zero]

/-- There is exactly one family of symmetric functions with `P_μ = m_μ + ∑_{ν < μ} c_ν m_ν` for all
`μ` and `⟨P_μ, P_ν⟩ = 0` for all `μ ≠ ν` (Macdonald, Ch. VI, Section 10). By `eq_jackFun_of_family`
it is `jackFun α`. -/
theorem existsUnique_jackFamily (hα : 0 < α) : ∃! P : YoungDiagram → SymF,
    (∀ μ, ∃ c : YoungDiagram → ℝ, P μ = mFun μ + ∑ ν ∈ lowerSet μ.card μ, c ν • mFun ν) ∧
      ∀ μ ν, μ ≠ ν → zForm α (P μ) (P ν) = 0 :=
  ⟨jackFun α, ⟨fun μ => (isJackFun_jackFun hα μ).triangular, fun _ _ h => jackFun_orthogonal hα h⟩,
    fun _ h => eq_jackFun_of_family hα h.1 h.2⟩

/-! ### The edge weights as coefficients -/

/-- `κ(μ, ν) = 0` if `ν` is not `μ` with one more cell. -/
theorem jackEdge_eq_zero (hα : 0 < α) (h : ν ∉ covers μ) : jackEdge α μ ν = 0 := by
  rw [jackEdge, jack_pieri hα, map_sum, LinearMap.sum_apply, sum_eq_zero, zero_div]
  intro κ hκ
  rw [map_smul, LinearMap.smul_apply, jackFun_orthogonal hα (by rintro rfl; exact h hκ), smul_zero]

/-- `κ(μ, ν)` is the coefficient of `P_ν` in every expansion of `p_1 P_μ` in Jack symmetric
functions. -/
theorem jackEdge_eq_of_sum (hα : 0 < α) {S : Finset YoungDiagram} {c : YoungDiagram → ℝ}
    (h : X 0 * jackFun α μ = ∑ ν ∈ S, c ν • jackFun α ν) (hν : ν ∈ S) :
    c ν = jackEdge α μ ν := by
  rw [jackEdge, h, map_sum, LinearMap.sum_apply, sum_eq_single_of_mem ν hν fun κ _ hκ => by
    rw [map_smul, LinearMap.smul_apply, jackFun_orthogonal hα hκ, smul_zero], map_smul,
    LinearMap.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (normSq_pos hα ν).ne']

end JackFunctions
