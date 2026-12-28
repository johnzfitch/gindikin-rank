/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3, before Theorem 12.3: the Thoma
simplex and the values of symmetric functions on it.

`Ω` is the space of pairs of sequences `u_1 ≥ u_2 ≥ ⋯ ≥ 0`, `v_1 ≥ v_2 ≥ ⋯ ≥ 0` with
`∑ (u_i + v_i) ≤ 1` (`thomaSet`, `Thoma`). It is compact (`isCompact_thomaSet`). A symmetric
function is evaluated at `ω = (u, v)` through `p_1(ω) = 1` and
`p_q(ω) = ∑ u_i^q + (-D)^{q-1} ∑ v_i^q` for `q ≥ 2` (`thomaEval`). If `v = 0` and `u` has
finitely many nonzero entries with sum `1`, this is the usual value (`thomaEval_of_finite`). The
values are continuous functions of `ω` (`continuous_thomaEval`), because `u_i ≤ 1/i`.

For a measure `M` on `Ω` the Jack moments `φ(λ) = ∫ P_λ dM` are harmonic on the Young graph with
Jack edge multiplicities, by the Pieri formula and `p_1(ω) = 1` (`jackMoment_harmonic`), and
`φ(∅) = 1` for a probability measure (`jackMoment_bot`). This is one half of the theorem of Kerov,
Okounkov and Olshanski that the proof of Theorem 12.3 cites.
-/
import JackFunctions.Harmonicity
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace JackFunctions

open Finset MvPolynomial GindikinRank MeasureTheory

variable {D : ℝ}

/-! ### The Thoma simplex -/

/-- The Thoma simplex `Ω`: the pairs `ω = (u, v)` of sequences `u_1 ≥ u_2 ≥ ⋯ ≥ 0` and
`v_1 ≥ v_2 ≥ ⋯ ≥ 0` with `∑ (u_i + v_i) ≤ 1`. The indices start at `0` here. The condition on
the sum is stated for the partial sums, see `mem_thomaSet_iff`. -/
def thomaSet : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
  {ω | Antitone ω.1 ∧ Antitone ω.2 ∧ (∀ i, 0 ≤ ω.1 i) ∧ (∀ i, 0 ≤ ω.2 i) ∧
    ∀ N, ∑ i ∈ range N, (ω.1 i + ω.2 i) ≤ 1}

/-- The Thoma simplex as a space, with the topology of coordinatewise convergence. -/
abbrev Thoma : Type := thomaSet

/-- The condition on the partial sums says that the series `∑ (u_i + v_i)` converges and has
sum at most `1`. -/
theorem mem_thomaSet_iff {ω : (ℕ → ℝ) × (ℕ → ℝ)} : ω ∈ thomaSet ↔ Antitone ω.1 ∧ Antitone ω.2 ∧
    (∀ i, 0 ≤ ω.1 i) ∧ (∀ i, 0 ≤ ω.2 i) ∧ Summable (fun i => ω.1 i + ω.2 i) ∧
      ∑' i, (ω.1 i + ω.2 i) ≤ 1 := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h1 =>
    and_congr_right fun h2 => ⟨fun h => ?_, fun h N => ?_⟩
  · have h3 : ∀ i, 0 ≤ ω.1 i + ω.2 i := fun i => add_nonneg (h1 i) (h2 i)
    exact ⟨summable_of_sum_range_le h3 h, Real.tsum_le_of_sum_range_le h3 h⟩
  · exact (h.1.sum_le_tsum _ fun i _ => add_nonneg (h1 i) (h2 i)).trans h.2

lemma le_one_div_of_antitone {x : ℕ → ℝ} (ha : Antitone x)
    (hs : ∀ N, ∑ i ∈ range N, x i ≤ 1) (i : ℕ) : x i ≤ 1 / ((i : ℝ) + 1) := by
  rw [le_div_iff₀ (by positivity)]
  calc x i * ((i : ℝ) + 1) = ∑ j ∈ range (i + 1), x i := by simp [mul_comm]
    _ ≤ ∑ j ∈ range (i + 1), x j :=
      sum_le_sum fun j hj => ha (Nat.lt_succ_iff.1 (mem_range.1 hj))
    _ ≤ 1 := hs (i + 1)

lemma fst_le_one_div {ω : (ℕ → ℝ) × (ℕ → ℝ)} (h : ω ∈ thomaSet) (i : ℕ) :
    ω.1 i ≤ 1 / ((i : ℝ) + 1) :=
  le_one_div_of_antitone h.1 (fun N => (sum_le_sum fun j _ =>
    le_add_of_nonneg_right (h.2.2.2.1 j)).trans (h.2.2.2.2 N)) i

lemma snd_le_one_div {ω : (ℕ → ℝ) × (ℕ → ℝ)} (h : ω ∈ thomaSet) (i : ℕ) :
    ω.2 i ≤ 1 / ((i : ℝ) + 1) :=
  le_one_div_of_antitone h.2.1 (fun N => (sum_le_sum fun j _ =>
    le_add_of_nonneg_left (h.2.2.1 j)).trans (h.2.2.2.2 N)) i

lemma one_div_le_one (i : ℕ) : 1 / ((i : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) i]

lemma isClosed_thomaSet : IsClosed thomaSet := by
  have h1 : IsClosed {ω : (ℕ → ℝ) × (ℕ → ℝ) | Antitone ω.1} := by
    simp only [Antitone, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply j).comp continuous_fst)
        ((continuous_apply i).comp continuous_fst)
  have h2 : IsClosed {ω : (ℕ → ℝ) × (ℕ → ℝ) | Antitone ω.2} := by
    simp only [Antitone, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply j).comp continuous_snd)
        ((continuous_apply i).comp continuous_snd)
  have h3 : IsClosed {ω : (ℕ → ℝ) × (ℕ → ℝ) | ∀ i, 0 ≤ ω.1 i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const
      ((continuous_apply i).comp continuous_fst)
  have h4 : IsClosed {ω : (ℕ → ℝ) × (ℕ → ℝ) | ∀ i, 0 ≤ ω.2 i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const
      ((continuous_apply i).comp continuous_snd)
  have h5 : IsClosed {ω : (ℕ → ℝ) × (ℕ → ℝ) | ∀ N, ∑ i ∈ range N, (ω.1 i + ω.2 i) ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun N => isClosed_le (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).add ((continuous_apply i).comp continuous_snd))
        continuous_const
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- The Thoma simplex is compact. -/
theorem isCompact_thomaSet : IsCompact thomaSet := by
  refine ((isCompact_univ_pi fun _ : ℕ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ_pi fun _ : ℕ => isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
      isClosed_thomaSet fun ω h => ⟨fun i _ => ⟨h.2.2.1 i, ?_⟩, fun i _ => ⟨h.2.2.2.1 i, ?_⟩⟩
  · exact (fst_le_one_div h i).trans (one_div_le_one i)
  · exact (snd_le_one_div h i).trans (one_div_le_one i)

instance : CompactSpace Thoma := isCompact_iff_compactSpace.1 isCompact_thomaSet

/-! ### Values of symmetric functions -/

/-- The value of the power sum `p_{k+1}` at `ω = (u, v)`: `p_1(ω) = 1` and
`p_q(ω) = ∑_i u_i^q + (-D)^{q-1} ∑_i v_i^q` for `q ≥ 2`. -/
noncomputable def thomaPow (D : ℝ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) (k : ℕ) : ℝ :=
  if k = 0 then 1 else ∑' i, ω.1 i ^ (k + 1) + (-D) ^ k * ∑' i, ω.2 i ^ (k + 1)

/-- The value `f(ω)` of a symmetric function at a point of the Thoma simplex. -/
noncomputable def thomaEval (D : ℝ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) : SymF →ₐ[ℝ] ℝ :=
  aeval (thomaPow D ω)

@[simp] lemma thomaEval_X (D : ℝ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) (k : ℕ) :
    thomaEval D ω (X k) = thomaPow D ω k := aeval_X _ _

/-- If `v = 0` and `u = (x_1, …, x_R, 0, 0, …)` with `∑ x_i = 1`, then `f(ω)` is the value of
`f` at the `R` variables `x_1, …, x_R`. -/
theorem thomaEval_of_finite (D : ℝ) {R : ℕ} (x : Fin R → ℝ) (hx : ∑ i, x i = 1) (f : SymF) :
    thomaEval D (fun i => if h : i < R then x ⟨i, h⟩ else 0, 0) f = aeval x (toVars R f) := by
  have h1 : ∀ m : ℕ, ∑' i : ℕ, (if h : i < R then x ⟨i, h⟩ else 0) ^ (m + 1) =
      ∑ i, x i ^ (m + 1) := fun m => by
    rw [tsum_eq_sum (s := range R) fun i hi => by
      rw [dite_eq_right fun h => hi (mem_range.2 h), zero_pow m.succ_ne_zero],
      ← Fin.sum_univ_eq_sum_range (fun i => (if h : i < R then x ⟨i, h⟩ else 0) ^ (m + 1))]
    exact sum_congr rfl fun i _ => by rw [dite_eq_left i.2]
  have h2 : thomaEval D (fun i => if h : i < R then x ⟨i, h⟩ else 0, 0) =
      (aeval x).comp (toVars R) := algHom_ext fun k => by
    rw [thomaEval_X, AlgHom.comp_apply, toVars_X, psum, map_sum, thomaPow]
    simp only [map_pow, aeval_X]
    split_ifs with hk
    · subst hk; simpa using hx.symm
    · rw [h1, Pi.zero_def, tsum_congr fun i => zero_pow k.succ_ne_zero, tsum_zero, mul_zero,
        add_zero]
  exact DFunLike.congr_fun h2 f

/-! ### Continuity -/

lemma summable_bound : Summable fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 2 := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  simpa using h

lemma pow_le_bound {x : ℝ} {i k : ℕ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / ((i : ℝ) + 1)) (hk : k ≠ 0) :
    x ^ (k + 1) ≤ 1 / ((i : ℝ) + 1) ^ 2 := by
  have h2 : x ≤ 1 := h1.trans (one_div_le_one i)
  calc x ^ (k + 1) ≤ x ^ 2 := pow_le_pow_of_le_one h0 h2 (by omega)
    _ ≤ (1 / ((i : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 1 / ((i : ℝ) + 1) ^ 2 := by rw [one_div_pow]

lemma continuous_thomaPow (D : ℝ) (k : ℕ) : Continuous fun ω : Thoma => thomaPow D ω.1 k := by
  simp only [thomaPow]
  split_ifs with hk
  · exact continuous_const
  · have h1 : ∀ i : ℕ, Continuous fun ω : Thoma => ω.1.1 i ^ (k + 1) := fun i =>
      ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)).pow _
    have h2 : ∀ i : ℕ, Continuous fun ω : Thoma => ω.1.2 i ^ (k + 1) := fun i =>
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)).pow _
    refine (continuous_tsum h1 summable_bound fun i ω => ?_).add
      (continuous_const.mul (continuous_tsum h2 summable_bound fun i ω => ?_))
    · rw [Real.norm_of_nonneg (pow_nonneg (ω.2.2.2.1 i) _)]
      exact pow_le_bound (ω.2.2.2.1 i) (fst_le_one_div ω.2 i) hk
    · rw [Real.norm_of_nonneg (pow_nonneg (ω.2.2.2.2.1 i) _)]
      exact pow_le_bound (ω.2.2.2.2.1 i) (snd_le_one_div ω.2 i) hk

/-- A symmetric function is a continuous function on the Thoma simplex. -/
theorem continuous_thomaEval (D : ℝ) (f : SymF) :
    Continuous fun ω : Thoma => thomaEval D ω.1 f := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa [thomaEval] using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p k hp =>
    simp only [map_mul, thomaEval_X]
    exact hp.mul (continuous_thomaPow D k)

lemma integrable_thomaEval (D : ℝ) (M : Measure Thoma) [IsFiniteMeasure M] (f : SymF) :
    Integrable (fun ω : Thoma => thomaEval D ω.1 f) M := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_thomaEval D f).continuousOn
  exact Integrable.mono' (integrable_const C) (continuous_thomaEval D f).aestronglyMeasurable
    (.of_forall fun ω => hC ω (Set.mem_univ ω))

/-! ### The Jack moments of a measure -/

/-- The Jack moment `∫_Ω P_μ dM` of a measure on the Thoma simplex, with Jack parameter
`α = 1/D`. -/
noncomputable def jackMoment (D : ℝ) (M : Measure Thoma) (μ : YoungDiagram) : ℝ :=
  ∫ ω : Thoma, thomaEval D ω.1 (jackFun (1 / D) μ) ∂M

/-- The Jack moments of a probability measure are normalized. -/
theorem jackMoment_bot (hD : 0 < D) (M : Measure Thoma) [IsProbabilityMeasure M] :
    jackMoment D M ⊥ = 1 := by
  rw [jackMoment, jackFun_bot (one_div_pos.2 hD)]
  simp

/-- The Jack moments of a measure are harmonic on the Young graph with Jack edge multiplicities:
`φ(μ) = ∑_ν κ(μ, ν) φ(ν)`, the sum over the diagrams `ν ⊃ μ` with one more cell. -/
theorem jackMoment_harmonic (hD : 0 < D) (M : Measure Thoma) [IsFiniteMeasure M]
    (μ : YoungDiagram) :
    ∑ ν ∈ covers μ, jackEdge (1 / D) μ ν * jackMoment D M ν = jackMoment D M μ := by
  have h1 : ∀ ω : Thoma, thomaEval D ω.1 (jackFun (1 / D) μ) =
      ∑ ν ∈ covers μ, jackEdge (1 / D) μ ν * thomaEval D ω.1 (jackFun (1 / D) ν) := fun ω => by
    have h2 := congrArg (thomaEval D ω.1) (jack_pieri (one_div_pos.2 hD) μ)
    simpa [thomaPow] using h2
  simp only [jackMoment, h1]
  rw [integral_finsetSum _ fun ν _ => (integrable_thomaEval D M _).const_mul _]
  exact sum_congr rfl fun ν _ => (integral_const_mul _ _).symm

end JackFunctions
