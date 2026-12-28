# Jack symmetric functions in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for Section 12.3 of the paper *The Barnes--Gindikin Symbol
at Fractional Rank: Continuation Without a Determinant Carrier, Positivity Without a Cone*
(`gindikin-rank.tex` at the top of this repository). The library `GindikinRank` has the other sections, and Theorem 12.2.

The paper takes the theory of the Jack symmetric functions `P_λ^{(α)}` from the literature. Mathlib does not have it. This
library builds the ring of symmetric functions in infinitely many variables and constructs the Jack functions for every
real `α > 0`. It proves that they are orthogonal, the Pieri formula for `p_1`, and three facts that the proofs of
Theorems 12.2 and 12.3 use: the evaluation formula (Macdonald), the linear independence in `n` variables, and the
harmonicity of the pivots (Kerov; Borodin and Olshanski). Of Theorem 12.3 it proves one direction in full: for `rs > 0`
and `s ∈ W_∞(r, d)` there is exactly one measure on the Thoma simplex with the Jack moments of the theorem. The other
direction has one hypothesis that is not proved, see the last section. Corollary 12.4 is proved in full, and so is the
statement after it that the measure at the retained points `s = jD` is the image of a Laguerre law in `j` variables.
`CORRESPONDENCE.md` prints the Lean statements.

The parameter is `α = 1/D` with `D = d/2`. The paper counts the rows and columns of a Young diagram from 1. Mathlib counts
from 0, so the cell `(i, j)` of the paper is `(i - 1, j - 1)` in Lean. The power sum `p_k` is the variable `X (k - 1)`.

## Statements

| Paper | Lean | File |
|---|---|---|
| The ring `Λ` with the scalar product `⟨p_ρ, p_σ⟩ = δ_{ρσ} z_ρ α^{ℓ(ρ)}` | `SymF`, `zForm`, `zForm_monomial`, `zForm_self_pos`, `zForm_X_mul` | `Ring.lean` |
| The monomial symmetric functions `m_μ ∈ Λ` and the restriction to `n` variables | `toVars`, `existsUnique_mFun`, `mFun`, `span_mFun`, `toVars_injective` | `Monomial.lean`, from `Shapes.lean` |
| The Jack symmetric functions: existence and uniqueness, the same coefficients in every number of variables | `IsJackFun`, `existsUnique_isJackFun`, `jackFun`, `toVars_jackFun` | `Definition.lean` |
| `⟨P_λ, P_μ⟩ = 0` for `λ ≠ μ` | `jackFun_orthogonal` | `Spectrum.lean` |
| Macdonald's characterization: the `P_λ` are the only orthogonal family with `P_λ = m_λ +` lower terms | `existsUnique_jackFamily`, `eq_jackFun_of_family` | `Characterization.lean` |
| The parts `Λ_n` of degree `n`, orthogonal to each other, and the `P_λ` with `\|λ\| = n` as a basis of `Λ_n` | `symDeg`, `zForm_of_degree_ne`, `jackFun_mem`, `linearIndependent_jackFun`, `span_jackFun_degree`, `span_jackFun` | `Grading.lean`, `Spectrum.lean` |
| `Λ → Λ(n)` is onto the symmetric polynomials, and injective in degrees up to `n` | `exists_toVars_eq`, `toVars_injOn_degree` | `Grading.lean` |
| **Definition 8.1**, the space `V_N` with its basis, as a subspace of `Λ` | `jackFunBasis` | `Grading.lean` |
| Eq. (55) and eq. (58), the pivot as `π_λ(s) = P_λ(1^r) F_{λ,D}(s)` for every real `r` | `pivot_eq` | `Evaluation.lean` |
| Proof of **Theorem 12.2**, the evaluation formula `P_λ(1^n) = F_{λ,D}(nD) / (D^{\|λ\|} H_λ(D))` | `jackFun_eval_one`; `jackFun_eval_const` for real `r` in the place of `n` | `Evaluation.lean`, from `Specialization.lean`, `FirstColumn.lean` |
| Proof of **Theorem 12.2**, the Jack polynomials of length at most `n` are linearly independent | `toVars_jackFun_indep` | `FirstColumn.lean` |
| Proof of **Theorem 12.3**, the Young graph with Jack edge multiplicities: `p_1 P_μ = ∑_ν κ(μ, ν) P_ν` with `κ(μ, ν) > 0` | `covers`, `jackEdge`, `jack_pieri`, `jackEdge_pos`, `jackEdge_eq`, `jackEdge_eq_of_sum`, `jackEdge_eq_zero` | `Pieri.lean`, `Evaluation.lean`, `Characterization.lean` |
| Proof of **Theorem 12.3**, `φ(λ) = π_λ(s) / (rs)_{\|λ\|}` is harmonic and `φ(∅) = 1` | `pivot_harmonic`, `normalized_pivot_harmonic`, `normalized_pivot_bot` | `Harmonicity.lean` |
| Section 8.1 and after Theorem 12.3, `π_λ(s) = P_λ(1^R) F_{λ,D}(s)` at a positive integer rank `R` | `pivot_nat` | `Evaluation.lean` |
| The two definitions of the Jack polynomials agree: with the scalar product on the torus in `n` variables (`GindikinRank/JackPolynomials.lean`), and `jackFun` | `jackPoly_eq_toVars`, `jackPoly_stable`, `jackPoly_eval_one`, `pivot_eq_jackPoly`, `jackPoly_pieri` | `TorusLink.lean`, from `TorusAdjoint.lean` |
| **Theorem 12.3**, for `rs > 0`: if `s ∈ W_∞(r, d)`, there is exactly one measure; the converse under the hypothesis `JackPositive D` | `existsUnique_isMomentMeasure`, `isMomentMeasure_unique`; `moment_iff_of_jackPositive` | `HarmonicRepresentation.lean`; `ThomaMoments.lean`, `ThomaUniqueness.lean`, `ThomaSimplex.lean` |
| **Theorem 12.3**, the cases of a point mass, both directions, and the case `rs = 0` | `moment_rank_one`, `moment_spectral_step`, `moment_rank_dual`, `moment_spectral_neg_one`; `moment_of_mul_eq_zero` | `ThomaMoments.lean` |
| Before **Corollary 12.4**, the norm `⟨P_λ, P_λ⟩ = H(λ, D) / H'(λ, D)` (Macdonald) | `normSq_jackFun` | `JackNorm.lean`, from `EigenBasis.lean` |
| Before **Corollary 12.4**, `dim(μ, λ)` and the Laguerre symmetric functions `L_λ` | `jackDim`, `lagFun`, `lagFun_eq` | `LaguerreSymmetric.lean`, from `Derivations.lean`, `Lowering.lean`, `PivotForm.lean`, `LaguerreFunctions.lean` |
| Proof of **Corollary 12.4**, `E[L_λ L_μ] = δ_{λμ} H(λ, D) π_λ(s)` | `lagE_lagFun_mul` for all real `r`, `s`; `integral_lagFun_mul` for the measure | `LaguerreSymmetric.lean`, `LaguerreModel.lean`, from `LaguerreOrthogonality.lean` |
| Proof of **Corollary 12.4**, the symmetric functions are dense in the `L²` space | `eq_zero_of_forall_integral_coneEval` | `LaguerreModel.lean`, from `MomentDeterminacy.lean` |
| **Corollary 12.4**, the unitary map | `laguerre_model`, `laguerre_model_of_isMomentMeasure` | `LaguerreUnitary.lean` |
| After **Corollary 12.4**, the measure at `s = jD`, `1 ≤ j ≤ ⌈r⌉`, is the image of the `j`-variable Laguerre law | `laguerre_law`; `laguerre_law_of_lt` for every real `r > j - 1` | `LaguerreLaw.lean`, from `LoweringVariables.lean`, `GammaByParts.lean`, `LaguerreIntegral.lean`, `ConeUniqueness.lean` |
| Kerov, Okounkov and Olshanski, the existence of the measure for a nonnegative normalized harmonic function | `harmonicRepresentation`, `tendsto_relDim_sub_thomaEval` | `HarmonicRepresentation.lean`, from `TransitionMoments.lean`, `RelativeDimension.lean`, `FrobeniusCoordinates.lean` |

## The method

The proofs use one operator, the Lax operator `L` of Nazarov and Sklyanin (*Integrable hierarchy of the quantum
Benjamin--Ono equation*, SIGMA 9 (2013)). It acts on `Λ[w]`, the polynomials in one more variable `w` over `Λ`
(`Lax.lean`).

- `L` is symmetric. When a variable `x_o` is put in the place of `w`, it becomes a differential-difference operator in
  `n` variables that is triangular for the dominance order (`mark_lax` and `lead_lax` in `MarkedVariable.lean`).
- So `∏_i (L - y_i)` kills `P_μ`, where `y_i = α μ_i - i` runs over the rows `i = 0, …, ℓ(μ)` (`nodal_jackFun`). This gives
  `P_μ = ∑ v_i` with `L v_i = y_i v_i` and weights `c_i ≥ 0` with `[w^0] v_i = c_i P_μ` (`vec`, `weight`). The function
  `∑ c_i / (z - y_i)` is a product over the rows (`genG_eq`), and it determines `μ` (`eq_of_genG`). Orthogonality
  follows.
- The commutation relations of `L` with `w` and with `p_1` give the Pieri formula (`Pieri.lean`), and the moments
  `∑ c_i = 1`, `∑ c_i y_i = 0`, `∑ c_i y_i² = α|μ|` of the weights give harmonicity (`Harmonicity.lean`).
- The value `P_μ(1^r)` is a constant times `∏ (r + α j - i)` (`exists_evalC`). The constant is found by removing the first
  column: `P_μ = x_1 ⋯ x_ℓ P_{μ⁻}` in `ℓ = ℓ(μ)` variables (`toVars_jackFun_eq`).

The paper cites these results from the literature and does not prove them.

For Corollary 12.4 and the law at `s = jD` the proofs use the operator `Δ` of `Lowering.lean`, which lowers the degree by 1.

- `Δ` is adjoint to the multiplication by `p_1` for the form with `(P_λ, P_λ) = ⟨P_λ, P_λ⟩ ∏_{c ∈ λ} (rD - ξ_c)(s - ξ_c)`
  (`pivForm_X_mul`), and `L_λ = e^{-Δ} P_λ` (`lagFun_eq`). The functional `E f = [e^Δ f]_0` has `E P_λ = π_λ(s)`. The
  orthogonality of the `L_λ` for `E` is an identity for all real `r` and `s`. The paper takes it from Korotkikh on the principal
  series and extends it to the other parameters, because both sides are polynomials.
- For the density, a function that is orthogonal to all symmetric functions gives a signed measure whose moments in `ρ` are
  all zero. It has exponential moments, so it is zero. The paper uses the theorem of Stone and Weierstrass on the cone; here the
  theorem is used on the Thoma simplex, which is compact.
- For the law at `s = jD`, `Δ` is a differential-difference operator in `j` variables (`toVars_lowOp`). Integration by parts
  against the Laguerre weight gives `E(Δ f) = E(N f)` with the degree `N` (`integral_vdm_lowOp`), and this fixes all the
  integrals (`integral_vdm_eq`). The paper cites this step. The uniqueness is `coneMeasure_ext`.

## Where the formal statement differs from the paper

- **The definition of `P_λ`.** The paper refers to Macdonald, Ch. VI, Section 10. There the `P_λ` are the family with two
  properties: `P_λ` is `m_λ` plus a combination of the `m_μ` with `μ < λ` in the dominance order, and `⟨P_λ, P_μ⟩ = 0` for
  all `λ ≠ μ`. The definition here keeps the first property and asks in place of the second that `P_λ` is orthogonal to
  the `m_μ` with `μ < λ`. Existence and uniqueness are then elementary. `jackFun_orthogonal` proves the second property,
  and `eq_jackFun_of_family` proves that the two definitions give the same family. Coefficients are real.
- **The dominance order** is the relation `Dom` of `GindikinRank/JackPolynomials.lean`. It is equivalent to an inequality
  between the functions `t ↦ ∑_i (μ_i - t)₊` (`dom_iff`), and the proofs use this form.
- **Edge multiplicities.** The paper does not define them. Here `κ(μ, ν)` is the coefficient of `P_ν` in `p_1 P_μ`, as in the
  definition of `dim(μ, λ)` before Corollary 12.4. The definition of `jackEdge` is the quotient
  `⟨p_1 P_μ, P_ν⟩ / ⟨P_ν, P_ν⟩`, which is this coefficient by orthogonality (`jackEdge_eq_of_sum`). It is zero if `ν` is not
  `μ` with one more cell (`jackEdge_eq_zero`).
- **Real `r`.** `P_λ(1^r)` is the value of `P_λ` at `p_1 = p_2 = ⋯ = r`. For `r = n` it is the value at
  `x_1 = ⋯ = x_n = 1` (`aeval_one_toVars`). The formulas hold for every real `r`, and `pivot_harmonic` holds for all real
  `r` and `s`. `normalized_pivot_harmonic` has the hypothesis `rs > 0` of Theorem 12.3. The paper states
  `π_λ(s) = P_λ(1^R) F_{λ,D}(s)` for `s > (R - 1)D`. `pivot_nat` does not need this inequality.
- **Corollary 12.4.** The Hilbert spaces are real. The pairing is a form on all symmetric functions (`PairingSpace`), and its
  completion identifies the functions of seminorm zero with zero. `laguerre_model` also says that the unitary map is
  unique, which the paper does not say.
- **The law at `s = jD`.** The map to the Thoma cone needs a value where `ρ = 0` or where the coordinates are not ordered. It is
  a fixed point there, and the law gives this set the measure zero (`ae_laguerreLaw`).

## Not formalized

- **Theorem 12.3, from the measure to `s ∈ W_∞(r, d)`.** `moment_iff_of_jackPositive` proves it under the hypothesis
  `JackPositive D`: the Jack functions are nonnegative at the points of the Thoma simplex. This is a part of the theorem of
  Kerov, Okounkov and Olshanski that the paper cites, and it is not proved here. The other part, that a nonnegative
  normalized harmonic function comes from a measure, is `harmonicRepresentation`. The cases `r = 1`, `s = D`, `r = -1/D`
  and `s = -1`, where the measure is a point mass, need no hypothesis. The last two sentences of the theorem are in
  `GindikinRank`.
- **The Riesz distribution.** The paper says in Section 8.1 and after Theorem 12.3 that at a positive integer rank
  `π_λ(s)` is the Jack moment of the classical Riesz distribution. The formula for `π_λ(s)` is proved, and also that it is the
  integral of `P_λ` for the Laguerre law of the eigenvalues (`integral_laguerreLaw_toVars` with `lagE_jackFun`). That this
  law is the law of the eigenvalues under the Riesz measure of a symmetric cone, which the paper says after Corollary 12.4, is
  not proved.

- **Positivity of the coefficients.** That the coefficients of `P_λ` in the `m_μ` are nonnegative, which the proof of
  Theorem 12.2 cites from Macdonald, is not proved in this library.
