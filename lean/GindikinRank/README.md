# The Barnes--Gindikin Symbol at Fractional Rank in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *The Barnes--Gindikin Symbol at Fractional
Rank: Continuation Without a Determinant Carrier, Positivity Without a Cone*
(`gindikin-rank.tex` at the top of this repository).

All numbered theorems, propositions, lemmas and corollaries are proved, with one exception: of Theorem 12.3 only one
direction is proved without a hypothesis. Theorem 12.3 and Corollary 12.4 rest on the theory of Jack symmetric functions and
are in the library [`JackFunctions`](../JackFunctions/README.md). The computations in the remarks and Tables 1 and 3 are proved too. Part
I is proved for the symbol of the paper itself: the library constructs the Barnes double zeta function, the Barnes
factor and its meromorphic continuation. The library also proves some results that the paper cites, and the answers that
Section 12.4 gives to a part of its first question. `CORRESPONDENCE.md` prints the Lean statements next to the paper's
statements.

The paper counts the rows and columns of a Young diagram from 1. Mathlib counts from 0, so the cell `(i, j)` of the
paper is `(i - 1, j - 1)` in Lean. A pair `(r, d)` of the paper is `(r, D)` in Lean, with `D = d/2`; `W_N(r, d)` is
`locus r D N`, and `W_∞(r, d)` is `locusInf r D`.

## Statements

| Paper | Lean | File |
|---|---|---|
| **Definition 2.1**, eqs. (3) and (4), the double zeta function and `F_h` | `doubleZeta`, `doubleZeta_hasSum`, `doubleZeta_unique`, `barnesF` | `DoubleZeta.lean`, from `Laplace.lean`, `Kernel.lean`, `Elementary.lean` |
| Definition 2.1, the continuation in `z` to `ℂ` | `doubleZetaC`, `doubleZetaC_hasSum`, `doubleZetaC_meromorphic`, `doubleZetaC_differentiableAt`, `doubleZetaC_unique`, `doubleZetaC_eq` | `ZetaContinuation.lean` |
| Definition 2.1, the continuation in `a` to `ℂ ∖ (-∞, 0]` | `doubleZetaS`, `doubleZetaS_eq`, `doubleZetaS_differentiableAt`, `doubleZetaS_unique` | `ZetaContinuation.lean` |
| **Definition 2.2**, eqs. (6) to (10), the Barnes factor and the symbol | `barnesB`, `barnesB_eq_exp`, `barnesB_unique`, `coneExp`, `symbol`, `symbol_meromorphic`, `symbol_eq_exp`, `regInterval` | `BarnesFactor.lean`, `Symbol.lean` |
| Remark 2.1 | commentary | |
| Eq. (5), the Lerch formula | `hurwitz`, `hurwitz_hasSum`, `IsLogGamma`, `isLogGamma_lerch`, `lerch_formula`, `lerch_formula_real`, `exp_lerch` | `Lerch.lean` |
| **Theorem 3.1**, integer specialization, with eqs. (11) to (14) | `symbol_nat`, `symbol_nat_meromorphic`, `symbol_zero`, `regInterval_nat`, `regInterval_nat_complex`, `doubleZeta_sub_h`, `doubleZeta_sub_nat_mul_h`, `barnesF_sub_nat_mul_h` | `Symbol.lean`, `DoubleZeta.lean` |
| Remark 3.1 | commentary | |
| **Theorem 4.1**, eqs. (15), (16) and (18) | `symbol_cocycle`, `symbol_reflection`, `coneExp_add` | `Symbol.lean` |
| **Theorem 4.2**, eqs. (19) to (22) | `symbol_spectral_shift`, `symbol_rank_shift`, `shiftQ_compat`, `barnesF_sub_one` | `Symbol.lean`, `DoubleZeta.lean` |
| **Theorem 4.3**, eqs. (23) and (24) | `doubleZeta_zero`, `barnesF_duality`, `symbol_duality` | `DoubleZeta.lean`, `Symbol.lean` |
| Remark 4.1, the profiles at `h` and `1/h` | `cob_duality` | `Remarks.lean` |
| **Theorem 5.1**, eq. (25) | `shiftQ_rational_iff`, `shiftQ_polynomial_iff`, `shiftQ_nat`, `shiftQ_neg_nat`, `shiftQ_infinite` | `ShiftQuotient.lean` |
| Eqs. (26) and (27), the classical `b`-function as a shift quotient | `detBPoly`, `detBPoly_eq`, `detBPoly_eval_three` | `ShiftQuotient.lean` |
| Eq. (26) for the rank 1, `σ+1`, and for the rank 2 and every `d ≥ 1` | `variable_bFunction`, `spinDet_bFunction`, `quadraticForm_bFunction` for any nondegenerate quadratic form in `m ≠ 2` variables | `QuadraticForms.lean`, `QuadricRoots.lean` |
| Eq. (26) for `J₃(ℂ)`, `(σ+1)(σ+2)(σ+3)` | `hermPoly_bFunction`, `detPoly_bFunction` | `HermitianCubic.lean`, from `CubicTerms.lean`, `QuadricRoots.lean` |
| Eq. (26) for the Albert algebra, `(σ+1)(σ+5)(σ+9)` | `albertPoly_bFunction`, `albertPoly_compat` | `AlbertCubic.lean`, from `AlbertTerms.lean`, `CubicTerms.lean`, `QuadricRoots.lean` |
| **Proposition 6.1**, eq. (28) | `bernstein_quotient` | `ShiftQuotient.lean` |
| **Corollary 6.2** | `bFunction`, `carrier_rank` | `Bernstein.lean` |
| Remark 6.1, the six-dimensional radical | `sextCubic_radical`, `card_idx`; the rest is commentary | `SextonionCubic.lean` |
| **Lemma 6.3** | `bernsteinIdeal_irrelevant`, `bFunction_irrelevant` | `IrrelevantVariables.lean` |
| **Proposition 6.4**, `f = g ∘ π` and `b_f = b_g` | `sextPoly_eval`, `sextPoly_bFunction`, `bFunction_comp_surjective` | `SextonionCubic.lean`, `LinearQuotient.lean` |
| Proposition 6.4, eq. (29), the value `(σ+1)(σ+3)(σ+5)` | `sextPoly_bFunction_eq`, `quatPoly_bFunction`, `quatPoly_compat`, `sextPoly_bFunction_ne` | `QuaternionicCubic.lean`, from `BernsteinRoots.lean`, `DualCubic.lean`, `LocalQuadric.lean` |
| **Lemma 7.1** | `add_cocycle_classification` | `Cocycle.lean` |
| **Lemma 7.2** | `mul_cocycle_log` | `Cocycle.lean` |
| **Theorem 7.3** | `symbol_ambiguity`, `symbol_ambiguity_converse`, `symbol_ambiguity_irrational`; `ambiguity`, `ambiguity_mul`, `ambiguity_converse`, `ambiguity_exact_lift`, `periods_iff_rat`, `periods_irrational` | `SymbolAmbiguity.lean`, `Ambiguity.lean` |
| **Proposition 7.4** | `symbol_char_couple`, `char_compat_iff`, `char_couple`, `char_lattice`, `char_irrational` | `SymbolAmbiguity.lean`, `Characters.lean` |
| **Proposition 7.5** | `cob_factor`, `cob_invariant`, `cob_eq_zero_iff`, `cob_rayGrowth`, `cob_ray_tendsto`, `cob_ray_real`, `cob_expType`, `modeCob_expType`, `exp_exp_expType` | `Coboundaries.lean` |
| Remark 7.1, eq. (44) and the slopes | `cob_envelope`, `envelope_slope` | `Remarks.lean` |
| **Lemma 7.6** | `sector_remainder`, `zetaRem_zero`, `gamma_ratios` | `SectorRemainder.lean`, from `Rotation.lean`, `Expansion.lean`, `SlitPlane.lean` |
| **Proposition 7.7**, eqs. (45) and (46) | `kernel_laurent`, `barnesFs_expansion`, `symbolLog_rank_expansion`, `symbol_rank_growth` | `Asymptotics.lean` |
| Proposition 7.7, the end of the proof: the poles of `B_h`, and the excluded `s` | `barnesE_ne_zero_iff` (`barnesE` is `1/B_h`), `symbol_eq_zero`, `symbol_rank_growth_fails` | `BarnesFactor.lean`, `Symbol.lean`, `Asymptotics.lean` |
| Remark 7.2, eq. (51) | `symbol_not_logConvex` | `SymbolAmbiguity.lean` |
| **Proposition 7.8**, eqs. (52) and (53) | `coeffS`, `symbolLog`, `symbolLog_expansion`, `coeffE_sub` | `Asymptotics.lean`, `BernoulliCoefficients.lean` |
| **Corollary 7.9** | `symbol_ratio_unique`, `ratio_unique` | `SymbolAmbiguity.lean`, `Characters.lean` |
| **Definition 8.1**, eqs. (54) to (59) | `pivot`, `locus`, `locusInf`, `pairing`, `pairing_nonneg_iff`, `ker_pairing`, `rankPoly_eq`, `sign_pivot`, `jackBasis` | `Cells.lean`, `Pairing.lean`, `RankNull.lean`, `JackPolynomials.lean` |
| **Proposition 8.2**, eqs. (60) and (61) | `gram_eq_diagonal`, `det_gram`, `gramConst_pos` | `Pairing.lean` |
| **Proposition 8.3**, eqs. (62) to (65) | `cellPoly_eq_genPoch`, `pow_mul_hook`, `pivot_eq_genPoch`, `pivot_eq_zWeight`, `sign_pivot_eq_zWeight` | `Pairing.lean` |
| Section 8.2, first paragraph, the factor between pivots and weights | `sign_pivot_eq_zWeight` for its sign; `hookBO_not_const` and `pivot_ne_const_mul_zWeight`: the factor is not constant on a degree | `Pairing.lean`, `WeightFactor.lean` |
| Section 8.2, the parameters with strictly positive `z`-measure weights | `zWeightC_pos_iff`, `zWeightC_pos_iff_rat`, `zWeightC_pos_iff_irrational`, `pivot_pos_iff_content` | `ComplementarySeries.lean` |
| Remark 8.1, eqs. (67) to (69) | `twoPoint`, `twoPoint_chamber`, `twoPoint_conj`, `twoPoint_transpose` | `Remarks.lean` |
| **Theorem 8.4**, eqs. (70) and (71) | `chamber`, `chamber_pos`, `closure_cellChamber_subset`, `contentSet_rat`, `chamber_rat`, `chamber_rat_pos` | `Ladder.lean`, `Content.lean` |
| **Theorem 8.5**, eq. (73) | `locus_int`, `locusInf_int` | `Ladder.lean` |
| **Definition 8.6**, eq. (74) | `modelKernel`, `modelKernel_eq_gram_inv`, `modelKernel_reproducing`, `truncKernel` | `Pairing.lean`, `EntireKernel.lean` |
| Remark 8.2 | `single_entry_example`, `momentGram_det`, `concaveOn_surrogate`, `not_concaveOn_moment` | `Remarks.lean` |
| **Proposition 8.7**, eq. (75) | `collapse_iff`, `collapse_span_le`, `collapse_ker`, `collapse_quotient_basis`, `collapse_kernel`, `collapse_jack` | `Pairing.lean`, `JackPolynomials.lean` |
| **Theorem 9.1**, eqs. (78) and (79) | `Ner_ge`, `locus_eq_Wpre` | `Ladder.lean` |
| **Proposition 9.2**, eq. (80) | `locus_subset_cap`, `locusInf_subset_cap` | `Ladder.lean` |
| **Proposition 9.3**, eqs. (81) and (82) | `grid_mem`, `isGreatest_locusInf` | `Ladder.lean` |
| **Lemma 9.4**, eqs. (83) and (84) | `cellPoly_eq_zero_iff_row`, `ker_pairing` | `RankNull.lean`, `Pairing.lean` |
| **Lemma 9.5**, eq. (85) | `rankPoly_eq_zero_iff`, `rankPoly_ideal`, `pivot_eq_zero_of_rankNull` | `RankNull.lean` |
| **Proposition 9.6**, eqs. (87) to (89) | `exists_rankNull_iff`, `exists_rankNull_cell_rat`, `rankNull_cell_unique`, `cells_eq_range_rat`, `rankNull_principal`, `rankNull_degree` | `RankNull.lean`, `Content.lean` |
| **Corollary 9.7**, eqs. (86) and (90) | `exists_rankNull_cell_iff_defect`, `defect_none`, `defect_least_of_nat`, `defect_later_row`, `defect_least_cell` | `RankNull.lean` |
| **Lemma 9.8**, eq. (91) | `upper_factors`, `upper_rows_pos`, `upper_sign_rule` | `UpperEdge.lean` |
| **Theorem 9.9**, eqs. (92) to (95) | `gap_band_cutoff`, `gap_band`, `gap_band_pos`, `noLattice_rat`, `not_noLattice_irrational`, `gap_int_lt`, `gap_int_eq`, `erode_of_one_lt` | `UpperEdge.lean` |
| **Proposition 9.10**, eqs. (96) and (97), and the example `(4/3, 3)` | `upper_edge_sign`, `upper_edge_erodes_iff`, `no_erosion_four_thirds` | `UpperEdge.lean`, `Examples.lean` |
| Remark 9.1, eq. (98) and the loci at `(3/2, 3)` | `above_witness`, `below_witness`, `locus_three_half_three_six`, `locus_three_half_three_twelve` | `Examples.lean`, `FiniteLoci.lean` |
| Table 1, all rows | `table_row_one` to `table_row_five_b` | `FiniteLoci.lean` |
| Table 2, the regimes | a summary of other statements | |
| **Theorem 10.1**, eq. (100) | `locusInf_two`, `pivot_pos_two` | `Ladder.lean` |
| **Corollary 10.2**, eq. (101) | `locusInf_unit_numerator`, `pivot_pos_unit_numerator`, `Ner_unit_numerator` | `Ladder.lean`, `Examples.lean` |
| **Lemma 10.3**, eq. (102) | `terminal_reduction`, `terminal_sign` | `Staircase.lean` |
| **Lemma 10.4**, eq. (103) | `falling_nonneg_iff` | `Staircase.lean` |
| **Theorem 10.5**, eqs. (104) and (105) | `staircase` | `Staircase.lean` |
| **Corollary 10.6**, eq. (106) | `locusInf_integral_defect` | `Staircase.lean` |
| **Corollary 10.7**, eq. (107) | `stab_integral_defect`, `locus_ssupset_integral_defect`, `leastCutoff_integral_defect`, `erosion_event` | `Staircase.lean` |
| **Theorem 10.8**, eq. (109) | `rational_stab`, `locusInf_rat_structure` | `Stabilize.lean`, `RationalStep.lean` |
| **Corollary 10.9**, eq. (110) | `finite_certificate` | `Stabilize.lean` |
| **Corollary 10.10**, eq. (111) | `stab_transpose`, `leastCutoff_transpose` | `Stabilize.lean` |
| Remark 10.1, the locus at `(3/2, 10)` | `locus_three_half_ten` | `Examples.lean` |
| **Theorem 10.11** | `mem_locus_iff`, `locus_eq_iInter_rect`, `mem_locusInf_iff`, `locusInf_eq_iInter_rect` | `Rectangles.lean` |
| **Theorem 10.12** | `locusInf_eq`, `leastCutoff_eq_max`, `leastCutoff_eq_plus`, `leastCutoff_eq_minus` | `ExactLocus.lean`, `Stabilize.lean` |
| Theorem 10.12 (ii) | `zero_le_eMinus`, `ePlus_le_cap`, `stab_rat`, `ePlus_rat`, `eMinus_rat` | `RationalStep.lean` |
| Theorem 10.12 (iii) | `irrational_step` | `IrrationalStep.lean` |
| **Corollary 10.13** | `eventually_const_iff`, `eventually_const_iff_rational` | `IrrationalStep.lean` |
| **Corollary 10.14** | `locusInf_integral_step`, `leastCutoff_integral_step` | `IntegralStep.lean` |
| Table 3, all rows, and eqs. (99), (108) | `locus_three_half_six`, `locus_first_chamber_eight`, `locus_albert`, `pivot_222`, `inertia_222` and others | `Examples.lean` |
| **Theorem 11.1**, eqs. (112) and (113) | `cellPoly_transpose`, `pivot_transpose`, `locus_transpose`, `locusInf_transpose`, `transpose_involution` | `Duality.lean` |
| Section 11, eqs. (115) to (117) | `locusInf_negative_rank`, `negative_grid`, `neg_witness` | `Examples.lean` |
| Eqs. (61), (65), (112) and (114) for complex `r` and `s` | `pivotC`, `det_gramC`, `pivotC_eq_genPoch`, `pivotC_eq_zWeight`, `cellPolyC_transpose`, `pivotC_transpose` | `ComplexParameters.lean` |
| **Proposition 11.2**, eq. (118) | `pivot_rank_zero`, `locus_rank_zero`, `locusInf_rank_zero` | `Duality.lean` |
| **Corollary 12.1** | (i) `symbol_meromorphic_snd`, (ii) `no_bernstein_datum`, (iii) `balanced_semidefinite`, `balanced_definite`, `balanced_null` | `Symbol.lean`, `ShiftQuotient.lean`, `Pairing.lean` |
| Remark 12.1, the cap points | `isGreatest_locusInf`, `locus_three_half_six`; the rest is commentary | `Ladder.lean`, `Examples.lean` |
| **Theorem 12.2** | `existsUnique_isJack`, `entireKernel_converges`, `jackSpace_range`, `jackSpace_norm`, `jackSpace_kernel`, `jackSpace_symmetric`, `jackSpace_differentiable`, `truncKernel_reproducing`, `lowDegree_eq_span` | `JackPolynomials.lean`, `EntireKernel.lean`, from `TorusForm.lean`, `PivotGrowth.lean` |
| Theorem 12.3 | here only the last two sentences, on the sign of `rs` and on `rs = 0`; the measure is in `JackFunctions`: `mul_pos_of_mem_locusInf`, `pivot_of_mul_eq_zero` | `Pairing.lean` |
| Corollary 12.4, and after it the measure at `s = jD` | in `JackFunctions`: `laguerre_model`, `laguerre_law` | `JackFunctions/LaguerreUnitary.lean`, `JackFunctions/LaguerreLaw.lean` |
| Section 12.4, the first question, for `n = 1` | `exists_normMeasure_one_iff`, `exists_normMeasure_one_iff_locus`, `exists_normMeasure_one_iff_nonintegral`, `no_normMeasure_one` | `NormMeasure.lean`, `NormMeasureLocus.lean`, from `Blocks.lean`, `MomentProblem.lean`, `MomentMeasure.lean` |
| Section 12.4, the first question, for every `n` and large `r`, `s` | `no_normMeasure`, `no_normMeasure_balanced`, `no_block_moments` | `NormMeasureLocus.lean` |
| Section 12.4, the second question | only the symmetry of the pivots in `rD` and `s`: `pivot_symm`, `pivot_symm_grid`, `mem_locusInf_symm`, `pivot_grid` | `PivotSymmetry.lean` |

## Where the formal statement differs from the paper

**Part I, the symbol**

- *Definition 2.1.* The continuation of `ζ_h(z, a)` in `z` is made for `Re a > 0`, to `Re z > -1` (`doubleZeta`), which
  is enough for `F_h` and for `ζ_h(0, a)`, and then to `ℂ` (`doubleZetaC`). The continuation in `a` is made on the cut
  plane `ℂ ∖ (-∞, 0]`, for `ζ_h(z, a)` with fixed `z` (`doubleZetaS`) and for `F_h` (`barnesFs`), and on `ℂ` for
  `B_h = exp F_h` (`barnesB`). The multivalued continuation along paths around the lattice points is not treated.
- *Identities of meromorphic functions.* In Lean a function has a value at a pole, which is `0` for `Γ`, `B_h` and the
  symbol. Theorems 3.1, 4.1 and 4.2 are stated as identities of values at the points where the arguments of the Barnes
  factors that occur are not on the lattice `-(ℤ_{≥0} + hℤ_{≥0})`. These points are dense. `symbol_nat_meromorphic`
  and `symbol_spectral_shift_meromorphic` are identities of meromorphic functions of `s`, that is, off a closed
  discrete set. `symbol_duality` holds for all `r`, `s`.
- *Eqs. (12) to (14), (21) to (23)* are proved for `Re a > 0`. The formulas (14), (22), (23) for `F_h` are also proved
  in exponential form on all of `ℂ` (`barnesE_step_h`, `barnesE_step_one`, `barnesE_duality`). In the Lerch formula
  (5), in eq. (14) and in the regularized interval (6) at integral rank, `log Γ` is the analytic branch on `Re a > 0`
  that is real for real `a` (`IsLogGamma`).
- *Eq. (26)* defines `detBPoly` as the product. That it is the `b`-function of the determinant of a simple Euclidean
  Jordan algebra is a classical theorem, which the paper cites. The library proves it for the rank 1, for the rank 2
  with any multiplicity `d ≥ 1`, for `J₃(ℂ)`, for `J₃(ℍ)` and for the Albert algebra. The statements are about the
  monic generator of the Bernstein ideal of the determinant as a polynomial over `ℂ`, not about the operator `Δ*(∂)`.
  The octonions over `ℂ` are pairs of `2 × 2` matrices, as in Proposition 6.4.
- *Theorem 5.1, Proposition 6.1.* A function is called rational if it agrees off a closed discrete set with a quotient
  of polynomials.
- *Corollary 6.2, Lemma 6.3, Proposition 6.4.* `f` may be any polynomial over `ℂ`. `f^σ` is not a function: the
  equation `P f^{σ+1} = b(σ) f^σ` is read in the module of the `u f^σ`, with `u` rational in `x` and `σ`.
- *Proposition 6.4, eq. (29).* The paper takes `b_g` from the literature. Here it is computed: `g` is its own dual cubic
  form, which gives an operator for `(σ+1)(σ+3)(σ+5)`, and `-1`, `-3`, `-5` are roots of every polynomial in the
  Bernstein ideal.
- *Theorem 7.3 and Proposition 7.4* are proved for the symbol, and also for every function `G` that satisfies the
  equations used in the proof and has nonzero values on a dense set. Theorem 7.3 is stated for a deformation factor
  `H` that is entire and not identically zero. That `H` has the form `e^E` is then a consequence.
- *Lemma 7.6 and Propositions 7.7 and 7.8.* The paper cites Ruijsenaars for the continuation and the expansion of the
  double gamma function. Here both are proved. In eq. (48) the quotients `Γ(z+n)/Γ(z)` are written as the rational
  functions of eq. (50), which `gamma_ratios` justifies. The logarithm of the symbol in eq. (53) is `symbolLog`,
  formed with the continuation `barnesFs` of `F_h`. `exp_symbolLog` says that it is a logarithm of the symbol. The
  expansion in the rank (`symbolLog_rank_expansion`) is stated for `s + h ∉ (-∞, 0]`, where `symbolLog` has a meaning.
- *Corollary 7.9* is stated for one rank at a time. Uniformity on compact sets of ranks is not needed.

**Part II, the pairing**

- *Definition 8.1 and Section 8.* The pairing is defined on every real vector space with a basis indexed by the
  partitions of degree at most `N`. The paper does not say in how many variables the Jack polynomials are taken.
  `jackBasis` gives those in `n ≥ N` variables as such a basis.
- *Real parameters.* The paper says that the polynomial identities of Part II hold for complex `r` and `s`. The library
  takes `r` and `s` real. `ComplexParameters.lean` has the Gram determinant, the two formulas for the pivots and the
  conjugation formulas for complex `r` and `s`.
- *Section 8.2.* The paper describes the parameters with strictly positive weights after Borodin and Olshanski. In the
  Lean statement `t = zz'/θ` is none of `0, -1, -2, …`, which is needed for the weights to be defined. The set
  `ℤ_{≤0} + ℤ_{≥0}θ` of the paper is `contentSet θ`.
- *Theorem 10.12, first part* is proved without the hypothesis `r ≠ 0`. The other statements of Part II have the
  hypotheses of the paper, or fewer.

**Theorem 12.2**

- Mathlib has no Jack polynomials. `IsJack` defines `P_λ(x₁, …, x_n)` by two properties: it is `m_λ` plus a
  combination of the `m_μ` with `μ < λ` in the dominance order, and it is orthogonal to these `m_μ` for the scalar
  product `∫ P(z) conj(Q(z)) ∏_{i<j} |z_i - z_j|^{2D} dz` over the torus. `existsUnique_isJack` proves that there is
  exactly one such polynomial. That it is the monic Jack polynomial with `α = 1/D`, as defined through symmetric
  functions, is a theorem of Macdonald (*Symmetric Functions and Hall Polynomials*, Ch. VI, Section 10), which is not
  part of the library.
- The bound for `P_λ` comes from the scalar product and not from the evaluation formula (`exists_jack_le`).
- The Hilbert space is given as `ℓ²(𝒮)`. `jackSpace_range` and `jackSpace_norm` say that its functions are the sums
  `∑ c_λ P_λ` with `∑ |c_λ|² π_λ(s) < ∞`, with this sum as the square of the norm. The hypothesis `s ∈ W_∞(r, d)` is
  not needed, since only partitions with a positive pivot occur.

**Section 12.4**

- *The first question.* `IsNormMeasure r D s n ν p` makes the question precise: `ν` is a positive measure on a space
  `Ω`, `p` a map `Ω → ℂⁿ`, and for every function `f` of the space of Theorem 12.2 the function `f ∘ p` is square
  integrable with `∫ |f ∘ p|² dν = ‖f‖²`. For `Ω = ℂⁿ` and `p = id` this is a measure on `ℂⁿ`.
- *The case `n = 1`.* The paper has `r > 0` and `s ∈ W_∞(r, d)`, and the condition `r ≤ 1` or `s ≤ D`
  (`exists_normMeasure_one_iff_locus`, `exists_normMeasure_one_iff_nonintegral`). In `exists_normMeasure_one_iff` the
  number `s > 0` need not be in `W_∞(r, d)`, since for `n = 1` only the pivots of the rows occur.
  `exists_normMeasure_one_iff_locus` has `r < 0` too, which the paper does not treat: for `s ∈ W_∞(r, d)`
  there is such a measure if and only if `s = 0`, `s = -1` or `rD = -1`.
- *The proof for `n = 1`.* The measure is the same, a gamma variable times a beta variable (`MomentMeasure.lean`). That
  there is none for `r > 1` and `s > D` is proved in the paper with gamma variables and the criterion of Carleman, and
  in the library with the differential equation of the Laplace transform (`MomentProblem.lean`).
- *Every `n`.* The statement and the proof are those of the paper (`no_normMeasure`, `pivot_block_two_lt`).
- For `n ≥ 2` and the other values of `r` and `s` the question is not answered.

## What the formalization found in the paper

The paper was corrected on 25 December 2026; the points below describe the text before that. The remark after
Theorem 3.1 was corrected too: the exponential of `F_h(s + h - rh) - F_h(s + h)` is meromorphic in `r`, not the
difference itself.

- **Proposition 7.7, eq. (46).** The growth of `log |𝒢_h(x + iT, s)|` was stated for every fixed complex `s`. It needs
  that `s + h` is not one of the points `-(m + nh)`, `m, n ≥ 0`. At these points `B_h(s + h)` has a pole, and
  `𝒢_h(x + iT, s) = 0` for all real `x` and all `T > 0` (`symbol_eq_zero`, `symbol_rank_growth_fails`). For all other
  `s` the formula holds (`symbol_rank_growth`). The paper now has this condition. Its proof shows that these points are
  the only poles of `B_h` and that `B_h` has no zeros, and says that `𝒢_h(x + iT, s) = 0` for all `T > 0` if `s` is
  excluded.

- **Section 8.2, first paragraph.** The paper said that the pivots are the weights of the Jack `z`-measures "up to a
  factor constant on each degree". The factor is `(rs)_n H(λ,D)/n!`, by eq. (65), and the hook product `H(λ,D)` is not
  constant on the partitions of 4 for any `D > 0` (`hookBO_not_const`, `pivot_ne_const_mul_zWeight`). Only the sign of
  the factor is constant on each degree (`sign_pivot_eq_zWeight`). The paper now names the factor and says this. The
  last sentence of Proposition 8.3 said that pivots and weights differ by a sign. It is now about their signs.
- **Section 8.2, the principal series.** The paper described the principal series of Borodin and Olshanski by
  `z' = z̄` alone. If `z` is in the content set, some weights are zero or not defined, so `z` must not be in this set
  (`zWeightC_pos_iff`). The paper now has the condition `z ∉ ℤ_{≤0} + ℤ_{≥0}θ`.
- **Section 12.4, the first question.** The paper stated it as open for nonintegral `r`, without the cases in which it
  can be answered: `n = 1`, and every `n` if `rD` and `s` are large, see above. In these cases the answer does not
  depend on whether `r` is an integer. The paper now states and proves both, for `n = 1` with `r > 0`, and asks the
  question for the other cases.

Some hypotheses are not needed: `s ∈ W_∞(r, d)` in Theorem 12.2, `r ≠ 0` in the first part of Theorem 10.12, `b ≠ 0`
in Proposition 6.1, uniformity on compact sets of ranks in Corollary 7.9, and `h > 0` in Lemma 7.1, where `h ≠ 0` is
enough.

## Not formalized

- **Theorem 12.3**, one direction. It rests on the theory of Jack symmetric functions, which is not in Mathlib. `JackFunctions`
  proves that for `rs > 0` and `s ∈ W_∞(r, d)` there is exactly one measure, and the converse under one hypothesis, the
  positivity of the Jack functions on the Thoma simplex. Of Theorem 12.3 this library has the last two sentences:
  `rs > 0` for `r ≠ 0`, `s ∈ W_∞(r, d)`, `s ≠ 0`, and the values of the pivots for `rs = 0`.
- The comparisons with the literature that remain: the products of eq. (26) as the `b`-functions of determinants for
  `J₃(ℝ)` and for the ranks `N ≥ 4`, the classical Wallach set of a symmetric cone in Theorem 8.5, and the degenerate
  series of Borodin and Olshanski and the results of Petrov that Section 8.2 mentions.
- The questions of Section 12.4, except for what is in the table above. For the first question the cases `n ≥ 2` with
  moderate `r` or `s` are open. For the second question, the measure at `s = jD` is the image of a Laguerre law in `j`
  variables (`laguerre_law` in `JackFunctions`). At the other retained points the supports and densities of the
  measures `M_{r,s}` are not determined, and Theorem 12.3 gives only that they exist and are unique. The third question is
  not treated.
- Remarks 2.1 and 3.1 and the text of Remarks 6.1, 10.1 and 12.1, which is commentary. The computations in these
  remarks are in the table above.
