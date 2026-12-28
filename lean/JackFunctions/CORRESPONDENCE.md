# Jack symmetric functions (The Barnes--Gindikin Symbol at Fractional Rank, Section 12.3): paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is `gindikin-rank.tex` at the top of this repository. `README.md` in this
folder says where the two differ.

## Section 8.1, the parameter α = 1/D: the ring Λ and its scalar product

The paper takes the Jack polynomials `P_λ^{(α)}` from Macdonald, Ch. VI, Section 10. `Λ` is the polynomial ring in the power sums `p₁, p₂, …`, with the scalar product `⟨p_ρ, p_σ⟩ = δ_{ρσ} z_ρ α^{ℓ(ρ)}`. The variable `X k` is `p_{k+1}`, and `a k` is the number of parts `k + 1` of `ρ`.

```lean
-- Ring.lean
abbrev SymF := MvPolynomial ℕ ℝ

noncomputable def zNorm (α : ℝ) (a : ℕ →₀ ℕ) : ℝ :=
  a.prod fun k m => (m.factorial : ℝ) * (α * (k + 1)) ^ m

noncomputable def zForm (α : ℝ) : SymF →ₗ[ℝ] SymF →ₗ[ℝ] ℝ :=
  (basisMonomials ℕ ℝ).constr ℝ fun a => zNorm α a • lcoeff ℝ a

lemma zForm_monomial (α : ℝ) (a : ℕ →₀ ℕ) (r : ℝ) (g : SymF) :
    zForm α (monomial a r) g = r * zNorm α a * g.coeff a

lemma zForm_comm (α : ℝ) (f g : SymF) : zForm α f g = zForm α g f

lemma zForm_self_pos (hα : 0 < α) {f : SymF} (h : f ≠ 0) : 0 < zForm α f f

theorem zForm_X_mul (α : ℝ) (k : ℕ) (f g : SymF) :
    zForm α (X k * f) g = zForm α f ((α * (k + 1)) • pderiv k g)
```

## The monomial symmetric functions

`toVars n` restricts a symmetric function to `n` variables. For every partition `μ` there is exactly one `m_μ ∈ Λ` that restricts to the monomial symmetric polynomial `mSym n μ` for every `n`. The `m_μ` span `Λ`. `mSym`, `Dom` (the dominance order) and `lowerSet n μ` (the partitions below `μ` with at most `n` rows) are definitions of `GindikinRank/JackPolynomials.lean`.

```lean
-- Monomial.lean
noncomputable def toVars (n : ℕ) : SymF →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  aeval fun k => psum (Fin n) ℝ (k + 1)

theorem toVars_injective {f g : SymF} (h : ∀ n, toVars n f = toVars n g) : f = g

theorem existsUnique_mFun (μ : YoungDiagram) : ∃! f : SymF, ∀ n, toVars n f = mSym n μ

noncomputable def mFun (μ : YoungDiagram) : SymF := (existsUnique_mFun μ).choose

theorem toVars_mFun (n : ℕ) (μ : YoungDiagram) : toVars n (mFun μ) = mSym n μ

theorem span_mFun : Submodule.span ℝ (Set.range mFun) = ⊤
```

```lean
-- Shapes.lean
def tail (a : Fin n → ℕ) (t : ℕ) : ℕ := ∑ i, (a i - t)

def dtail (μ : YoungDiagram) (t : ℕ) : ℕ := ∑ i ∈ range (μ.colLen 0), (μ.rowLen i - t)

theorem dom_iff : Dom ν μ ↔ ν.card = μ.card ∧ dtail ν ≤ dtail μ
```

## The Jack symmetric functions, definition

`P_μ^{(α)}` is `m_μ` plus a combination of the `m_ν` with `ν < μ` in the dominance order, and it is orthogonal to these `m_ν`. For `α > 0` there is exactly one such element of `Λ`. In `n` variables it is the monomial symmetric polynomial plus lower terms, with coefficients that do not depend on `n`.

```lean
-- Definition.lean
structure IsJackFun (α : ℝ) (μ : YoungDiagram) (P : SymF) : Prop where
  /-- `P = m_μ + ∑_{ν < μ} c_ν m_ν` in the dominance order. -/
  triangular : ∃ c : YoungDiagram → ℝ, P = mFun μ + ∑ ν ∈ lowerSet μ.card μ, c ν • mFun ν
  /-- `P` is orthogonal to `m_ν` for `ν < μ`. -/
  orthogonal : ∀ ν ∈ lowerSet μ.card μ, zForm α P (mFun ν) = 0

theorem existsUnique_isJackFun (hα : 0 < α) (μ : YoungDiagram) : ∃! P, IsJackFun α μ P

noncomputable def jackFun (α : ℝ) (μ : YoungDiagram) : SymF := Classical.epsilon (IsJackFun α μ)

theorem isJackFun_jackFun (hα : 0 < α) (μ : YoungDiagram) : IsJackFun α μ (jackFun α μ)

theorem toVars_jackFun (hα : 0 < α) (μ : YoungDiagram) : ∃ c : YoungDiagram → ℝ, ∀ n,
    toVars n (jackFun α μ) = mSym n μ + ∑ ν ∈ lowerSet μ.card μ, c ν • mSym n ν
```

## The Jack symmetric functions, orthogonality and basis

`⟨P_μ, P_ν⟩ = 0` for all `μ ≠ ν`. The `P_μ` with `|μ| = n` form a basis of the part `Λ_n` of degree `n`. `jackFunBasis` is the basis of the space `V_N` of Definition 8.1, as a subspace of `Λ`. `toVars n` maps `Λ` onto the symmetric polynomials in `n` variables and is injective on `Λ_m` for `m ≤ n`.

```lean
-- Spectrum.lean
theorem jackFun_orthogonal (hα : 0 < α) (h : μ ≠ ν) :
    zForm α (jackFun α μ) (jackFun α ν) = 0

theorem span_jackFun (hα : 0 < α) : Submodule.span ℝ (Set.range (jackFun α)) = ⊤
```

```lean
-- Grading.lean
noncomputable def symDeg (n : ℕ) : Submodule ℝ SymF :=
  weightedHomogeneousSubmodule ℝ (fun k : ℕ => k + 1) n

theorem zForm_of_degree_ne (α : ℝ) (h : m ≠ n) {f g : SymF} (hf : f ∈ symDeg m)
    (hg : g ∈ symDeg n) : zForm α f g = 0

theorem mFun_mem (μ : YoungDiagram) : mFun μ ∈ symDeg μ.card

theorem jackFun_mem (hα : 0 < α) (μ : YoungDiagram) : jackFun α μ ∈ symDeg μ.card

theorem linearIndependent_jackFun (hα : 0 < α) : LinearIndependent ℝ (jackFun α)

theorem span_jackFun_degree (hα : 0 < α) (n : ℕ) :
    Submodule.span ℝ (jackFun α '' {μ | μ.card = n}) = symDeg n

theorem finiteDimensional_symDeg (n : ℕ) : FiniteDimensional ℝ (symDeg n)

noncomputable def jackFunBasis (hα : 0 < α) (N : ℕ) : Module.Basis (Diag N) ℝ
    (Submodule.span ℝ (Set.range fun μ : Diag N => jackFun α μ.1)) :=
  Module.Basis.span ((linearIndependent_jackFun hα).comp _ Subtype.val_injective)

lemma jackFunBasis_apply (hα : 0 < α) {N : ℕ} (μ : Diag N) :
    (jackFunBasis hα N μ : SymF) = jackFun α μ.1

theorem toVars_injOn_degree (h : m ≤ n) : Set.InjOn (toVars n) (symDeg m : Set SymF)

theorem exists_toVars_eq (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    ∃ f : SymF, toVars n f = p
```

## The Jack symmetric functions, Macdonald's characterization

Macdonald, Ch. VI, Section 10: there is exactly one family with `P_μ = m_μ +` a combination of the `m_ν` with `ν < μ` for all `μ`, and `⟨P_μ, P_ν⟩ = 0` for all `μ ≠ ν`. It is `jackFun α`.

```lean
-- Characterization.lean
theorem eq_jackFun_of_family (hα : 0 < α) {P : YoungDiagram → SymF}
    (h1 : ∀ μ, ∃ c : YoungDiagram → ℝ, P μ = mFun μ + ∑ ν ∈ lowerSet μ.card μ, c ν • mFun ν)
    (h2 : ∀ μ ν, μ ≠ ν → zForm α (P μ) (P ν) = 0) : P = jackFun α

theorem existsUnique_jackFamily (hα : 0 < α) : ∃! P : YoungDiagram → SymF,
    (∀ μ, ∃ c : YoungDiagram → ℝ, P μ = mFun μ + ∑ ν ∈ lowerSet μ.card μ, c ν • mFun ν) ∧
      ∀ μ ν, μ ≠ ν → zForm α (P μ) (P ν) = 0
```

## Definition 8.1, eq. (55): the pivot as a value of a Jack function

`π_μ(s) = P_μ(1^r) F_{μ,D}(s)`, where `P_μ(1^r)` is the value at `p₁ = p₂ = … = r`, for every real `r`.

```lean
-- Evaluation.lean
theorem pivot_eq (hD : 0 < D) (r s : ℝ) (μ : YoungDiagram) :
    pivot r D μ s = aeval (fun _ => r) (jackFun (1 / D) μ) * cellPoly D μ s
```

## Theorem 12.2, proof: the evaluation formula

`P_μ(1^n) = F_{μ,D}(nD) / (D^{|μ|} H_μ(D))`, which the paper cites from Macdonald, Ch. VI, (10.20). `jackFun_eval_const` is the formula for a real number `r` in the place of `n`. Its numerator is `Π_μ(r)` of eq. (58).

```lean
-- Evaluation.lean
theorem jackFun_eval_const (hD : 0 < D) (r : ℝ) (μ : YoungDiagram) :
    aeval (fun _ => r) (jackFun (1 / D) μ) =
      (∏ c ∈ μ.cells, (r + (c.2 : ℝ) / D - c.1)) / hook D μ

theorem jackFun_eval_one (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) :
    aeval (fun _ : Fin n => (1 : ℝ)) (toVars n (jackFun (1 / D) μ)) =
      cellPoly D μ (n * D) / (D ^ μ.card * hook D μ)
```

## Theorem 12.2, proof: linear independence

The Jack polynomials of length at most `n` are linearly independent in `n` variables. Those of larger length are zero.

```lean
-- FirstColumn.lean
lemma toVars_jackFun_indep (hα : 0 < α) {S : Finset YoungDiagram} (hS : ∀ ν ∈ S, ν.colLen 0 ≤ n)
    {b : YoungDiagram → ℝ} (h : ∑ ν ∈ S, b ν • toVars n (jackFun α ν) = 0) :
    ∀ ν ∈ S, b ν = 0

lemma toVars_jackFun_eq_zero (hα : 0 < α) (h : n < μ.colLen 0) : toVars n (jackFun α μ) = 0
```

## Theorem 12.3, proof: the Young graph with Jack edge multiplicities

The edges join `μ` to the diagrams `ν ⊃ μ` with one more cell (`covers μ`). The multiplicity `κ(μ, ν)` is the coefficient of `P_ν` in `p₁ P_μ` (`jackEdge_eq_of_sum`). The Pieri formula says that no other `P_ν` occurs. The multiplicities are positive. `jackEdge_eq` and `weight_mul_prod` give them as products over the rows and cells.

```lean
-- Spectrum.lean
def Addable (μ : YoungDiagram) (i : ℕ) : Prop := ∀ k < i, μ.rowLen i < μ.rowLen k

def yc (α : ℝ) (μ : YoungDiagram) (i : ℕ) : ℝ := α * μ.rowLen i - i

theorem weight_mul_prod (hα : 0 < α) (μ : YoungDiagram) {i : ℕ}
    (hi : i ∈ range (μ.colLen 0 + 1)) :
    weight α μ i * ∏ j ∈ (range (μ.colLen 0 + 1)).erase i, (yc α μ i - yc α μ j) =
      ∏ j ∈ range (μ.colLen 0), (yc α μ i - yc α μ j + 1)
```

```lean
-- Pieri.lean
noncomputable def addCell (μ : YoungDiagram) (i : ℕ) : YoungDiagram :=
  if h : Addable μ i then
    { cells := insert (i, μ.rowLen i) μ.cells
      isLowerSet := by
        rintro ⟨a, b⟩ ⟨c, d⟩ hcd hab
        obtain ⟨h1, h2⟩ : c ≤ a ∧ d ≤ b := hcd
        rw [mem_coe, mem_insert, YoungDiagram.mem_cells] at hab ⊢
        rcases hab with hab | hab
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
          rcases h1.lt_or_eq with h3 | rfl
          · exact .inr (YoungDiagram.mem_iff_lt_rowLen.2 (h2.trans_lt (h c h3)))
          · rcases h2.lt_or_eq with h4 | rfl
            · exact .inr (YoungDiagram.mem_iff_lt_rowLen.2 h4)
            · exact .inl rfl
        · exact .inr (μ.up_left_mem h1 h2 hab) }
  else μ

lemma rowLen_addCell (h : Addable μ i) (k : ℕ) :
    (addCell μ i).rowLen k = if k = i then μ.rowLen i + 1 else μ.rowLen k

noncomputable def covers (μ : YoungDiagram) : Finset YoungDiagram :=
  ((range (μ.colLen 0 + 1)).filter (Addable μ)).image (addCell μ)

theorem mem_covers : ν ∈ covers μ ↔ μ ≤ ν ∧ ν.card = μ.card + 1

noncomputable def jackEdge (α : ℝ) (μ ν : YoungDiagram) : ℝ :=
  zForm α (X 0 * jackFun α μ) (jackFun α ν) / zForm α (jackFun α ν) (jackFun α ν)

theorem jack_pieri (hα : 0 < α) (μ : YoungDiagram) :
    X 0 * jackFun α μ = ∑ ν ∈ covers μ, jackEdge α μ ν • jackFun α ν
```

```lean
-- Characterization.lean
theorem jackEdge_eq_of_sum (hα : 0 < α) {S : Finset YoungDiagram} {c : YoungDiagram → ℝ}
    (h : X 0 * jackFun α μ = ∑ ν ∈ S, c ν • jackFun α ν) (hν : ν ∈ S) :
    c ν = jackEdge α μ ν

theorem jackEdge_eq_zero (hα : 0 < α) (h : ν ∉ covers μ) : jackEdge α μ ν = 0
```

```lean
-- Evaluation.lean
theorem jackEdge_pos (hD : 0 < D) (h : ν ∈ covers μ) : 0 < jackEdge (1 / D) μ ν

theorem jackEdge_eq (hD : 0 < D) (h : Addable μ i) : jackEdge (1 / D) μ (addCell μ i) =
    weight (1 / D) μ i * hook D (addCell μ i) / hook D μ
```

## Theorem 12.3, proof: harmonicity

`∑_ν κ(μ, ν) π_ν(s) = (rs + |μ|) π_μ(s)`, the sum over the diagrams `ν ⊃ μ` with one more cell, for all real `r` and `s`. So `φ(μ) = π_μ(s) / (rs)_{|μ|}` is harmonic when `rs > 0`, and `φ(∅) = 1`. The paper cites this theorem from Kerov and from Borodin and Olshanski.

```lean
-- Harmonicity.lean
theorem pivot_harmonic (hD : 0 < D) (r s : ℝ) (μ : YoungDiagram) :
    ∑ ν ∈ covers μ, jackEdge (1 / D) μ ν * pivot r D ν s =
      (r * s + μ.card) * pivot r D μ s

theorem normalized_pivot_harmonic (hD : 0 < D) {r s : ℝ} (hrs : 0 < r * s) (μ : YoungDiagram) :
    ∑ ν ∈ covers μ, jackEdge (1 / D) μ ν * (pivot r D ν s / rising (r * s) ν.card) =
      pivot r D μ s / rising (r * s) μ.card

theorem normalized_pivot_bot (r D s : ℝ) :
    pivot r D ⊥ s / rising (r * s) (⊥ : YoungDiagram).card = 1
```

## Section 8.1 and after Theorem 12.3: integer rank

At a positive integer rank `n`, `π_μ(s) = P_μ(1^n) F_{μ,D}(s)`.

```lean
-- Evaluation.lean
theorem pivot_nat (hD : 0 < D) (n : ℕ) (s : ℝ) (μ : YoungDiagram) : pivot n D μ s =
    aeval (fun _ : Fin n => (1 : ℝ)) (toVars n (jackFun (1 / D) μ)) * cellPoly D μ s
```

## Definitions: the Thoma simplex and the moment identity

The Thoma simplex, the values of the power sums and of the symmetric functions at its points, the Jack moments of a measure, the identity of Theorem 12.3, and the hypotheses that name the parts of the theorem of Kerov, Okounkov and Olshanski.

```lean
-- ThomaSimplex.lean
def thomaSet : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
  {ω | Antitone ω.1 ∧ Antitone ω.2 ∧ (∀ i, 0 ≤ ω.1 i) ∧ (∀ i, 0 ≤ ω.2 i) ∧
    ∀ N, ∑ i ∈ range N, (ω.1 i + ω.2 i) ≤ 1}

abbrev Thoma : Type := thomaSet

noncomputable def thomaPow (D : ℝ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) (k : ℕ) : ℝ :=
  if k = 0 then 1 else ∑' i, ω.1 i ^ (k + 1) + (-D) ^ k * ∑' i, ω.2 i ^ (k + 1)

noncomputable def thomaEval (D : ℝ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) : SymF →ₐ[ℝ] ℝ :=
  aeval (thomaPow D ω)

noncomputable def jackMoment (D : ℝ) (M : Measure Thoma) (μ : YoungDiagram) : ℝ :=
  ∫ ω : Thoma, thomaEval D ω.1 (jackFun (1 / D) μ) ∂M
```

```lean
-- ThomaMoments.lean
def IsMomentMeasure (r D s : ℝ) (M : Measure Thoma) : Prop :=
  IsProbabilityMeasure M ∧ ∀ μ : YoungDiagram,
    ∫ p : Thoma × ℝ, p.2 ^ μ.card * thomaEval D p.1.1 (jackFun (1 / D) μ)
      ∂(M.prod (gammaMeasure (r * s) 1)) = pivot r D μ s

def harmonicSet (D : ℝ) : Set (YoungDiagram → ℝ) :=
  {φ | (∀ μ, 0 ≤ φ μ) ∧ φ ⊥ = 1 ∧ ∀ μ, ∑ ν ∈ covers μ, jackEdge (1 / D) μ ν * φ ν = φ μ}

def KOOBijection (D : ℝ) : Prop :=
  Set.BijOn (jackMoment D) {M : Measure Thoma | IsProbabilityMeasure M} (harmonicSet D)

def JackPositive (D : ℝ) : Prop :=
  ∀ (ω : Thoma) (μ : YoungDiagram), 0 ≤ thomaEval D ω.1 (jackFun (1 / D) μ)

def HarmonicRepresentation (D : ℝ) : Prop :=
  ∀ φ ∈ harmonicSet D, ∃ M : Measure Thoma, IsProbabilityMeasure M ∧ jackMoment D M = φ

def rowPoint : Thoma :=
  ⟨(unitSeq, 0), antitone_unitSeq, fun _ _ _ => le_rfl, unitSeq_nonneg, fun _ => le_rfl,
    fun N => by simpa using sum_unitSeq_le N⟩

def colPoint : Thoma :=
  ⟨(0, unitSeq), fun _ _ _ => le_rfl, antitone_unitSeq, fun _ => le_rfl, unitSeq_nonneg,
    fun N => by simpa using sum_unitSeq_le N⟩
```

```lean
-- RelativeDimension.lean
noncomputable def diagN (n : ℕ) : Finset YoungDiagram :=
  (finite_card_le n).toFinset.filter fun μ => μ.card = n

noncomputable def jackCoef (α : ℝ) (ν : YoungDiagram) (f : SymF) : ℝ :=
  zForm α f (jackFun α ν) / zForm α (jackFun α ν) (jackFun α ν)

noncomputable def relDim (α : ℝ) (ν : YoungDiagram) (m : ℕ) : SymF →ₗ[ℝ] ℝ :=
  (zForm α (X 0 ^ ν.card) (jackFun α ν))⁻¹ •
    (((zForm α).flip (jackFun α ν)).comp (LinearMap.mulLeft ℝ (X 0 ^ (ν.card - m))))

def cardTop : Filter YoungDiagram := comap YoungDiagram.card atTop
```

```lean
-- TransitionMoments.lean
noncomputable def trMoment (α : ℝ) (μ : YoungDiagram) (k : ℕ) : ℝ :=
  ∑ i ∈ range (μ.colLen 0 + 1), weight α μ i * yc α μ i ^ k
```

```lean
-- FrobeniusCoordinates.lean
def frobRow (ν : YoungDiagram) (i : ℕ) : ℕ := ν.rowLen i - i

def frobCol (ν : YoungDiagram) (j : ℕ) : ℕ := ν.colLen j - (j + 1)

noncomputable def frobPoint (ν : YoungDiagram) : Thoma :=
  ⟨(fun i => (frobRow ν i : ℝ) / ν.card, fun j => (frobCol ν j : ℝ) / ν.card),
    fun i j h => by
      have h1 := ν.rowLen_anti _ _ h
      have h2 : frobRow ν j ≤ frobRow ν i := by rw [frobRow, frobRow]; omega
      change (frobRow ν j : ℝ) / ν.card ≤ (frobRow ν i : ℝ) / ν.card
      gcongr,
    fun i j h => by
      have h1 := ν.colLen_anti _ _ h
      have h2 : frobCol ν j ≤ frobCol ν i := by rw [frobCol, frobCol]; omega
      change (frobCol ν j : ℝ) / ν.card ≤ (frobCol ν i : ℝ) / ν.card
      gcongr,
    fun i => by positivity, fun i => by positivity, fun N => by
      have h1 := sum_frob (le_max_right N ν.card)
      have h2 : ∑ i ∈ range N, frobRow ν i + ∑ i ∈ range N, frobCol ν i ≤ ν.card := by
        rw [← h1]
        exact add_le_add (sum_le_sum_of_subset (range_subset_range.2 (le_max_left _ _)))
          (sum_le_sum_of_subset (range_subset_range.2 (le_max_left _ _)))
      rw [sum_add_distrib, ← sum_div, ← sum_div, ← add_div]
      refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      exact_mod_cast h2⟩
```

## The two definitions of the Jack polynomials agree

The polynomial defined with the scalar product on the torus is the Jack function in n variables with parameter 1/D, for every n and every partition. The other theorems move statements from one definition to the other.

```lean
-- TorusLink.lean
theorem jackPoly_eq_toVars (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) :
    jackPoly D n μ = toVars n (jackFun (1 / D) μ)

theorem isJack_toVars_jackFun (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) :
    IsJack D n μ (toVars n (jackFun (1 / D) μ))

theorem jack_eq_aeval_toVars (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) (x : Fin n → ℂ) :
    jack D n μ x = aeval x (toVars n (jackFun (1 / D) μ))

theorem jackPoly_stable (hD : 0 < D) (μ : YoungDiagram) : ∃ c : YoungDiagram → ℝ, ∀ n,
    jackPoly D n μ = mSym n μ + ∑ ν ∈ lowerSet μ.card μ, c ν • mSym n ν

theorem jackPoly_eval_one (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) :
    aeval (fun _ : Fin n => (1 : ℝ)) (jackPoly D n μ) =
      cellPoly D μ (n * D) / (D ^ μ.card * hook D μ)

theorem jack_one (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) :
    jack D n μ (fun _ => 1) = ((cellPoly D μ (n * D) / (D ^ μ.card * hook D μ) : ℝ) : ℂ)

theorem pivot_eq_jackPoly (hD : 0 < D) (n : ℕ) (s : ℝ) (μ : YoungDiagram) :
    pivot n D μ s = aeval (fun _ : Fin n => (1 : ℝ)) (jackPoly D n μ) * cellPoly D μ s

theorem jackPoly_pieri (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) :
    (∑ i, X i) * jackPoly D n μ = ∑ ν ∈ covers μ, jackEdge (1 / D) μ ν • jackPoly D n ν
```

## Theorem 12.3: uniqueness, and the existence of the measure

For rs > 0 and s in W_infinity(r, d) there is exactly one measure. The existence part of the theorem of Kerov, Okounkov and Olshanski is proved.

```lean
-- ThomaUniqueness.lean
theorem measure_eq_of_jackMoment_eq (hD : 0 < D) {M M' : Measure Thoma} [IsProbabilityMeasure M]
    [IsProbabilityMeasure M'] (h : ∀ μ, jackMoment D M μ = jackMoment D M' μ) : M = M'
```

```lean
-- ThomaMoments.lean
theorem isMomentMeasure_iff (hrs : 0 < r * s) {M : Measure Thoma} :
    IsMomentMeasure r D s M ↔ IsProbabilityMeasure M ∧
      ∀ μ : YoungDiagram, jackMoment D M μ = pivot r D μ s / rising (r * s) μ.card

theorem isMomentMeasure_unique (hD : 0 < D) (hrs : 0 < r * s) {M M' : Measure Thoma}
    (h : IsMomentMeasure r D s M) (h' : IsMomentMeasure r D s M') : M = M'
```

```lean
-- TransitionMoments.lean
theorem exists_trMoment_sub_le (hα : 0 < α) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ μ : YoungDiagram,
    |trMoment α μ (k + 3) - ∑ c ∈ μ.cells, α * (k + 2) * (α * c.2 - c.1) ^ (k + 1)| ≤
      C * (μ.card : ℝ) ^ (k + 1)
```

```lean
-- RelativeDimension.lean
theorem tendsto_relDim_X_mul (hα : 0 < α) (k m : ℕ) (f : SymF) :
    Tendsto (fun ν => relDim α ν (m + k + 1) (X k * f) -
      trMoment α ν (k + 2) / (α * ν.card) ^ (k + 1) * relDim α ν m f) cardTop (𝓝 0)
```

```lean
-- FrobeniusCoordinates.lean
theorem tendsto_trMoment_sub_thomaPow (hα : 0 < α) (k : ℕ) :
    Tendsto (fun ν : YoungDiagram => trMoment α ν (k + 3) / (α * ν.card) ^ (k + 2) -
      thomaPow (1 / α) (frobPoint ν).1 (k + 1)) cardTop (𝓝 0)
```

```lean
-- HarmonicRepresentation.lean
theorem tendsto_relDim_sub_thomaEval (hα : 0 < α) (hf : f ∈ symDeg m) :
    Tendsto (fun ν => relDim α ν m f - thomaEval (1 / α) (frobPoint ν).1 f) cardTop (𝓝 0)

theorem harmonicRepresentation (hD : 0 < D) : HarmonicRepresentation D

theorem existsUnique_isMomentMeasure (hD : 0 < D) (hrs : 0 < r * s) (hs : s ∈ locusInf r D) :
    ∃! M : Measure Thoma, IsMomentMeasure r D s M
```

## Theorem 12.3: the equivalence, with a hypothesis

The direction from the measure to s in W_infinity(r, d) has as a hypothesis that the Jack functions are nonnegative on the Thoma simplex. This is not proved.

```lean
-- ThomaMoments.lean
theorem kooBijection_iff (hD : 0 < D) :
    KOOBijection D ↔ JackPositive D ∧ HarmonicRepresentation D

theorem mem_locusInf_of_isMomentMeasure (hrs : 0 < r * s) (hpos : JackPositive D)
    {M : Measure Thoma} (h : IsMomentMeasure r D s M) : s ∈ locusInf r D

theorem moment_iff_of_koo (hD : 0 < D) (hrs : 0 < r * s) (hK : KOOBijection D) :
    s ∈ locusInf r D ↔ ∃! M : Measure Thoma, IsMomentMeasure r D s M
```

```lean
-- HarmonicRepresentation.lean
theorem moment_iff_of_jackPositive (hD : 0 < D) (hrs : 0 < r * s) (hpos : JackPositive D) :
    s ∈ locusInf r D ↔ ∃! M : Measure Thoma, IsMomentMeasure r D s M
```

## Theorem 12.3: cases without a hypothesis

The point mass cases r = 1, s = D, r = -1/D and s = -1, and the last sentence, the case rs = 0.

```lean
-- ThomaMoments.lean
theorem moment_rank_one (hD : 0 < D) (hs : 0 < s) :
    s ∈ locusInf 1 D ∧ IsMomentMeasure 1 D s (Measure.dirac rowPoint) ∧
      ∀ M : Measure Thoma, IsMomentMeasure 1 D s M → M = Measure.dirac rowPoint

theorem moment_spectral_step (hD : 0 < D) (hr : 0 < r) :
    D ∈ locusInf r D ∧ IsMomentMeasure r D D (Measure.dirac rowPoint) ∧
      ∀ M : Measure Thoma, IsMomentMeasure r D D M → M = Measure.dirac rowPoint

theorem moment_rank_dual (hD : 0 < D) (hs : s < 0) :
    s ∈ locusInf (-1 / D) D ∧ IsMomentMeasure (-1 / D) D s (Measure.dirac colPoint) ∧
      ∀ M : Measure Thoma, IsMomentMeasure (-1 / D) D s M → M = Measure.dirac colPoint

theorem moment_spectral_neg_one (hD : 0 < D) (hr : r < 0) :
    -1 ∈ locusInf r D ∧ IsMomentMeasure r D (-1) (Measure.dirac colPoint) ∧
      ∀ M : Measure Thoma, IsMomentMeasure r D (-1) M → M = Measure.dirac colPoint

theorem moment_of_mul_eq_zero (hD : 0 < D) (h : r * s = 0) (M : Measure Thoma)
    [IsProbabilityMeasure M] (μ : YoungDiagram) :
    ∫ ω : Thoma, (0 : ℝ) ^ μ.card * thomaEval D ω.1 (jackFun (1 / D) μ) ∂M = pivot r D μ s
```

## Corollary 12.4: the Laguerre symmetric functions

The coefficient `dim(μ, λ)` of `P_λ` in `p_1^{|λ|-|μ|} P_μ`, and `L_λ` with the sum over `μ ⊆ λ` as the paper prints it. `hookBO D λ` is `H(λ, D)` and `hookBO' D λ` is `H'(λ, D)`, the hook products of eq. (63).

```lean
-- LaguerreSymmetric.lean
noncomputable def jackDim (D : ℝ) (μ l : YoungDiagram) : ℝ :=
  jackCoef (1 / D) l (X 0 ^ (l.card - μ.card) * jackFun (1 / D) μ)

def skewProd (r D s : ℝ) (μ l : YoungDiagram) : ℝ :=
  ∏ c ∈ l.cells \ μ.cells, (r * D - root D c) * (s - root D c)

noncomputable def subDiagrams (l : YoungDiagram) : Finset YoungDiagram :=
  (finite_card_le l.card).toFinset.filter fun μ => μ ≤ l

noncomputable def lagFun (D r s : ℝ) (l : YoungDiagram) : SymF :=
  ∑ μ ∈ subDiagrams l, ((-1) ^ (l.card - μ.card) *
    (jackDim D μ l / (l.card - μ.card).factorial) *
    (hookBO D l * hookBO' D μ / (hookBO' D l * hookBO D μ)) * skewProd r D s μ l) •
      jackFun (1 / D) μ

theorem lagFun_eq (hD : 0 < D) (r s : ℝ) (l : YoungDiagram) :
    lagFun D r s l = expLow D r s (-1) (jackFun (1 / D) l)
```

The operator `Δ` in `L_λ = e^{-Δ} P_λ`, and the form for which it is adjoint to the multiplication by `p_1`.

```lean
-- Lowering.lean
noncomputable def lowOp (D r s : ℝ) : Module.End ℝ SymF :=
  (r * s) • derOp (pderiv 0) + (r * D + s) • derOp derU +
    D • (derOp derU * lapOp (1 / D) - lapOp (1 / D) * derOp derU)
```

```lean
-- PivotForm.lean
theorem pivForm_X_mul (hD : 0 < D) (r s : ℝ) (f g : SymF) :
    pivForm hD r s (X 0 * f) g = pivForm hD r s f (lowOp D r s g)
```

## Corollary 12.4, proof: the orthogonality

`E[L_λ L_μ] = δ_{λμ} H(λ, D) π_λ(s)`, first for the functional `E f = [e^Δ f]_0` and all real `r` and `s`, then for the law of `(ω, ρ)`. The norm of the Jack functions is `⟨P_λ, P_λ⟩ = H(λ, D) / H'(λ, D)`.

```lean
-- JackNorm.lean
theorem normSq_jackFun (hD : 0 < D) (μ : YoungDiagram) :
    zForm (1 / D) (jackFun (1 / D) μ) (jackFun (1 / D) μ) = hookBO D μ / hookBO' D μ
```

```lean
-- LaguerreSymmetric.lean
theorem lagE_jackFun (hD : 0 < D) (r s : ℝ) (μ : YoungDiagram) :
    lagE hD r s (jackFun (1 / D) μ) = pivot r D μ s

theorem lagE_lagFun_mul [DecidableEq YoungDiagram] (hD : 0 < D) (r s : ℝ) (l μ : YoungDiagram) :
    lagE hD r s (lagFun D r s l * lagFun D r s μ) =
      if l = μ then hookBO D l * pivot r D l s else 0
```

```lean
-- LaguerreModel.lean
noncomputable def coneEval (D : ℝ) (p : Thoma × ℝ) : SymF →ₐ[ℝ] ℝ :=
  aeval fun k => p.2 ^ (k + 1) * thomaPow D p.1.1 k

noncomputable abbrev coneLaw (M : Measure Thoma) (a : ℝ) : Measure (Thoma × ℝ) :=
  M.prod (gammaMeasure a 1)

theorem integral_coneEval (hD : 0 < D) (hrs : 0 < r * s) {M : Measure Thoma}
    (hM : IsMomentMeasure r D s M) (f : SymF) :
    ∫ p, coneEval D p f ∂(coneLaw M (r * s)) = lagE hD r s f

theorem integral_lagFun_mul [DecidableEq YoungDiagram] (hD : 0 < D) (hrs : 0 < r * s)
    {M : Measure Thoma} (hM : IsMomentMeasure r D s M) (l μ : YoungDiagram) :
    ∫ p, coneEval D p (lagFun D r s l) * coneEval D p (lagFun D r s μ) ∂(coneLaw M (r * s)) =
      if l = μ then hookBO D l * pivot r D l s else 0
```

## Corollary 12.4: the unitary map

The completion of the pairing at `s`, modulo its null space, is mapped onto the `L²` space of the law of `(ω, ρ)` with `P_λ ↦ H(λ, D)^{-1/2} L_λ`. There is exactly one such map. The symmetric functions are dense because a square integrable function that is orthogonal to all of them is zero.

```lean
-- LaguerreModel.lean
structure ConeMeasure (B : Measure (Thoma × ℝ)) : Prop where
  finite : IsFiniteMeasure B
  pos : ∀ᵐ p ∂B, 0 < p.2
  exp : ∃ δ : ℝ, 0 < δ ∧ Integrable (fun p : Thoma × ℝ => Real.exp (δ * p.2)) B

theorem eq_zero_of_forall_integral_coneEval (hD : 0 < D) {B : Measure (Thoma × ℝ)}
    (hB : ConeMeasure B) {ψ : Thoma × ℝ → ℝ} (hψ : MemLp ψ 2 B)
    (h0 : ∀ f : SymF, ∫ p, coneEval D p f * ψ p ∂B = 0) : ψ =ᵐ[B] 0
```

```lean
-- LaguerreUnitary.lean
noncomputable def pairForm (hD : 0 < D) (r s : ℝ) : SymF →ₗ[ℝ] SymF →ₗ[ℝ] ℝ :=
  (jackBasis (one_div_pos.2 hD)).constr ℝ fun μ =>
    pivot r D μ s • (jackBasis (one_div_pos.2 hD)).coord μ

theorem pairForm_eq_sum (hD : 0 < D) (r s : ℝ) (f g : SymF) :
    pairForm hD r s f g = ((jackBasis (one_div_pos.2 hD)).repr f).sum fun μ x =>
      x * (jackBasis (one_div_pos.2 hD)).repr g μ * pivot r D μ s

def PairingSpace (r D s : ℝ) (_ : 0 < D) (_ : s ∈ locusInf r D) : Type := SymF

theorem laguerre_model_of_isMomentMeasure (hD : 0 < D) (hrs : 0 < r * s) (hs : s ∈ locusInf r D)
    {M : Measure Thoma} (hM : IsMomentMeasure r D s M) :
    ∃! U : Completion (PairingSpace r D s hD hs) ≃ₗᵢ[ℝ] Lp ℝ 2 (coneLaw M (r * s)),
      ∀ l : YoungDiagram, U (pairJack hD hs l : Completion (PairingSpace r D s hD hs)) =
        (√(hookBO D l))⁻¹ • coneLp hD hrs hM (lagFun D r s l)

theorem laguerre_model (hD : 0 < D) (hrs : 0 < r * s) (hs : s ∈ locusInf r D) :
    ∃! M : Measure Thoma, ∃ hM : IsMomentMeasure r D s M,
      ∃! U : Completion (PairingSpace r D s hD hs) ≃ₗᵢ[ℝ] Lp ℝ 2 (coneLaw M (r * s)),
        ∀ l : YoungDiagram, U (pairJack hD hs l : Completion (PairingSpace r D s hD hs)) =
          (√(hookBO D l))⁻¹ • coneLp hD hrs hM (lagFun D r s l)
```

## After Corollary 12.4: the measure at the retained points `s = jD`

For `r > 0` nonintegral and `1 ≤ j ≤ ⌈r⌉` the measure of `(ω, ρ)` is the image of the `j`-variable Laguerre law under `ρ = ∑ x_i`, `u_i = x_i / ρ` and `v = 0`.

```lean
-- LaguerreLaw.lean
def orderedCone (j : ℕ) : Set (Fin j → ℝ) := {x | Antitone x ∧ ∀ i, 0 ≤ x i}

noncomputable def laguerreDensity (D r : ℝ) (j : ℕ) (x : Fin j → ℝ) : ℝ :=
  (∏ i, x i ^ ((r - j + 1) * D - 1) * Real.exp (-x i)) *
    ∏ p : Fin j × Fin j with p.1 < p.2, |x p.1 - x p.2| ^ (2 * D)

noncomputable def laguerreLaw (D r : ℝ) (j : ℕ) : Measure (Fin j → ℝ) :=
  (volume.restrict (orderedCone j)).withDensity fun x =>
    ENNReal.ofReal (laguerreDensity D r j x / ∫ y in orderedCone j, laguerreDensity D r j y)

noncomputable def normSeq (x : Fin j → ℝ) : (ℕ → ℝ) × (ℕ → ℝ) :=
  (fun i => if h : i < j then x ⟨i, h⟩ / ∑ k, x k else 0, 0)

noncomputable def toThoma (w : (ℕ → ℝ) × (ℕ → ℝ)) : Thoma :=
  if h : w ∈ thomaSet then ⟨w, h⟩ else rowPoint

noncomputable def conePoint (x : Fin j → ℝ) : Thoma × ℝ := (toThoma (normSeq x), ∑ i, x i)

lemma normSeq_mem {x : Fin j → ℝ} (hx : x ∈ orderedCone j) (h0 : 0 < ∑ i, x i) :
    normSeq x ∈ thomaSet

theorem isProbabilityMeasure_laguerreLaw (hD : 0 < D) (hr : 0 < (r - j + 1) * D) :
    IsProbabilityMeasure (laguerreLaw D r j)

theorem integral_laguerreLaw_toVars (hD : 0 < D) (hr : 0 < (r - j + 1) * D) (f : SymF) :
    ∫ x, eval x (toVars j f) ∂(laguerreLaw D r j) = lagE hD r (j * D) f

theorem laguerre_law_of_lt (hD : 0 < D) (hj : 1 ≤ j) (hr : (j : ℝ) - 1 < r) {M : Measure Thoma}
    (hM : IsMomentMeasure r D (j * D) M) :
    (laguerreLaw D r j).map conePoint = coneLaw M (r * (j * D))

theorem laguerre_law (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) (hj : 1 ≤ j)
    (hj' : j ≤ ⌈r⌉₊) : (j : ℝ) * D ∈ locusInf r D ∧ IsProbabilityMeasure (laguerreLaw D r j) ∧
      ∃ M : Measure Thoma, IsMomentMeasure r D (j * D) M ∧
        (∀ M', IsMomentMeasure r D (j * D) M' → M' = M) ∧
          (laguerreLaw D r j).map conePoint = coneLaw M (r * (j * D))
```

The integrals of symmetric functions against the weight, by integration by parts, and the uniqueness of a measure on the Thoma cone with given integrals.

```lean
-- LoweringVariables.lean
theorem toVars_lowOp (hD : 0 < D) (r : ℝ) (n : ℕ) (f : SymF) :
    toVars n (lowOp D r (n * D) f) = ∑ o, X o * pderiv o (pderiv o (toVars n f)) +
      ((r - n + 1) * D) • ∑ o, pderiv o (toVars n f) +
        (2 * D) • ∑ x ∈ pairs n, quot (toVars n f) x
```

```lean
-- LaguerreIntegral.lean
theorem integral_vdm_lowOp (hD : 0 < D) (hr : 0 < (r - n + 1) * D) (f : SymF) :
    ∫ x, vdm D x * eval x (toVars n (lowOp D r (n * D) f)) ∂(gammaPi n ((r - n + 1) * D)) =
      ∫ x, vdm D x * eval x (toVars n (derN f)) ∂(gammaPi n ((r - n + 1) * D))

theorem integral_vdm_eq (hD : 0 < D) (hr : 0 < (r - n + 1) * D) (f : SymF) :
    ∫ x, vdm D x * eval x (toVars n f) ∂(gammaPi n ((r - n + 1) * D)) =
      (∫ x, vdm D x ∂(gammaPi n ((r - n + 1) * D))) * lagE hD r (n * D) f
```

```lean
-- ConeUniqueness.lean
theorem coneMeasure_ext (hD : 0 < D) {P Q : Measure (Thoma × ℝ)} (hP : ConeMeasure P)
    (hQ : ConeMeasure Q) (h : ∀ f : SymF, ∫ p, coneEval D p f ∂P = ∫ p, coneEval D p f ∂Q) :
    P = Q
```

## The method: the Lax operator

`L(w^k f) = ∑_{l≥1} w^{k+l} p_l^⊥ f + ∑_{l<k} w^l p_{k-l} f + (α-1) k w^k f` on `Λ[w]`, with `p_l^⊥ = α l ∂/∂p_l`. It is symmetric, `[L, p_{j+1}] = α(j+1) w^{j+1}`, and `L w = w(L + α - 1) + ι` with `ι(w^k f) = p_{k+1} f`. `lapW` is a second operator that commutes with `L`, and `lap` is its restriction to `Λ`.

```lean
-- Lax.lean
noncomputable def lUp (α : ℝ) : Derivation ℝ SymF (Polynomial SymF) :=
  mkDerivation ℝ fun k => Polynomial.monomial (k + 1) (C (α * (k + 1)))

noncomputable def band (α : ℝ) (T : ℕ → SymF →ₗ[ℝ] SymF) (u : ℕ → ℝ) :
    Polynomial SymF →ₗ[ℝ] Polynomial SymF :=
  Polynomial.lsum fun k =>
    u k • (LinearMap.mulLeft ℝ (Polynomial.X ^ k)).comp (lUp α : SymF →ₗ[ℝ] Polynomial SymF) +
    ∑ l ∈ range k, u l • ((Polynomial.monomial l).restrictScalars ℝ).comp
      (LinearMap.mulLeft ℝ (X (k - l - 1))) +
    ((Polynomial.monomial k).restrictScalars ℝ).comp (T k)

noncomputable def lax (α : ℝ) : Polynomial SymF →ₗ[ℝ] Polynomial SymF :=
  band α (fun k => ((α - 1) * k) • LinearMap.id) fun _ => 1

theorem lax_monomial (α : ℝ) (k : ℕ) (f : SymF) : lax α (Polynomial.monomial k f) =
    Polynomial.X ^ k * lUp α f + ∑ l ∈ range k, Polynomial.monomial l (X (k - l - 1) * f) +
      ((α - 1) * k) • Polynomial.monomial k f

theorem lax_symm (α : ℝ) (F G : Polynomial SymF) :
    wForm α (lax α F) G = wForm α F (lax α G)

theorem lax_X_mul (α : ℝ) (j : ℕ) (F : Polynomial SymF) :
    lax α (Polynomial.C (X j) * F) = Polynomial.C (X j) * lax α F +
      (α * (j + 1)) • (Polynomial.X ^ (j + 1) * F)

noncomputable def iota : Polynomial SymF →ₗ[SymF] SymF :=
  Polynomial.lsum fun k => LinearMap.mulLeft SymF (X k)

@[simp] lemma iota_monomial (k : ℕ) (f : SymF) : iota (Polynomial.monomial k f) = X k * f

theorem lax_w_mul (α : ℝ) (F : Polynomial SymF) : lax α (Polynomial.X * F) =
    Polynomial.X * lax α F + (α - 1) • (Polynomial.X * F) + Polynomial.C (iota F)

noncomputable def ham (α : ℝ) (q : Polynomial ℝ) : SymF →ₗ[ℝ] SymF :=
  ((Polynomial.lcoeff SymF 0).restrictScalars ℝ).comp ((Polynomial.aeval (lax α) q).comp
    (Polynomial.CAlgHom (R := ℝ) (A := SymF)).toLinearMap)

theorem ham_symm (α : ℝ) (q : Polynomial ℝ) (f g : SymF) :
    zForm α (ham α q f) g = zForm α f (ham α q g)

noncomputable def lap (α : ℝ) : SymF →ₗ[ℝ] SymF :=
  ham α (Polynomial.C (1 / (2 * α)) * (Polynomial.X ^ 3 - Polynomial.C (α - 1) * Polynomial.X ^ 2))

noncomputable def lapW (α : ℝ) : Polynomial SymF →ₗ[ℝ] Polynomial SymF :=
  band α (fun k => lap α + ((α - 1) * (k * (k - 1) / 2)) • LinearMap.id) fun k => k

theorem lap_iota (hα : α ≠ 0) (F : Polynomial SymF) :
    lap α (iota F) = iota (lapW α F + lax α F)

theorem lapW_lax (hα : 0 < α) (F : Polynomial SymF) :
    lapW α (lax α F) = lax α (lapW α F)
```

## The method: triangularity

`mark o` puts a variable `x_o` in the place of `w`. The Lax operator becomes `Y_o = α x_o ∂/∂x_o + ∑_{j≠o} Q_{oj}` with `(x_o - x_j) Q_{oj} F = x_j (F - s_{oj} F)`. It is triangular for the dominance order, and `lead_lax` is its action on the coefficients at the rearrangements of `μ`.

```lean
-- MarkedVariable.lean
noncomputable def exch (o j : Fin n) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  (basisMonomials (Fin n) ℝ).constr ℝ fun a =>
    ∑ r ∈ Ico (a j) (a o), monomial (move a o j r (a o + a j - r)) (1 : ℝ) -
      ∑ r ∈ Ico (a o) (a j), monomial (move a o j r (a o + a j - r)) (1 : ℝ)

theorem exch_spec (h : o ≠ j) (F : MvPolynomial (Fin n) ℝ) :
    (X o - X j) * exch o j F = X j * (F - rename (Equiv.swap o j) F)

noncomputable def cher (α : ℝ) (o : Fin n) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  α • (LinearMap.mulLeft ℝ (X o)).comp (pderiv o : Derivation ℝ
    (MvPolynomial (Fin n) ℝ) (MvPolynomial (Fin n) ℝ)).toLinearMap +
    ∑ j ∈ univ.erase o, exch o j

noncomputable def mark (o : Fin n) : Polynomial SymF →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  Polynomial.eval₂AlgHom (toVars n) (X o) fun _ => Commute.all _ _

theorem mark_lax (α : ℝ) (o : Fin n) (F : Polynomial SymF) :
    mark o (lax α F) = cher α o (mark o F)

def suppW (p : (ℕ → ℕ) → Prop) : Submodule ℝ (Polynomial SymF) where
  carrier := {F | ∀ (n : ℕ) (o : Fin n), mark o F ∈ restrictSupport ℝ {a | p (tail a)}}
  add_mem' hF hG n o := by rw [map_add]; exact Submodule.add_mem _ (hF n o) (hG n o)
  zero_mem' n o := by rw [map_zero]; exact Submodule.zero_mem _
  smul_mem' c F hF n o := by rw [map_smul]; exact Submodule.smul_mem _ c (hF n o)

lemma lax_mem_suppW {p : (ℕ → ℕ) → Prop} (hp : DownClosed p) (α : ℝ) {F : Polynomial SymF}
    (hF : F ∈ suppW p) : lax α F ∈ suppW p

noncomputable def lead (n : ℕ) (μ : YoungDiagram) (i : ℕ) : Polynomial SymF →ₗ[ℝ] ℝ :=
  if h : i < n then (lcoeff ℝ (expF n μ)).comp (mark ⟨i, h⟩).toLinearMap else 0

theorem lead_lax (α : ℝ) (h : μ.colLen 0 ≤ n) {F : Polynomial SymF}
    (hF : F ∈ suppW fun x => Under x (dtail μ)) {i : ℕ} (hi : i < n) :
    lead n μ i (lax α F) = (α * μ.rowLen i - i) * lead n μ i F + ∑ j ∈ range i, lead n μ j F
```

## The method: the spectral decomposition of P_μ

With `y_i = α μ_i - i` for the rows `i = 0, …, ℓ(μ)`, the product `∏_i (L - y_i)` kills `P_μ`. So `P_μ = ∑ v_i` with `L v_i = y_i v_i`, and `[w⁰] v_i = c_i P_μ` with `c_i ≥ 0`. The function `G_μ(z) = ∑ c_i / (z - y_i)` is a product over the rows, and it determines `μ`.

```lean
-- Spectrum.lean
theorem nodal_jackFun (hα : 0 < α) (μ : YoungDiagram) : Polynomial.aeval (lax α)
    (Lagrange.nodal (range (μ.colLen 0 + 1)) (yc α μ)) (Polynomial.C (jackFun α μ)) = 0

theorem ham_jackFun (hα : 0 < α) (q : Polynomial ℝ) (μ : YoungDiagram) :
    ham α q (jackFun α μ) = mCoeff μ (ham α q (jackFun α μ)) • jackFun α μ

noncomputable def vec (α : ℝ) (μ : YoungDiagram) (i : ℕ) : Polynomial SymF :=
  Polynomial.aeval (lax α) (Lagrange.basis (range (μ.colLen 0 + 1)) (yc α μ) i)
    (Polynomial.C (jackFun α μ))

noncomputable def weight (α : ℝ) (μ : YoungDiagram) (i : ℕ) : ℝ := mCoeff μ ((vec α μ i).coeff 0)

lemma sum_vec (hα : 0 < α) (μ : YoungDiagram) :
    ∑ i ∈ range (μ.colLen 0 + 1), vec α μ i = Polynomial.C (jackFun α μ)

lemma coeff_zero_vec (hα : 0 < α) (μ : YoungDiagram) (i : ℕ) :
    (vec α μ i).coeff 0 = weight α μ i • jackFun α μ

theorem lax_vec (hα : 0 < α) {i : ℕ} (hi : i ∈ range (μ.colLen 0 + 1)) :
    lax α (vec α μ i) = yc α μ i • vec α μ i

lemma weight_nonneg (hα : 0 < α) {i : ℕ} (hi : i ∈ range (μ.colLen 0 + 1)) :
    0 ≤ weight α μ i

theorem sum_weight (hα : 0 < α) (μ : YoungDiagram) :
    ∑ i ∈ range (μ.colLen 0 + 1), weight α μ i = 1

theorem sum_weight_mul_yc (hα : 0 < α) (μ : YoungDiagram) :
    ∑ i ∈ range (μ.colLen 0 + 1), weight α μ i * yc α μ i = 0

noncomputable def genG (α : ℝ) (μ : YoungDiagram) (z : ℝ) : ℝ :=
  ∑ i ∈ range (μ.colLen 0 + 1), weight α μ i / (z - yc α μ i)

theorem genG_eq (hα : 0 < α) (μ : YoungDiagram) {z : ℝ}
    (hz : ∀ i ∈ range (μ.colLen 0 + 1), z ≠ yc α μ i) : genG α μ z =
      (∏ j ∈ range (μ.colLen 0), (z - yc α μ j + 1) / (z - yc α μ j)) / (z + μ.colLen 0)

theorem weight_pos (hα : 0 < α) {i : ℕ} (h : Addable μ i) : 0 < weight α μ i

theorem weight_eq_zero (hα : 0 < α) {i : ℕ} (hi : i ∈ range (μ.colLen 0 + 1))
    (h : ¬ Addable μ i) : weight α μ i = 0

theorem eq_of_genG (hα : 0 < α) (S : Finset ℝ) (h : ∀ z ∉ S, genG α μ z = genG α ν z) :
    μ = ν
```

```lean
-- Harmonicity.lean
theorem sum_weight_mul_yc_sq (hα : 0 < α) (μ : YoungDiagram) :
    ∑ i ∈ range (μ.colLen 0 + 1), weight α μ i * yc α μ i ^ 2 = α * μ.card

theorem ham_sq_of_degree (hα : 0 < α) {f : SymF} (hf : f ∈ symDeg n) :
    ham α (Polynomial.X ^ 2) f = (α * n) • f
```

```lean
-- Pieri.lean
theorem iota_vec (hα : 0 < α) (h : Addable μ i) :
    iota (vec α μ i) = jackEdge α μ (addCell μ i) • jackFun α (addCell μ i)
```

## The method: removing the first column

In exactly `ℓ = ℓ(μ)` variables `P_μ = x₁ ⋯ x_ℓ P_{μ⁻}`, where `μ⁻` is `μ` without its first column. The hook products satisfy the same recursion as the values at `x = 1`.

```lean
-- FirstColumn.lean
noncomputable def prodX (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  monomial (Finsupp.equivFunOnFinite.symm fun _ => 1) 1

noncomputable def stripCol (μ : YoungDiagram) : YoungDiagram where
  cells := μ.cells.preimage (fun c => (c.1, c.2 + 1)) (Function.Injective.injOn fun a b h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (Nat.add_right_cancel h2))
  isLowerSet := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hcd hab
    obtain ⟨h1, h2⟩ : c ≤ a ∧ d ≤ b := hcd
    rw [mem_coe, mem_preimage, YoungDiagram.mem_cells] at hab ⊢
    exact μ.up_left_mem h1 (Nat.succ_le_succ h2) hab

lemma rowLen_stripCol (μ : YoungDiagram) (i : ℕ) :
    (stripCol μ).rowLen i = μ.rowLen i - 1

theorem toVars_jackFun_eq (hα : 0 < α) (μ : YoungDiagram) :
    toVars (μ.colLen 0) (jackFun α μ) =
      prodX (μ.colLen 0) * toVars (μ.colLen 0) (jackFun α (stripCol μ))
```

```lean
-- Evaluation.lean
noncomputable def firstCol (α : ℝ) (μ : YoungDiagram) : ℝ :=
  ∏ i ∈ range (μ.colLen 0), ((μ.colLen 0 : ℝ) + α * (stripCol μ).rowLen i - i)

lemma contentProd_stripCol (α : ℝ) (μ : YoungDiagram) : contentProd α μ (μ.colLen 0) =
    contentProd α (stripCol μ) (μ.colLen 0) * firstCol α μ

lemma hook_stripCol (D : ℝ) (μ : YoungDiagram) :
    hook D μ = hook D (stripCol μ) * firstCol (1 / D) μ
```

```lean
-- Specialization.lean
noncomputable def evalC (r : ℝ) : SymF →ₐ[ℝ] ℝ := aeval fun _ => r

theorem jackEdge_mul_evalC (hα : 0 < α) (r : ℝ) (h : Addable μ i) :
    jackEdge α μ (addCell μ i) * evalC r (jackFun α (addCell μ i)) =
      (r + yc α μ i) * weight α μ i * evalC r (jackFun α μ)

noncomputable def contentProd (α : ℝ) (μ : YoungDiagram) (r : ℝ) : ℝ :=
  ∏ c ∈ μ.cells, (r + α * c.2 - c.1)

theorem exists_evalC (hα : 0 < α) (μ : YoungDiagram) :
    ∃ x ≠ 0, ∀ r, evalC r (jackFun α μ) = x * contentProd α μ r
```
