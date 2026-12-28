/-
"The Barnes--Gindikin Symbol at Fractional Rank": the formal Jack--Riesz pairing itself.
Definition 8.1 (the pairing, its semidefiniteness and its kernel), Proposition 8.2 (the Gram
determinant), Proposition 8.3 (the pivots as Jack z-measure weights), Proposition 8.7 (discrete
points collapse the model in rows) with the kernel of Definition 8.6, and the algebraic part of
Corollary 12.1 (positivity at the balanced point `s = rD`).

The paper uses the Jack polynomials here only as a basis of `V_N` indexed by the partitions of
degree at most `N`. So `V` is an arbitrary real vector space with a basis `P` indexed by the Young
diagrams with at most `N` cells. `jackBasis` in `GindikinRank.JackPolynomials` is the case of the
Jack polynomials in `n ≥ N` variables.
-/
import GindikinRank.Stabilize
import GindikinRank.RankNull
import GindikinRank.Ladder
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Basic.Sign.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.Polynomial.Pochhammer

namespace GindikinRank

open Finset

/-- The Young diagrams with at most `N` cells. -/
abbrev Diag (N : ℕ) : Type := {μ : YoungDiagram // μ.card ≤ N}

noncomputable instance (N : ℕ) : Fintype (Diag N) := (finite_card_le N).fintype

noncomputable instance (N : ℕ) : DecidableEq (Diag N) := Classical.decEq _

variable {r D s : ℝ} {N : ℕ} {μ : YoungDiagram} {c c₀ : ℕ × ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (P : Module.Basis (Diag N) ℝ V)

/-! ### Definition 8.1 -/

/-- The formal pairing `⟨∑ a_λ P_λ, ∑ b_λ P_λ⟩ = ∑ a_λ b_λ π_λ(s)`, eq. (56), on a real vector
space with a basis `P_λ`, `|λ| ≤ N`. -/
noncomputable def pairing (r D s : ℝ) : LinearMap.BilinForm ℝ V :=
  ∑ μ : Diag N, pivot r D μ.1 s • (P.coord μ).smulRight (P.coord μ)

lemma pairing_apply (v w : V) :
    pairing P r D s v w = ∑ μ : Diag N, P.repr v μ * P.repr w μ * pivot r D μ.1 s := by
  simp only [pairing, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    Module.Basis.coord_apply, smul_eq_mul]
  exact sum_congr rfl fun μ _ => by ring

lemma pairing_basis_left (μ : Diag N) (w : V) :
    pairing P r D s (P μ) w = P.repr w μ * pivot r D μ.1 s := by
  rw [pairing_apply, sum_eq_single μ (fun ν _ h => by simp [Ne.symm h]) (by simp)]
  simp

lemma pairing_symm (v w : V) : pairing P r D s v w = pairing P r D s w v := by
  rw [pairing_apply, pairing_apply]
  exact sum_congr rfl fun μ _ => by ring

/-- Definition 8.1: the pairing is positive semidefinite at the cutoff `N` if and only if
`π_λ(s) ≥ 0` for all `|λ| ≤ N`, that is, `s ∈ W_N(r, d)`. -/
theorem pairing_nonneg_iff : (∀ v, 0 ≤ pairing P r D s v v) ↔ s ∈ locus r D N := by
  constructor
  · intro h μ hμ
    have h1 := h (P ⟨μ, hμ⟩)
    rwa [pairing_basis_left, Module.Basis.repr_self, Finsupp.single_eq_same, one_mul] at h1
  · intro h v
    rw [pairing_apply]
    exact sum_nonneg fun μ _ => mul_nonneg (mul_self_nonneg _) (h μ.1 μ.2)

/-- The pairing is positive definite if and only if every pivot of degree at most `N` is
positive. -/
theorem pairing_pos_iff :
    (∀ v, v ≠ 0 → 0 < pairing P r D s v v) ↔
      ∀ μ : YoungDiagram, μ.card ≤ N → 0 < pivot r D μ s := by
  constructor
  · intro h μ hμ
    have h1 := h (P ⟨μ, hμ⟩) (P.ne_zero _)
    rwa [pairing_basis_left, Module.Basis.repr_self, Finsupp.single_eq_same, one_mul] at h1
  · intro h v hv
    obtain ⟨μ, hμ⟩ : ∃ μ, P.repr v μ ≠ 0 := by
      by_contra! h1
      exact hv (P.repr.map_eq_zero_iff.1 (Finsupp.ext h1))
    rw [pairing_apply]
    exact sum_pos' (fun ν _ => mul_nonneg (mul_self_nonneg _) (h ν.1 ν.2).le)
      ⟨μ, mem_univ _, mul_pos (mul_self_pos.2 hμ) (h μ.1 μ.2)⟩

lemma mem_ker_pairing (v : V) : v ∈ LinearMap.ker (pairing P r D s) ↔
    ∀ μ : Diag N, pivot r D μ.1 s ≠ 0 → P.repr v μ = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h μ hμ
    have h1 := LinearMap.congr_fun h (P μ)
    rw [pairing_symm, pairing_basis_left, LinearMap.zero_apply] at h1
    exact (mul_eq_zero.1 h1).resolve_right hμ
  · intro h
    refine LinearMap.ext fun w => ?_
    rw [pairing_apply, LinearMap.zero_apply]
    refine sum_eq_zero fun μ _ => ?_
    by_cases h1 : pivot r D μ.1 s = 0
    · rw [h1, mul_zero]
    · rw [h μ h1, zero_mul, zero_mul]

/-- Definition 8.1: the kernel of the pairing is the real span of the `P_λ` with
`π_λ(s) = 0`. -/
theorem ker_pairing : LinearMap.ker (pairing P r D s) =
    Submodule.span ℝ (P '' {μ | pivot r D μ.1 s = 0}) := by
  ext v
  rw [mem_ker_pairing, Module.Basis.mem_span_image]
  constructor
  · intro h μ hμ
    by_contra h1
    exact (Finsupp.mem_support_iff.1 hμ) (h μ h1)
  · intro h μ hμ
    by_contra h1
    exact hμ (h (Finsupp.mem_support_iff.2 h1))

/-- Eq. (59): the sign of a pivot is the product of the signs of `F_{λ,D}(rD)` and `F_{λ,D}(s)`. -/
theorem sign_pivot (hD : 0 < D) (r s : ℝ) (μ : YoungDiagram) : SignType.sign (pivot r D μ s) =
    SignType.sign (cellPoly D μ (r * D)) * SignType.sign (cellPoly D μ s) := by
  rw [pivot, div_eq_mul_inv, sign_mul, sign_mul, sign_pos (inv_pos.2 (pivot_den_pos hD μ)),
    mul_one]

/-! ### Proposition 8.2 -/

/-- The Gram matrix `G_N(r, s)` of the pairing in the basis `P_λ`. -/
noncomputable def gram (r D s : ℝ) : Matrix (Diag N) (Diag N) ℝ :=
  LinearMap.BilinForm.toMatrix P (pairing P r D s)

/-- Proposition 8.2: the Gram matrix is diagonal with entries `π_λ(s)`. -/
theorem gram_eq_diagonal : gram P r D s = Matrix.diagonal fun μ : Diag N => pivot r D μ.1 s := by
  ext μ ν
  rw [gram, LinearMap.BilinForm.toMatrix_apply, pairing_basis_left, Module.Basis.repr_self,
    Matrix.diagonal_apply]
  rcases eq_or_ne μ ν with rfl | h
  · simp
  · rw [ite_eq_right h, Finsupp.single_eq_of_ne h, zero_mul]

/-- The Gram matrix is positive semidefinite exactly for `s ∈ W_N(r, d)`. -/
theorem posSemidef_gram_iff : (gram P r D s).PosSemidef ↔ s ∈ locus r D N := by
  rw [gram_eq_diagonal, Matrix.posSemidef_diagonal_iff]
  exact ⟨fun h μ hμ => h ⟨μ, hμ⟩, fun h μ => h μ.1 μ.2⟩

open scoped Classical in
/-- The number `m_N(i, j)` of admitted diagrams containing a cell, eq. (60). -/
noncomputable def cellMult (N : ℕ) (c : ℕ × ℕ) : ℕ :=
  (univ.filter fun μ : Diag N => c ∈ μ.1).card

/-- The finite set of cells lying in some diagram of degree at most `N`. -/
noncomputable def allCells (N : ℕ) : Finset (ℕ × ℕ) :=
  univ.biUnion fun μ : Diag N => μ.1.cells

/-- The constant `C_{N,D} = ∏ 1/(D^{|λ|} H_λ(D))` of eq. (61). -/
noncomputable def gramConst (N : ℕ) (D : ℝ) : ℝ := ∏ μ : Diag N, 1 / (D ^ μ.1.card * hook D μ.1)

/-- Proposition 8.2: `C_{N,D} > 0`. -/
theorem gramConst_pos (hD : 0 < D) (N : ℕ) : 0 < gramConst N D :=
  prod_pos fun μ _ => one_div_pos.2 (pivot_den_pos hD μ.1)

lemma prod_cellPoly (N : ℕ) (D x : ℝ) : ∏ μ : Diag N, cellPoly D μ.1 x =
    ∏ c ∈ allCells N, (x - root D c) ^ cellMult N c := by
  classical
  simp only [cellPoly]
  rw [prod_comm' (t' := allCells N) (s' := fun c => univ.filter fun μ : Diag N => c ∈ μ.1)]
  · refine prod_congr rfl fun c _ => ?_
    rw [prod_const, cellMult]
  · intro μ c
    simp only [mem_univ, true_and, mem_filter, allCells, mem_biUnion]
    exact ⟨fun h => ⟨h, μ, h⟩, fun h => h.1⟩

/-- Proposition 8.2, eq. (61): the Gram determinant is
`C_{N,D} ∏ (rD - ξ_{ij})^{m_N(i,j)} (s - ξ_{ij})^{m_N(i,j)}`, over the cells lying in some diagram
of degree at most `N`. -/
theorem det_gram (r D s : ℝ) : (gram P r D s).det = gramConst N D *
    ∏ c ∈ allCells N, (r * D - root D c) ^ cellMult N c * (s - root D c) ^ cellMult N c := by
  rw [gram_eq_diagonal, Matrix.det_diagonal, prod_mul_distrib, ← prod_cellPoly, ← prod_cellPoly,
    gramConst, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun μ _ => by rw [pivot]; ring

/-! ### Proposition 8.3 -/

/-- The generalized Pochhammer symbol `(z)_{λ,θ}`, eq. (62). -/
def genPoch (θ : ℝ) (μ : YoungDiagram) (z : ℝ) : ℝ :=
  ∏ c ∈ μ.cells, (z + c.2 - c.1 * θ)

/-- The hook product `H(λ, θ)`, eq. (63). -/
def hookBO (θ : ℝ) (μ : YoungDiagram) : ℝ := ∏ c ∈ μ.cells, ((arm μ c : ℝ) + leg μ c * θ + 1)

/-- The hook product `H'(λ, θ)`, eq. (63). -/
def hookBO' (θ : ℝ) (μ : YoungDiagram) : ℝ := ∏ c ∈ μ.cells, ((arm μ c : ℝ) + leg μ c * θ + θ)

/-- The rising factorial `(t)_n = t(t+1)...(t+n-1)`. -/
noncomputable def rising (t : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval t

/-- The Jack z-measure weight `M^{(n)}_{z,z',θ}(λ)`, `n = |λ|`, `t = zz'/θ`, eq. (64). -/
noncomputable def zWeight (z z' θ : ℝ) (μ : YoungDiagram) : ℝ :=
  μ.card.factorial * genPoch θ μ z * genPoch θ μ z' /
    (rising (z * z' / θ) μ.card * hookBO θ μ * hookBO' θ μ)

/-- Proposition 8.3: `F_{λ,D}(x) = (x)_{λ,D}`. -/
theorem cellPoly_eq_genPoch (D : ℝ) (μ : YoungDiagram) (x : ℝ) :
    cellPoly D μ x = genPoch D μ x := prod_congr rfl fun c _ => by rw [root]; ring

/-- Proposition 8.3: `D^n H_λ(D) = H'(λ, D)`. -/
theorem pow_mul_hook (hD : 0 < D) (μ : YoungDiagram) : D ^ μ.card * hook D μ = hookBO' D μ := by
  rw [hook, YoungDiagram.card, ← prod_const, ← prod_mul_distrib, hookBO']
  exact prod_congr rfl fun c _ => by field_simp

/-- Proposition 8.3: both hook products are positive. -/
theorem hookBO_pos (hD : 0 < D) (μ : YoungDiagram) : 0 < hookBO D μ ∧ 0 < hookBO' D μ :=
  ⟨prod_pos fun _ _ => by positivity, prod_pos fun _ _ => by positivity⟩

/-- Proposition 8.3, the first equality of eq. (65). -/
theorem pivot_eq_genPoch (hD : 0 < D) (r s : ℝ) (μ : YoungDiagram) :
    pivot r D μ s = genPoch D μ (r * D) * genPoch D μ s / hookBO' D μ := by
  rw [pivot, pow_mul_hook hD, cellPoly_eq_genPoch, cellPoly_eq_genPoch]

/-- Proposition 8.3, the second equality of eq. (65), where `(rs)_n ≠ 0`. -/
theorem pivot_eq_zWeight (hD : 0 < D) (r s : ℝ) (μ : YoungDiagram)
    (h : rising (r * s) μ.card ≠ 0) : pivot r D μ s =
      rising (r * s) μ.card * hookBO D μ / μ.card.factorial * zWeight (r * D) s D μ := by
  obtain ⟨h1, h2⟩ := hookBO_pos hD μ
  have h3 : r * D * s / D = r * s := by field_simp
  have h4 : (μ.card.factorial : ℝ) ≠ 0 := by positivity
  rw [pivot_eq_genPoch hD, zWeight, h3]
  field_simp

/-- Proposition 8.3: in a fixed degree `n` the signs of the pivots and of the z-measure weights
differ by the factor `sign (rs)_n`, which does not depend on `λ`. -/
theorem sign_pivot_eq_zWeight (hD : 0 < D) (r s : ℝ) (μ : YoungDiagram)
    (h : rising (r * s) μ.card ≠ 0) : SignType.sign (pivot r D μ s) =
      SignType.sign (rising (r * s) μ.card) * SignType.sign (zWeight (r * D) s D μ) := by
  rw [pivot_eq_zWeight hD r s μ h, sign_mul, mul_div_assoc, sign_mul,
    sign_pos (div_pos (hookBO_pos hD μ).1 (by positivity : (0 : ℝ) < μ.card.factorial)), mul_one]

/-! ### Proposition 8.7 -/

/-- Proposition 8.7, eq. (75): `F_{λ,D}(jD) = 0` if and only if `λ` has more than `j` rows. The
number of rows `ℓ(λ)` is the length of the first column. -/
theorem collapse_iff (hD : 0 < D) (μ : YoungDiagram) (j : ℕ) :
    cellPoly D μ (j * D) = 0 ↔ j < μ.colLen 0 := by
  rw [cellPoly_eq_zero_iff, ← YoungDiagram.mem_iff_lt_colLen]
  constructor
  · rintro ⟨c, hc, h⟩
    refine mem_of_le hc (col_le_iff.2 ?_)
    have h1 := root_le_row D c
    rw [h] at h1
    exact_mod_cast le_of_mul_le_mul_right h1 hD
  · exact fun h => ⟨(j, 0), h, root_col D j⟩

/-- Proposition 8.7: a diagram with more than `j` rows has pivot zero at `s = jD`. -/
theorem collapse_null (hD : 0 < D) {j : ℕ} (h : j < μ.colLen 0) :
    pivot r D μ (j * D) = 0 := by
  rw [pivot, (collapse_iff hD μ j).2 h, mul_zero, zero_div]

/-- Proposition 8.7: if `rD ∉ Λ_D`, or if `r > 0` and `j ≤ ⌈r⌉`, the diagrams with pivot zero at
`s = jD` are exactly those with more than `j` rows. -/
theorem collapse_null_iff (hD : 0 < D) {j : ℕ}
    (h : r * D ∉ contentSet D ∨ (0 < r ∧ j ≤ ⌈r⌉₊)) :
    pivot r D μ (j * D) = 0 ↔ j < μ.colLen 0 := by
  refine ⟨fun h1 => ?_, collapse_null hD⟩
  rcases (pivot_eq_zero_iff_cellPoly hD).1 h1 with h2 | h2
  · obtain ⟨c, hc, h3⟩ := cellPoly_eq_zero_iff.1 h2
    rcases h with h | ⟨-, h⟩
    · exact (h ⟨c, h3⟩).elim
    · refine YoungDiagram.mem_iff_lt_colLen.1 (mem_of_le hc (col_le_iff.2 (h.trans ?_)))
      have h4 := root_le_row D c
      rw [h3] at h4
      exact Nat.ceil_le.2 (le_of_mul_le_mul_right h4 hD)
  · exact (collapse_iff hD μ j).1 h2

/-- Proposition 8.7: at `s = jD` the null space of the pairing contains the span of the `P_λ` with
more than `j` rows. -/
theorem collapse_span_le (hD : 0 < D) (j : ℕ) :
    Submodule.span ℝ (P '' {μ | j < μ.1.colLen 0}) ≤ LinearMap.ker (pairing P r D (j * D)) := by
  rw [ker_pairing]
  exact Submodule.span_mono (Set.image_mono fun μ hμ => collapse_null hD hμ)

/-- Proposition 8.7: the null space is equal to this span if `rD ∉ Λ_D`, and if `r > 0` and
`j ≤ ⌈r⌉`. -/
theorem collapse_ker (hD : 0 < D) {j : ℕ} (h : r * D ∉ contentSet D ∨ (0 < r ∧ j ≤ ⌈r⌉₊)) :
    LinearMap.ker (pairing P r D (j * D)) =
      Submodule.span ℝ (P '' {μ | j < μ.1.colLen 0}) := by
  rw [ker_pairing]
  congr 2
  ext μ
  exact collapse_null_iff hD h

/-- The classes of the `P_λ` with nonzero pivot form a basis of the quotient of the model by the
null space of the pairing. -/
theorem quotient_basis : ∃ B : Module.Basis {μ : Diag N // pivot r D μ.1 s ≠ 0} ℝ
      (V ⧸ LinearMap.ker (pairing P r D s)),
    ∀ μ, B μ = Submodule.Quotient.mk (P μ.1) := by
  classical
  set K := LinearMap.ker (pairing P r D s)
  have hli : LinearIndependent ℝ fun μ : {μ : Diag N // pivot r D μ.1 s ≠ 0} =>
      (Submodule.Quotient.mk (P μ.1) : V ⧸ K) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg μ
    have h1 : (∑ ν, g ν • P ν.1) ∈ K := by
      rw [← Submodule.Quotient.mk_eq_zero, ← hg]
      simp only [← Submodule.mkQ_apply, map_sum, map_smul]
    have h2 := (mem_ker_pairing P _).1 h1 μ.1 μ.2
    rw [map_sum, Finsupp.finsetSum_apply, sum_eq_single μ] at h2
    · simpa using h2
    · intro ν _ hν
      have : ν.1 ≠ μ.1 := fun h => hν (Subtype.ext h)
      simp [this]
    · simp
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range fun μ : {μ : Diag N // pivot r D μ.1 s ≠ 0} =>
      (Submodule.Quotient.mk (P μ.1) : V ⧸ K)) := by
    rintro x -
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective K x
    rw [← P.sum_repr v]
    simp only [← Submodule.mkQ_apply, map_sum, map_smul]
    refine Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ ?_
    by_cases h : pivot r D μ.1 s = 0
    · have : P μ ∈ K := by
        rw [show K = _ from ker_pairing P]
        exact Submodule.subset_span ⟨μ, h, rfl⟩
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).2 this]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨μ, h⟩, rfl⟩
  exact ⟨Module.Basis.mk hli hsp, fun μ => by rw [Module.Basis.mk_apply]⟩

/-- Proposition 8.7: in the cases of equality the quotient of the model by the null space has as a
basis the classes of the `P_λ` with at most `j` rows. -/
theorem collapse_quotient_basis (hD : 0 < D) {j : ℕ}
    (h : r * D ∉ contentSet D ∨ (0 < r ∧ j ≤ ⌈r⌉₊)) :
    ∃ B : Module.Basis {μ : Diag N // μ.1.colLen 0 ≤ j} ℝ
      (V ⧸ LinearMap.ker (pairing P r D (j * D))),
    ∀ μ, B μ = Submodule.Quotient.mk (P μ.1) := by
  obtain ⟨B, hB⟩ := quotient_basis P (r := r) (D := D) (s := j * D)
  let e : {μ : Diag N // pivot r D μ.1 (j * D) ≠ 0} ≃ {μ : Diag N // μ.1.colLen 0 ≤ j} :=
    Equiv.subtypeEquivRight fun μ => by rw [ne_eq, collapse_null_iff hD h, not_lt]
  exact ⟨B.reindex e, fun μ => by rw [Module.Basis.reindex_apply, hB]; rfl⟩

/-! ### Definition 8.6 -/

section Kernel

variable {X : Type*} {W : Submodule ℝ (X → ℝ)} (Q : Module.Basis (Diag N) ℝ W)

/-- The kernel `B_{N,r,s}(x, y) = ∑ P_λ(x) P_λ(y) / π_λ(s)` of Definition 8.6, for a model whose
elements are functions on a set `X`. The sum is over the `λ` with `π_λ(s) ≠ 0`; these are all
`|λ| ≤ N` under the hypothesis of the definition, and in general this is the kernel on the quotient
by the null space. -/
noncomputable def modelKernel (r D s : ℝ) (x y : X) : ℝ :=
  open scoped Classical in
  ∑ μ : Diag N with pivot r D μ.1 s ≠ 0, (Q μ : X → ℝ) x * (Q μ : X → ℝ) y / pivot r D μ.1 s

/-- Definition 8.6, eq. (74): if no pivot is zero, the kernel is `v(x)ᵀ G⁻¹ v(y)` with the vector
`v = (P_λ)`. -/
theorem modelKernel_eq_gram_inv (h : ∀ μ : Diag N, pivot r D μ.1 s ≠ 0) (x y : X) :
    modelKernel Q r D s x y =
      (fun μ => (Q μ : X → ℝ) x) ⬝ᵥ ((gram Q r D s)⁻¹.mulVec fun μ => (Q μ : X → ℝ) y) := by
  have h1 : (gram Q r D s)⁻¹ = Matrix.diagonal fun μ : Diag N => (pivot r D μ.1 s)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [gram_eq_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg _ (funext fun μ => mul_inv_cancel₀ (h μ))
  rw [h1, modelKernel, filter_true_of_mem fun μ _ => h μ, dotProduct]
  refine sum_congr rfl fun μ _ => ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- The kernel reproduces the values: for `f` in the span of the `P_λ` with nonzero pivot,
`⟨f, B(·, y)⟩ = f(y)`. If no pivot is zero this holds for the whole model. -/
theorem modelKernel_reproducing (y : X) : ∃ k : W,
    (∀ x, (k : X → ℝ) x = modelKernel Q r D s x y) ∧
    ∀ f ∈ Submodule.span ℝ (Q '' {μ | pivot r D μ.1 s ≠ 0}),
      pairing Q r D s f k = (f : X → ℝ) y := by
  refine ⟨open scoped Classical in
    ∑ μ : Diag N with pivot r D μ.1 s ≠ 0, ((Q μ : X → ℝ) y / pivot r D μ.1 s) • Q μ,
    fun x => ?_, fun f hf => ?_⟩
  · simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      modelKernel]
    exact sum_congr rfl fun μ _ => by ring
  · induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨μ, hμ, rfl⟩ := hf
      rw [pairing_basis_left, map_sum, Finsupp.finsetSum_apply, sum_eq_single μ]
      · simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]
        exact div_mul_cancel₀ _ hμ
      · intro ν _ hν
        simp [hν]
      · intro h
        exact (h (mem_filter.2 ⟨mem_univ _, hμ⟩)).elim
    | zero => simp
    | add f g _ _ hf hg => rw [map_add, LinearMap.add_apply, hf, hg]; rfl
    | smul a f _ hf => rw [map_smul, LinearMap.smul_apply, hf]; rfl

/-- Proposition 8.7, last clause: at `s = jD`, in the cases of equality, the kernel is the sum over
the `λ` with at most `j` rows. That the `P_λ` with at most `j` rows are the Jack polynomials in `j`
variables is not part of the statement. -/
theorem collapse_kernel (hD : 0 < D) {j : ℕ} (h : r * D ∉ contentSet D ∨ (0 < r ∧ j ≤ ⌈r⌉₊))
    (x y : X) : modelKernel Q r D (j * D) x y = ∑ μ : Diag N with μ.1.colLen 0 ≤ j,
      (Q μ : X → ℝ) x * (Q μ : X → ℝ) y / pivot r D μ.1 (j * D) := by
  refine sum_congr (filter_congr fun μ _ => ?_) fun _ _ => rfl
  rw [ne_eq, collapse_null_iff hD h, not_lt]

end Kernel

/-! ### Corollary 12.1 -/

/-- Corollary 12.1 (iii): the pairing is positive semidefinite at `s = rD` at every cutoff, for
every real `r`. -/
theorem balanced_semidefinite (hD : 0 < D) (r : ℝ) (v : V) : 0 ≤ pairing P r D (r * D) v v :=
  (pairing_nonneg_iff P).2 (locusInf_subset r D N (balanced_mem hD r)) v

lemma balanced_pos (hD : 0 < D) (h : rankPoly D μ r ≠ 0) : 0 < pivot r D μ (r * D) := by
  refine lt_of_le_of_ne (balanced_mem hD r μ) (Ne.symm ?_)
  rw [ne_eq, pivot_eq_zero_iff_cellPoly hD, or_self, ← rankPoly_eq_zero_iff_cellPoly hD]
  exact h

/-- Corollary 12.1: if `rD ∉ Λ_D`, the pairing is positive definite at `s = rD` at every
cutoff. -/
theorem balanced_definite (hD : 0 < D) (h : r * D ∉ contentSet D) {v : V} (hv : v ≠ 0) :
    0 < pairing P r D (r * D) v v := by
  refine (pairing_pos_iff P).2 (fun μ _ => balanced_pos hD fun h1 => h ?_) v hv
  obtain ⟨c, -, hc⟩ := cellPoly_eq_zero_iff.1 ((rankPoly_eq_zero_iff_cellPoly hD).1 h1)
  exact ⟨c, hc⟩

/-- Corollary 12.1: if `rD ∈ Λ_D` with least cell `c₀`, a pivot is zero at `s = rD` if and only if
`λ` contains the rectangle with corner `c₀`, and positive otherwise. So the null space of the
pairing at `s = rD` is spanned by the principal rank-null ideal of Proposition 9.6, which appears
from the degree of this rectangle onward. -/
theorem balanced_null (hD : 0 < D) (hc : IsLeast {c | root D c = r * D} c₀) :
    (∀ μ, pivot r D μ (r * D) = 0 ↔ rect c₀ ≤ μ) ∧
      (∀ μ, ¬ rect c₀ ≤ μ → 0 < pivot r D μ (r * D)) ∧
      LinearMap.ker (pairing P r D (r * D)) = Submodule.span ℝ (P '' {μ | rect c₀ ≤ μ.1}) ∧
      (LinearMap.ker (pairing P r D (r * D)) ≠ ⊥ ↔ area c₀ ≤ N) := by
  have h1 : ∀ μ, rankPoly D μ r = 0 ↔ rect c₀ ≤ μ := fun μ => by
    exact (rankNull_principal hD hc).2
  have h2 : ∀ μ, pivot r D μ (r * D) = 0 ↔ rect c₀ ≤ μ := fun μ => by
    rw [← h1, pivot_eq_zero_iff_cellPoly hD, or_self, ← rankPoly_eq_zero_iff_cellPoly hD]
  have h3 : LinearMap.ker (pairing P r D (r * D)) =
      Submodule.span ℝ (P '' {μ | rect c₀ ≤ μ.1}) := by
    rw [ker_pairing]
    congr 2
    ext μ
    exact h2 μ.1
  refine ⟨h2, fun μ h => balanced_pos hD fun h4 => h ((h1 μ).1 h4), h3, ?_⟩
  constructor
  · intro h
    by_contra! h4
    refine h (h3.trans ?_)
    have : {μ : Diag N | rect c₀ ≤ μ.1} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun μ hμ => ?_
      have := (card_mono hμ).trans μ.2
      rw [card_rect] at this
      omega
    rw [this, Set.image_empty, Submodule.span_empty]
  · intro h h4
    have h5 : P ⟨rect c₀, by rwa [card_rect]⟩ ∈ LinearMap.ker (pairing P r D (r * D)) := by
      rw [h3]
      exact Submodule.subset_span ⟨_, le_refl (rect c₀), rfl⟩
    rw [h4, Submodule.mem_bot] at h5
    exact P.ne_zero _ h5

/-! ### The one-box pivot -/

/-- The pivot of the one-box partition is `rs`. So a point of `W_∞(r, d)` other than `0` has the
sign of `r`, as used in Section 12.3. -/
theorem pivot_one_box (hD : 0 < D) (r s : ℝ) : pivot r D (rect (0, 0)) s = r * s := by
  have h0 : (rect (0, 0)).cells = {(0, 0)} := by
    ext x
    rw [YoungDiagram.mem_cells, mem_rect, mem_singleton]
    exact ⟨fun h => le_antisymm h ⟨Nat.zero_le _, Nat.zero_le _⟩, fun h => h.le⟩
  have h1 : arm (rect (0, 0)) (0, 0) = 0 := by
    rw [arm, Nat.sub_eq_zero_iff_le]
    by_contra! h
    have := mem_rect.1 (YoungDiagram.mem_iff_lt_rowLen.2 h)
    exact absurd this.2 (by simp)
  have h2 : leg (rect (0, 0)) (0, 0) = 0 := by
    rw [leg, Nat.sub_eq_zero_iff_le]
    by_contra! h
    have := mem_rect.1 (YoungDiagram.mem_iff_lt_colLen.2 h)
    exact absurd this.1 (by simp)
  rw [pivot, cellPoly, cellPoly, hook, YoungDiagram.card, h0]
  simp only [prod_singleton, card_singleton, h1, h2, root_zero]
  field_simp
  simp only [CharP.cast_eq_zero, sub_zero]
  ring

/-- For `r ≠ 0` every nonzero point `s` of `W_∞(r, d)` satisfies `rs > 0`. -/
theorem mul_pos_of_mem_locusInf (hD : 0 < D) (hr : r ≠ 0) (hs : s ∈ locusInf r D) (h : s ≠ 0) :
    0 < r * s :=
  lt_of_le_of_ne (pivot_one_box hD r s ▸ hs (rect (0, 0))) (mul_ne_zero hr h).symm

/-- Theorem 12.3, the last sentence: if `rs = 0`, then `π_λ(s)` is `1` for the empty partition and
`0` for every other partition. These are the moments `E[ρ^{|λ|} P_λ(ω)]` for `ρ = 0`. -/
theorem pivot_of_mul_eq_zero (h : r * s = 0) (μ : YoungDiagram) [Decidable (μ = ⊥)] :
    pivot r D μ s = if μ = ⊥ then 1 else 0 := by
  split_ifs with h1
  · rw [h1, pivot_bot]
  · rcases mul_eq_zero.1 h with rfl | rfl
    · exact pivot_rank_zero h1 s
    · rw [pivot, cellPoly_zero h1, mul_zero, zero_div]

end GindikinRank
