/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3: the Jack polynomials in exactly
`ℓ(μ)` variables.

In `ℓ = ℓ(μ)` variables `P_μ = x_1 ⋯ x_ℓ P_{μ⁻}`, where `μ⁻` is the diagram `μ` without its first
column (`toVars_jackFun_eq`). Both sides are joint eigenvectors of the operators `∑_o q(Y_o)`, `q` a
polynomial. The formula for `G_μ` shows that `P_μ` is the only Jack polynomial with the eigenvalues
of the right-hand side (`eq_of_eigB`). The file also has the linear independence of the Jack
polynomials of length at most `n` in `n` variables, which the paper uses in the proof of
Theorem 12.2.
-/
import JackFunctions.Spectrum

namespace JackFunctions

open Finset MvPolynomial GindikinRank

variable {α : ℝ} {μ ν : YoungDiagram} {n i : ℕ}

/-! ### The operators `∑_o q(Y_o)` -/

lemma toVars_iota (n : ℕ) (F : Polynomial SymF) :
    toVars n (iota F) = ∑ o : Fin n, X o * mark o F := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => simp only [map_add, hF, hG, mul_add, sum_add_distrib]
  | monomial k f =>
    rw [iota_monomial, map_mul, toVars_X, psum, sum_mul]
    exact sum_congr rfl fun o _ => by rw [mark_monomial]; ring

/-- `∑_o F(x_o) = n [w^0] F + [w^0] L F`. -/
lemma sum_mark (α : ℝ) (n : ℕ) (F : Polynomial SymF) : ∑ o : Fin n, mark o F =
    toVars n ((n : ℝ) • F.coeff 0 + (lax α F).coeff 0) := by
  obtain ⟨g, G, rfl⟩ := exists_eq_C_add F
  rw [map_add (lax α), Polynomial.coeff_add, Polynomial.coeff_add, coeff_zero_lax_C,
    coeff_zero_lax_w_mul, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_zero, add_zero, zero_add,
    map_add, toVars_iota, map_smul]
  simp only [map_add, map_mul, mark_C, mark_X, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin]
  rw [Nat.cast_smul_eq_nsmul]

/-- The eigenvalue of `∑_o q(Y_o)` in `n` variables on `P_μ`. -/
noncomputable def eigB (α : ℝ) (n : ℕ) (μ : YoungDiagram) (q : Polynomial ℝ) : ℝ :=
  ∑ i ∈ range (μ.colLen 0 + 1), weight α μ i * ((n + yc α μ i) * q.eval (yc α μ i))

lemma sum_aeval_cher (hα : 0 < α) (n : ℕ) (μ : YoungDiagram) (q : Polynomial ℝ) :
    ∑ o : Fin n, Polynomial.aeval (cher α o) q (toVars n (jackFun α μ)) =
      eigB α n μ q • toVars n (jackFun α μ) := by
  have h1 : ∀ o : Fin n, Polynomial.aeval (cher α o) q (toVars n (jackFun α μ)) =
      mark o (Polynomial.aeval (lax α) q (Polynomial.C (jackFun α μ))) := fun o => by
    rw [mark_aeval, mark_C]
  have h2 : (lax α (Polynomial.aeval (lax α) q (Polynomial.C (jackFun α μ)))).coeff 0 =
      ham α (Polynomial.X * q) (jackFun α μ) := by
    rw [ham_apply, map_mul, Polynomial.aeval_X, Module.End.mul_apply]
  rw [sum_congr rfl fun o _ => h1 o, sum_mark α, h2, ← ham_apply, ham_jackFun_eq hα,
    ham_jackFun_eq hα, smul_smul, ← add_smul, map_smul, eigB, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_X]
  ring

/-- The product `x_1 ⋯ x_n`. -/
noncomputable def prodX (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  monomial (Finsupp.equivFunOnFinite.symm fun _ => 1) 1

lemma isSymmetric_prodX (n : ℕ) : (prodX n).IsSymmetric := fun π => by
  rw [prodX, rename_monomial]
  congr 2
  ext j
  obtain ⟨j, rfl⟩ := π.surjective j
  rw [Finsupp.mapDomain_apply_of_injective π.injective]; rfl

lemma cher_prodX_mul (α : ℝ) (o : Fin n) (F : MvPolynomial (Fin n) ℝ) :
    cher α o (prodX n * F) =
      prodX n * Polynomial.aeval (cher α o) (Polynomial.X + Polynomial.C α) F := by
  have h1 : X o * pderiv o (prodX n) = prodX n := by
    rw [prodX, X_mul_pderiv_monomial]; simp
  rw [cher_mul α o (isSymmetric_prodX n), h1, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
    LinearMap.add_apply, Module.algebraMap_end_apply, mul_add, mul_smul_comm]

lemma aeval_cher_prodX_mul (α : ℝ) (o : Fin n) (q : Polynomial ℝ) (F : MvPolynomial (Fin n) ℝ) :
    Polynomial.aeval (cher α o) q (prodX n * F) =
      prodX n * Polynomial.aeval (cher α o) (q.comp (Polynomial.X + Polynomial.C α)) F := by
  rw [Polynomial.aeval_comp]
  induction q using Polynomial.induction_on' generalizing F with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, mul_add]
  | monomial m a =>
    simp only [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    rw [mul_smul_comm]
    congr 1
    induction m generalizing F with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ, Module.End.mul_apply, cher_prodX_mul, ih, pow_succ, Module.End.mul_apply]

/-! ### The Jack polynomials in `n` variables -/

lemma under_of_mCoeff_jackFun (hα : 0 < α) (h : mCoeff ν (jackFun α μ) ≠ 0) :
    Under (dtail ν) (dtail μ) :=
  C_mem_suppW.1 (C_jackFun_mem hα μ) ν h

lemma colLen_le_of_under (h : Under (dtail ν) (dtail μ)) : μ.colLen 0 ≤ ν.colLen 0 := by
  have h1 : ∀ κ : YoungDiagram, dtail κ 0 = dtail κ 1 + κ.colLen 0 := fun κ => by
    rw [← tail_expo (le_refl (κ.colLen 0)), tail, tail]
    have h2 : ∀ i : Fin (κ.colLen 0), expo _ κ i - 0 = (expo _ κ i - 1) + 1 := fun i => by
      have := expo_pos i
      change κ.rowLen i - 0 = (κ.rowLen i - 1) + 1
      omega
    rw [sum_congr rfl fun i _ => h2 i, sum_add_distrib]
    simp
  have h2 := h.1
  have h3 : (dtail ν 1 : ℕ) ≤ dtail μ 1 := h.2 1
  rw [h1, h1 μ] at h2
  omega

lemma toVars_jackFun_eq_zero (hα : 0 < α) (h : n < μ.colLen 0) : toVars n (jackFun α μ) = 0 := by
  ext a
  rw [coeff_zero']
  obtain ⟨κ, hκ⟩ := exists_dtail a
  rw [coeff_toVars _ hκ]
  by_contra h1
  have h2 := colLen_le_of_under (under_of_mCoeff_jackFun hα h1)
  have h3 := (tail_eq_dtail_iff.1 hκ).1
  omega

/-- The Jack polynomials of the diagrams with at most `n` rows are linearly independent. -/
lemma toVars_jackFun_indep (hα : 0 < α) {S : Finset YoungDiagram} (hS : ∀ ν ∈ S, ν.colLen 0 ≤ n)
    {b : YoungDiagram → ℝ} (h : ∑ ν ∈ S, b ν • toVars n (jackFun α ν) = 0) :
    ∀ ν ∈ S, b ν = 0 := by
  classical
  by_contra h1
  push Not at h1
  obtain ⟨κ, hκ, hbκ⟩ := h1
  obtain ⟨ν, hν, hmax⟩ := exists_max_image (S.filter fun ν => b ν ≠ 0) level
    ⟨κ, mem_filter.2 ⟨hκ, hbκ⟩⟩
  obtain ⟨h2, h3⟩ := mem_filter.1 hν
  have h4 := congrArg (fun F => F.coeff (expF n ν)) h
  simp only [coeff_sum, coeff_smul, coeff_zero'] at h4
  rw [sum_eq_single_of_mem ν h2 fun κ hκ hne => ?_, coeff_toVars _ (tail_expo (hS ν h2)),
    mCoeff_jackFun_self hα, smul_eq_mul, mul_one] at h4
  · exact h3 h4
  · rw [coeff_toVars _ (tail_expo (hS ν h2)), smul_eq_mul, mul_eq_zero, or_iff_not_imp_left]
    intro h5
    by_contra h6
    have h7 : level ν < level κ := level_lt ⟨under_of_mCoeff_jackFun hα h6, fun h8 =>
      hne (dtail_injective h8).symm⟩
    exact absurd (hmax κ (mem_filter.2 ⟨hκ, h5⟩)) (not_le.2 h7)

/-- Every symmetric function is a finite combination of Jack symmetric functions; in `n` variables
the diagrams with at most `n` rows suffice. -/
lemma exists_eq_sum_jackFun (hα : 0 < α) (n : ℕ) (f : SymF) : ∃ (S : Finset YoungDiagram)
    (b : YoungDiagram → ℝ), (∀ ν ∈ S, ν.colLen 0 ≤ n) ∧
      toVars n f = ∑ ν ∈ S, b ν • toVars n (jackFun α ν) := by
  classical
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (span_jackFun hα ▸ Submodule.mem_top : f ∈ Submodule.span ℝ (Set.range (jackFun α)))
  refine ⟨c.support.filter fun ν => ν.colLen 0 ≤ n, c, fun ν hν => (mem_filter.1 hν).2, ?_⟩
  rw [Finsupp.sum, map_sum, sum_filter]
  refine sum_congr rfl fun ν _ => ?_
  rw [map_smul]
  split_ifs with h
  · rfl
  · rw [toVars_jackFun_eq_zero hα (not_le.1 h), smul_zero]

/-- The product `x_1 ⋯ x_n` comes from `Λ`. -/
lemma exists_toVars_eq_prodX (n : ℕ) : ∃ e, toVars n e = prodX n := by
  classical
  obtain ⟨κ, hκ⟩ := exists_dtail fun _ : Fin n => 1
  refine ⟨mFun κ, ?_⟩
  obtain ⟨-, π, h1⟩ := tail_eq_dtail_iff.1 hκ
  have h2 : ∀ j, expo n κ j = 1 := fun j => by
    obtain ⟨j, rfl⟩ := π.surjective j
    exact (congrFun h1 j).symm
  ext a
  obtain ⟨ν, hν⟩ := exists_dtail a
  rw [coeff_toVars _ hν, mCoeff_mFun, prodX, coeff_monomial]
  refine if_congr ⟨fun h3 => ?_, fun h3 => ?_⟩ rfl rfl
  · subst h3
    obtain ⟨-, π', h4⟩ := tail_eq_dtail_iff.1 hν
    ext j
    exact ((congrFun h4 j).trans (h2 _)).symm
  · refine dtail_injective ?_
    rw [← hν, ← hκ, ← h3]; rfl

/-! ### Removing the first column -/

/-- The diagram `μ` without its first column. -/
noncomputable def stripCol (μ : YoungDiagram) : YoungDiagram where
  cells := μ.cells.preimage (fun c => (c.1, c.2 + 1)) (Function.Injective.injOn fun a b h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (Nat.add_right_cancel h2))
  isLowerSet := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hcd hab
    obtain ⟨h1, h2⟩ : c ≤ a ∧ d ≤ b := hcd
    rw [mem_coe, mem_preimage, YoungDiagram.mem_cells] at hab ⊢
    exact μ.up_left_mem h1 (Nat.succ_le_succ h2) hab

lemma mem_stripCol {c : ℕ × ℕ} : c ∈ stripCol μ ↔ (c.1, c.2 + 1) ∈ μ := by
  rw [← YoungDiagram.mem_cells, stripCol, mem_preimage, YoungDiagram.mem_cells]

lemma rowLen_stripCol (μ : YoungDiagram) (i : ℕ) :
    (stripCol μ).rowLen i = μ.rowLen i - 1 := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_stripCol, YoungDiagram.mem_iff_lt_rowLen]
  exact Nat.lt_sub_iff_add_lt.symm

lemma colLen_stripCol (μ : YoungDiagram) (j : ℕ) :
    (stripCol μ).colLen j = μ.colLen (j + 1) := by
  refine eq_of_forall_lt_iff fun i => ?_
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_stripCol, YoungDiagram.mem_iff_lt_colLen]

lemma colLen_stripCol_le (μ : YoungDiagram) : (stripCol μ).colLen 0 ≤ μ.colLen 0 := by
  rw [colLen_stripCol]; exact μ.colLen_anti _ _ (Nat.zero_le _)

lemma rowLen_pos (h : i < μ.colLen 0) : 0 < μ.rowLen i :=
  YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 h)

lemma yc_stripCol (h : i < μ.colLen 0) : yc α (stripCol μ) i + α = yc α μ i := by
  rw [yc, yc, rowLen_stripCol, Nat.cast_sub (rowLen_pos h)]; push_cast; ring

/-- `(n + z) G_μ(z) - 1 = ∑_i c_i (n + y_i) / (z - y_i)`. -/
lemma sum_weight_div (hα : 0 < α) (n : ℕ) {z : ℝ} (hz : z ∉ poles α μ (μ.colLen 0)) :
    ∑ i ∈ range (μ.colLen 0 + 1), weight α μ i * ((n + yc α μ i) * (z - yc α μ i)⁻¹) =
      (z + n) * genG α μ z - 1 := by
  rw [← sum_weight hα μ, genG, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h := ne_of_notMem_poles hz (Nat.lt_succ_iff.1 (mem_range.1 hi))
  field_simp
  ring

/-- The eigenvalues of the operators `∑_o q(Y_o)` on `x_1 ⋯ x_ℓ P_{μ⁻}` are those of `P_μ` and of no
other diagram. -/
lemma eq_of_eigB (hα : 0 < α) (h : ∀ q, eigB α (μ.colLen 0) ν q =
    eigB α (μ.colLen 0) (stripCol μ) (q.comp (Polynomial.X + Polynomial.C α))) : ν = μ := by
  classical
  set n := μ.colLen 0 with hn
  set κ := stripCol μ with hκ
  have hκn : κ.colLen 0 ≤ n := colLen_stripCol_le μ
  -- the points where the two sides are evaluated
  set S := poles α ν (ν.colLen 0) ∪ (poles α κ (κ.colLen 0)).image (· + α)
  refine eq_of_genG hα (S ∪ (poles α μ n ∪ ((poles α κ n).image (· + α) ∪ {-(n : ℝ)})))
    fun z hz => ?_
  simp only [notMem_union, notMem_singleton] at hz
  obtain ⟨hz0, hz3, hz4, hz5⟩ := hz
  obtain ⟨hz1, hz2⟩ := notMem_union.1 hz0
  have h1 := h (Lagrange.interpolate S id fun x => (z - x)⁻¹)
  have h2 : ∀ x ∈ S, (Lagrange.interpolate S id fun x => (z - x)⁻¹).eval x = (z - x)⁻¹ :=
    fun x hx => Lagrange.eval_interpolate_at_node _ Function.injective_id.injOn hx
  have h3 : eigB α n ν (Lagrange.interpolate S id fun x => (z - x)⁻¹) =
      (z + n) * genG α ν z - 1 := by
    rw [← sum_weight_div hα n hz1, eigB]
    exact sum_congr rfl fun i hi => by rw [h2 _ (mem_union_left _ (mem_image_of_mem _ hi))]
  have hz6 : ∀ m, z ∉ (poles α κ m).image (· + α) → z - α ∉ poles α κ m := fun m h4 h5 =>
    h4 (mem_image.2 ⟨_, h5, sub_add_cancel z α⟩)
  have h4 : eigB α n κ ((Lagrange.interpolate S id fun x => (z - x)⁻¹).comp
      (Polynomial.X + Polynomial.C α)) = (z - α + n) * genG α κ (z - α) - 1 := by
    rw [← sum_weight_div hα n (hz6 _ hz2), eigB]
    refine sum_congr rfl fun i hi => ?_
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      h2 _ (mem_union_right _ (mem_image_of_mem (· + α) (mem_image_of_mem _ hi)))]
    congr 3
    ring
  have h5 : z + n ≠ 0 := fun h5 => hz5 (by linarith)
  have h6 : z - α + n ≠ 0 := by
    have := ne_of_notMem_poles (hz6 n hz4) le_rfl
    rwa [yc_of_le hκn, sub_neg_eq_add] at this
  rw [h3, h4, sub_left_inj, genG_eq_of_le hα hκn (hz6 n hz4), mul_div_cancel₀ _ h6] at h1
  rw [genG_eq_of_le hα le_rfl hz3, eq_div_iff h5, mul_comm, h1]
  refine prod_congr rfl fun j hj => ?_
  rw [← yc_stripCol (mem_range.1 hj)]
  congr 1 <;> ring

/-- In exactly `ℓ = ℓ(μ)` variables `P_μ = x_1 ⋯ x_ℓ P_{μ⁻}`, where `μ⁻` is `μ` without its first
column. -/
theorem toVars_jackFun_eq (hα : 0 < α) (μ : YoungDiagram) :
    toVars (μ.colLen 0) (jackFun α μ) =
      prodX (μ.colLen 0) * toVars (μ.colLen 0) (jackFun α (stripCol μ)) := by
  classical
  set n := μ.colLen 0 with hn
  obtain ⟨e, he⟩ := exists_toVars_eq_prodX n
  obtain ⟨S, b, hS, h1⟩ := exists_eq_sum_jackFun hα n (e * jackFun α (stripCol μ))
  rw [map_mul, he] at h1
  -- only the diagram `μ` occurs in the expansion
  have h2 : ∀ ν ∈ S, ν ≠ μ → b ν = 0 := fun ν hν hne => by
    by_contra h3
    refine hne (eq_of_eigB hα fun q => ?_)
    set β := eigB α n (stripCol μ) (q.comp (Polynomial.X + Polynomial.C α))
    have h4 : ∑ o : Fin n, Polynomial.aeval (cher α o) q
        (prodX n * toVars n (jackFun α (stripCol μ))) =
          β • (prodX n * toVars n (jackFun α (stripCol μ))) := by
      rw [sum_congr rfl fun o _ => aeval_cher_prodX_mul α o q _, ← mul_sum, sum_aeval_cher hα,
        mul_smul_comm]
    have h5 : ∑ ν ∈ S, (b ν * (eigB α n ν q - β)) • toVars n (jackFun α ν) = 0 := by
      rw [h1] at h4
      simp only [map_sum, map_smul] at h4
      rw [sum_comm, smul_sum] at h4
      rw [← sub_eq_zero, ← sum_sub_distrib] at h4
      rw [← h4]
      refine sum_congr rfl fun ν _ => ?_
      rw [← smul_sum, sum_aeval_cher hα, smul_smul, smul_smul, ← sub_smul]
      congr 1
      ring
    exact sub_eq_zero.1 ((mul_eq_zero.1 (toVars_jackFun_indep hα hS h5 ν hν)).resolve_left h3)
  have h3 : ∃ c : ℝ, prodX n * toVars n (jackFun α (stripCol μ)) =
      c • toVars n (jackFun α μ) := by
    by_cases h4 : μ ∈ S
    · exact ⟨b μ, by rw [h1, sum_eq_single_of_mem μ h4 fun ν hν hne => by
        rw [h2 ν hν hne, zero_smul]]⟩
    · exact ⟨0, by rw [h1, zero_smul, sum_eq_zero fun ν hν => by
        rw [h2 ν hν fun h5 => h4 (h5 ▸ hν), zero_smul]]⟩
  -- the leading coefficients are both `1`
  obtain ⟨c, hc⟩ := h3
  have h4 := congrArg (fun F => F.coeff (expF n μ)) hc
  have h5 : expF n μ = Finsupp.equivFunOnFinite.symm (fun _ => 1) + expF n (stripCol μ) := by
    ext j
    have := rowLen_pos (μ := μ) j.2
    simp only [Finsupp.add_apply, coe_expF, expo, rowLen_stripCol]
    change _ = 1 + _
    omega
  simp only [coeff_smul] at h4
  rw [coeff_toVars _ (tail_expo hn.ge), mCoeff_jackFun_self hα, h5, prodX, coeff_monomial_mul,
    coeff_toVars _ (tail_expo (colLen_stripCol_le μ)), mCoeff_jackFun_self hα, one_mul,
    smul_eq_mul, mul_one] at h4
  rw [hc, ← h4, one_smul]

end JackFunctions
