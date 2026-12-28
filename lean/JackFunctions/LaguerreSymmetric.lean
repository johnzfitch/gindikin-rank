/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3, before and in Corollary 12.4: the
Laguerre symmetric functions with Jack parameter.

`lagFun D r s λ` is the function `L_λ` of the paper, with the sum over `μ ⊆ λ` and the coefficients
as they are printed there. The file proves `L_λ = e^{-Δ} P_λ` (`lagFun_eq`), `E P_λ = π_λ(s)`
(`lagE_jackFun`) and the orthogonality `E[L_λ L_μ] = δ_{λμ} H(λ, D) π_λ(s)` (`lagE_lagFun_mul`) for
the functional `E f = [e^Δ f]_0`. They hold for all real `r` and `s`.
-/
import JackFunctions.JackNorm
import JackFunctions.LaguerreOrthogonality

namespace JackFunctions

open Finset MvPolynomial GindikinRank

variable {D r s : ℝ} {μ ν κ l : YoungDiagram}

/-! ### The functional on the Jack functions -/

/-- The value of `f` when every `p_k` is replaced by one variable. -/
lemma coeff_aeval_X {n : ℕ} {f : SymF} (hf : f ∈ symDeg n) :
    (aeval (fun _ : ℕ => (Polynomial.X : Polynomial ℝ)) f).coeff n =
      f.coeff (Finsupp.single 0 n) := by
  classical
  conv_lhs => rw [f.as_sum, map_sum, Polynomial.finsetSum_coeff]
  have h1 : ∀ a ∈ f.support, (aeval (fun _ : ℕ => (Polynomial.X : Polynomial ℝ))
      (monomial a (f.coeff a))).coeff n = if a = Finsupp.single 0 n then f.coeff a else 0 := by
    intro a ha
    have h2 : Finsupp.weight (fun k : ℕ => k + 1) a = n := hf (mem_support_iff.1 ha)
    rw [aeval_monomial, Finsupp.prod, prod_pow_eq_pow_sum, Polynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finsupp.weight_apply, Finsupp.sum] at h2
    by_cases h3 : a = Finsupp.single 0 n
    · rw [ite_eq_left h3, ite_eq_left]
      rw [h3]
      by_cases h4 : n = 0
      · simp [h4]
      · simp [Finsupp.support_single, h4]
    · rw [ite_eq_right h3, ite_eq_right]
      intro h4
      apply h3
      have h5 : ∑ i ∈ a.support, a i * i = 0 := by
        have h6 : ∑ i ∈ a.support, a i * i + ∑ i ∈ a.support, a i = n := by
          rw [← sum_add_distrib, ← h2]
          exact sum_congr rfl fun i _ => by rw [smul_eq_mul]; ring
        omega
      rw [sum_eq_zero_iff] at h5
      have h7 : ∀ i, i ≠ 0 → a i = 0 := fun i hi => by
        by_contra h8
        exact hi ((mul_eq_zero.1 (h5 i (Finsupp.mem_support_iff.2 h8))).resolve_left h8)
      have h8 : a = Finsupp.single 0 (a 0) := by
        ext i
        by_cases hi : i = 0
        · subst hi; simp
        · rw [h7 i hi, Finsupp.single_eq_of_ne hi]
      rw [h8, h4]
      congr 1
      by_cases h9 : a 0 = 0
      · have h10 : a = 0 := by rw [h8, h9, Finsupp.single_zero]
        simp [h10]
      · rw [h8]; simp [Finsupp.support_single, h9]
  rw [sum_congr rfl h1, sum_ite_eq']
  split_ifs with h2
  · rfl
  · exact (notMem_support_iff.1 h2).symm

/-- The coefficient of `p_1^n` in `P_μ` is `1/H_μ(D)`. -/
lemma coeff_jackFun_single (hD : 0 < D) (μ : YoungDiagram) :
    (jackFun (1 / D) μ).coeff (Finsupp.single 0 μ.card) = 1 / hook D μ := by
  rw [← coeff_aeval_X (jackFun_mem (one_div_pos.2 hD) μ)]
  have h1 : aeval (fun _ : ℕ => (Polynomial.X : Polynomial ℝ)) (jackFun (1 / D) μ) =
      Polynomial.C (1 / hook D μ) *
        ∏ c ∈ μ.cells, (Polynomial.X + Polynomial.C (1 / D * c.2 - c.1 : ℝ)) := by
    refine Polynomial.funext fun r => ?_
    have h2 : (aeval (fun _ : ℕ => (Polynomial.X : Polynomial ℝ)) (jackFun (1 / D) μ)).eval r =
        evalC r (jackFun (1 / D) μ) := by
      have h3 : (Polynomial.aeval r).comp
          (aeval (R := ℝ) (fun _ : ℕ => (Polynomial.X : Polynomial ℝ))) = evalC r :=
        MvPolynomial.algHom_ext fun k => by simp [evalC]
      exact DFunLike.congr_fun h3 _
    rw [h2, evalC_jackFun hD, contentProd, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, div_eq_mul_one_div, mul_comm]
    congr 1
    exact prod_congr rfl fun c _ => by simp; ring
  have h2 := Polynomial.monic_prod_of_monic μ.cells
    (fun c => (Polynomial.X + Polynomial.C (1 / D * c.2 - c.1 : ℝ)))
    fun c _ => Polynomial.monic_X_add_C _
  have h3 : (∏ c ∈ μ.cells,
      (Polynomial.X + Polynomial.C (1 / D * c.2 - c.1 : ℝ))).natDegree = μ.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun c _ => Polynomial.monic_X_add_C _]
    simp only [Polynomial.natDegree_X_add_C, sum_const, smul_eq_mul, mul_one, YoungDiagram.card]
  rw [h1, Polynomial.coeff_C_mul, ← h3, h2.coeff_natDegree, mul_one]

lemma pivForm_lowPow (hD : 0 < D) (r s : ℝ) (n : ℕ) (g f : SymF) :
    pivForm hD r s g (lowPow D r s n f) =
      (n.factorial : ℝ)⁻¹ * pivForm hD r s (X 0 ^ n * g) f := by
  have h1 : ∀ n g, pivForm hD r s g ((lowOp D r s ^ n) f) = pivForm hD r s (X 0 ^ n * g) f :=
    fun n => by
      induction n with
      | zero => intro g; simp
      | succ n ih =>
        intro g
        rw [pow_succ', Module.End.mul_apply, ← pivForm_X_mul, ih, pow_succ, mul_assoc]
  rw [lowPow, LinearMap.smul_apply, map_smul, h1, smul_eq_mul]

lemma pivot_eq_rootProd (hD : 0 < D) (r s : ℝ) (μ : YoungDiagram) :
    rootProd r D s μ = hookBO' D μ * pivot r D μ s := by
  have h1 := (hookBO_pos hD μ).2.ne'
  rw [GindikinRank.pivot_eq, pow_mul_hook hD, rootProd]
  field_simp

/-- **`E P_μ = π_μ(s)`.** -/
theorem lagE_jackFun (hD : 0 < D) (r s : ℝ) (μ : YoungDiagram) :
    lagE hD r s (jackFun (1 / D) μ) = pivot r D μ s := by
  have hα : 0 < 1 / D := one_div_pos.2 hD
  have h0 : ∀ m, μ.card + 1 ≤ m → lowPow D r s m (jackFun (1 / D) μ) = 0 := fun m hm => by
    rw [lowPow, LinearMap.smul_apply, lowOp_pow_eq_zero hD r s (jackFun_mem hα μ) hm, smul_zero]
  have h1 := zForm_monomial (1 / D) (Finsupp.single 0 μ.card) 1 (jackFun (1 / D) μ)
  rw [← X_pow_eq_monomial, coeff_jackFun_single hD, zNorm, Finsupp.prod_single_index (by simp)]
    at h1
  rw [lagE_eq, expLow_eq h0, map_sum, sum_eq_single_of_mem μ.card (mem_range.2 (Nat.lt_succ_self _))
    fun m hm hne => by
      rw [map_smul, pivForm_lowPow, mul_one, pivForm_jackFun_right,
        zForm_of_degree_ne _ hne (X_zero_pow_mem m) (jackFun_mem hα μ), mul_zero, mul_zero,
        smul_zero], one_pow, one_smul, pivForm_lowPow, mul_one, pivForm_jackFun_right, h1,
    pivot_eq_rootProd hD, ← pow_mul_hook hD]
  have h2 := (hook_pos hD μ).ne'
  have h3 : (μ.card.factorial : ℝ) ≠ 0 := by positivity
  have h4 : (D : ℝ) ^ μ.card ≠ 0 := (pow_pos hD _).ne'
  rw [Nat.cast_zero, zero_add, mul_one, one_div_pow]
  field_simp

/-! ### The Laguerre symmetric functions -/

/-- `dim(μ, λ)`: the coefficient of `P_λ` in `p_1^{|λ| - |μ|} P_μ`. -/
noncomputable def jackDim (D : ℝ) (μ l : YoungDiagram) : ℝ :=
  jackCoef (1 / D) l (X 0 ^ (l.card - μ.card) * jackFun (1 / D) μ)

/-- `∏_{c ∈ λ/μ} (r D - ξ_c) (s - ξ_c)`. -/
def skewProd (r D s : ℝ) (μ l : YoungDiagram) : ℝ :=
  ∏ c ∈ l.cells \ μ.cells, (r * D - root D c) * (s - root D c)

open Classical in
/-- The diagrams `μ ⊆ λ`. -/
noncomputable def subDiagrams (l : YoungDiagram) : Finset YoungDiagram :=
  (finite_card_le l.card).toFinset.filter fun μ => μ ≤ l

lemma mem_subDiagrams : μ ∈ subDiagrams l ↔ μ ≤ l := by
  classical
  rw [subDiagrams, mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨GindikinRank.card_mono h, h⟩⟩

/-- **The Laguerre symmetric function `L_λ`** with Jack parameter `1/D`, at the parameters `r D` and
`s`, with leading coefficient `1`, as in the paper. -/
noncomputable def lagFun (D r s : ℝ) (l : YoungDiagram) : SymF :=
  ∑ μ ∈ subDiagrams l, ((-1) ^ (l.card - μ.card) *
    (jackDim D μ l / (l.card - μ.card).factorial) *
    (hookBO D l * hookBO' D μ / (hookBO' D l * hookBO D μ)) * skewProd r D s μ l) •
      jackFun (1 / D) μ

/-- The adjoint of `Δ` for the scalar product. -/
lemma zForm_lowOp_eq_sum (hD : 0 < D) (r s : ℝ) (μ : YoungDiagram) (g : SymF) :
    zForm (1 / D) (jackFun (1 / D) μ) (lowOp D r s g) =
      ∑ ν ∈ covers μ, jackEdge (1 / D) μ ν * skewProd r D s μ ν *
        zForm (1 / D) (jackFun (1 / D) ν) g := by
  classical
  have hα : 0 < 1 / D := one_div_pos.2 hD
  suffices h : (zForm (1 / D) (jackFun (1 / D) μ)).comp (lowOp D r s) =
      ∑ ν ∈ covers μ, (jackEdge (1 / D) μ ν * skewProd r D s μ ν) •
        zForm (1 / D) (jackFun (1 / D) ν) by
    have h1 := LinearMap.congr_fun h g
    simpa [LinearMap.sum_apply] using h1
  refine ext_jackFun hα fun κ => ?_
  rw [LinearMap.comp_apply, zForm_lowOp hD, LinearMap.sum_apply]
  have h1 := zForm_X_mul (1 / D) 0 (jackFun (1 / D) μ) (jackFun (1 / D) κ)
  rw [map_smul, smul_eq_mul, Nat.cast_zero, zero_add, mul_one] at h1
  by_cases h : κ ∈ covers μ
  · rw [sum_eq_single_of_mem κ h fun ν _ hν => by
      rw [LinearMap.smul_apply, jackFun_orthogonal hα hν, smul_zero], LinearMap.smul_apply,
      smul_eq_mul, mul_right_comm, ← edge_mul_normSq hα, h1]
    obtain ⟨i, hi, rfl⟩ := exists_of_mem_covers h
    have h2 : (addCell μ i).cells \ μ.cells = {(i, μ.rowLen i)} := by
      rw [cells_addCell hi, insert_sdiff_of_notMem _ (newCell_notMem μ i), sdiff_self]; rfl
    rw [skewProd, h2, prod_singleton, lapEig_addCell hα hi, root, yc]
    field_simp
    ring
  · rw [zForm_X_mul_of_notMem hα h] at h1
    rw [(mul_eq_zero.1 h1.symm).resolve_left hα.ne', mul_zero, sum_eq_zero fun ν hν => by
      have h2 : ν ≠ κ := fun h2 => h (by rw [← h2]; exact hν)
      rw [LinearMap.smul_apply, jackFun_orthogonal hα h2, smul_zero]]

/-- `⟨p_1^k P_μ, P_λ⟩ = 0` unless `μ ⊆ λ`. -/
lemma le_of_zForm_pow_ne_zero {α : ℝ} (hα : 0 < α) (k : ℕ) : ∀ μ : YoungDiagram,
    zForm α (X 0 ^ k * jackFun α μ) (jackFun α l) ≠ 0 → μ ≤ l := by
  induction k with
  | zero =>
    intro μ h
    rw [pow_zero, one_mul] at h
    exact (by_contra fun h1 => h (jackFun_orthogonal hα h1) : μ = l).le
  | succ k ih =>
    intro μ h
    rw [pow_succ, mul_assoc, jack_pieri hα, mul_sum, map_sum, LinearMap.sum_apply] at h
    obtain ⟨ν, hν, h1⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [mul_smul_comm, map_smul, LinearMap.smul_apply] at h1
    exact (mem_covers.1 hν).1.trans (ih ν (right_ne_zero_of_smul h1))

/-- `⟨P_μ, Δ^k P_λ⟩ = ∏_{c ∈ λ/μ} (r D - ξ_c) (s - ξ_c) ⟨p_1^k P_μ, P_λ⟩`. -/
lemma zForm_lowOp_pow (hD : 0 < D) (r s : ℝ) (l : YoungDiagram) (k : ℕ) : ∀ μ : YoungDiagram,
    zForm (1 / D) (jackFun (1 / D) μ) ((lowOp D r s ^ k) (jackFun (1 / D) l)) =
      skewProd r D s μ l * zForm (1 / D) (X 0 ^ k * jackFun (1 / D) μ) (jackFun (1 / D) l) := by
  classical
  have hα : 0 < 1 / D := one_div_pos.2 hD
  induction k with
  | zero =>
    intro μ
    rw [pow_zero, pow_zero, one_mul, Module.End.one_apply]
    by_cases h : μ = l
    · subst h; rw [skewProd, sdiff_self]; simp
    · rw [jackFun_orthogonal hα h, mul_zero]
  | succ k ih =>
    intro μ
    rw [pow_succ', Module.End.mul_apply, zForm_lowOp_eq_sum hD, pow_succ, mul_assoc,
      jack_pieri hα, mul_sum, map_sum, LinearMap.sum_apply, mul_sum]
    refine sum_congr rfl fun ν hν => ?_
    rw [ih, mul_smul_comm, map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases h : zForm (1 / D) (X 0 ^ k * jackFun (1 / D) ν) (jackFun (1 / D) l) = 0
    · rw [h]; ring
    · have h1 := YoungDiagram.cells_subset_iff.2 (le_of_zForm_pow_ne_zero hα k ν h)
      have h2 := YoungDiagram.cells_subset_iff.2 (mem_covers.1 hν).1
      have h3 : skewProd r D s μ l = skewProd r D s ν l * skewProd r D s μ ν := by
        rw [skewProd, skewProd, skewProd, ← prod_sdiff (sdiff_subset_sdiff h1 (Subset.refl _))]
        congr 1
        refine prod_congr ?_ fun _ _ => rfl
        ext c
        simp only [mem_sdiff]
        have := @h2 c
        tauto
      rw [h3]; ring

/-- **`L_λ = e^{-Δ} P_λ`.** -/
theorem lagFun_eq (hD : 0 < D) (r s : ℝ) (l : YoungDiagram) :
    lagFun D r s l = expLow D r s (-1) (jackFun (1 / D) l) := by
  classical
  have hα : 0 < 1 / D := one_div_pos.2 hD
  have h0 : ∀ m, l.card + 1 ≤ m → lowPow D r s m (jackFun (1 / D) l) = 0 := fun m hm => by
    rw [lowPow, LinearMap.smul_apply, lowOp_pow_eq_zero hD r s (jackFun_mem hα l) hm, smul_zero]
  refine sub_eq_zero.1 (eq_zero_of_forall_jackFun hα fun κ => ?_)
  rw [zForm_comm, map_sub, sub_eq_zero, lagFun, map_sum, expLow_eq h0, map_sum]
  have h1 : ∀ m, zForm (1 / D) (jackFun (1 / D) κ)
      ((-1 : ℝ) ^ m • lowPow D r s m (jackFun (1 / D) l)) = (-1) ^ m * ((m.factorial : ℝ)⁻¹ *
        (skewProd r D s κ l *
          zForm (1 / D) (X 0 ^ m * jackFun (1 / D) κ) (jackFun (1 / D) l))) := fun m => by
    rw [map_smul, lowPow, LinearMap.smul_apply, map_smul, zForm_lowOp_pow hD, smul_eq_mul,
      smul_eq_mul]
  have h2 : ∀ m, κ.card + m ≠ l.card →
      zForm (1 / D) (X 0 ^ m * jackFun (1 / D) κ) (jackFun (1 / D) l) = 0 := fun m hm => by
    refine zForm_of_degree_ne _ hm ?_ (jackFun_mem hα l)
    rw [add_comm]
    exact IsWeightedHomogeneous.mul (X_zero_pow_mem m) (jackFun_mem hα κ)
  by_cases h : κ ≤ l
  · have h3 := GindikinRank.card_mono h
    rw [sum_eq_single_of_mem κ (mem_subDiagrams.2 h) fun μ _ hμ => by
      rw [map_smul, jackFun_orthogonal hα (Ne.symm hμ), smul_zero],
      sum_eq_single_of_mem (l.card - κ.card) (mem_range.2 (by omega)) fun m _ hm => by
        rw [h1, h2 m (by omega)]; ring, h1, map_smul, smul_eq_mul]
    have h4 : zForm (1 / D) (X 0 ^ (l.card - κ.card) * jackFun (1 / D) κ) (jackFun (1 / D) l) =
        jackDim D κ l * (hookBO D l / hookBO' D l) := by
      rw [jackDim, jackCoef, ← normSq_jackFun hD, div_mul_cancel₀ _ (normSq_pos hα l).ne']
    rw [h4, normSq_jackFun hD]
    have h5 := (hookBO_pos hD l).2.ne'
    have h6 := (hookBO_pos hD κ).1.ne'
    have h7 := (hookBO_pos hD κ).2.ne'
    have h8 : ((l.card - κ.card).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · rw [sum_eq_zero fun μ hμ => by
      have h3 : κ ≠ μ := fun h3 => h (by rw [h3]; exact mem_subDiagrams.1 hμ)
      rw [map_smul, jackFun_orthogonal hα h3, smul_zero], sum_eq_zero fun m _ => by
      rw [h1, by_contra fun h3 => h (le_of_zForm_pow_ne_zero hα m κ h3)]; ring]

/-- **Orthogonality**: `E[L_λ L_μ] = δ_{λμ} H(λ, D) π_λ(s)`, for all real `r` and `s`. -/
theorem lagE_lagFun_mul [DecidableEq YoungDiagram] (hD : 0 < D) (r s : ℝ) (l μ : YoungDiagram) :
    lagE hD r s (lagFun D r s l * lagFun D r s μ) =
      if l = μ then hookBO D l * pivot r D l s else 0 := by
  have hα : 0 < 1 / D := one_div_pos.2 hD
  rw [← pivForm_expLow, lagFun_eq hD, lagFun_eq hD, expLow_neg hD, expLow_neg hD,
    pivForm_jackFun_left]
  split_ifs with h
  · subst h
    have h1 := (hookBO_pos hD l).2.ne'
    rw [normSq_jackFun hD, pivot_eq_rootProd hD]
    field_simp
  · rw [jackFun_orthogonal hα h, mul_zero]

end JackFunctions
