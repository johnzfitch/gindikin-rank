/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3, for Corollary 12.4: the eigenvectors
of the Lax operator span `Λ[w]`.

`vec α μ i` with `|μ| = n`, where a cell can be added to `μ` in row `i`, are orthogonal eigenvectors
of `L` of degree `n`. Their number is at least the dimension of the part of degree `n`, so they span
it (`span_vec`). The result used later is the formula of Parseval (`parseval_vec`).
-/
import JackFunctions.Lowering
import JackFunctions.RelativeDimension

namespace JackFunctions

open Finset MvPolynomial GindikinRank

variable {α : ℝ} {μ ν : YoungDiagram} {i n : ℕ}

/-! ### The part of degree `n` of `Λ[w]` -/

/-- The part of degree `n` of `Λ[w]`, where `w` has degree `1`. -/
noncomputable def polyDeg (n : ℕ) : Submodule ℝ (Polynomial SymF) where
  carrier := {F | ∀ k, derN (F.coeff k) = ((n : ℝ) - k) • F.coeff k}
  add_mem' h1 h2 k := by rw [Polynomial.coeff_add, map_add, h1 k, h2 k, smul_add]
  zero_mem' k := by simp
  smul_mem' c F h k := by rw [Polynomial.coeff_smul, Derivation.map_smul, h k, smul_comm]

lemma mem_polyDeg {F : Polynomial SymF} :
    F ∈ polyDeg n ↔ ∀ k, derN (F.coeff k) = ((n : ℝ) - k) • F.coeff k := Iff.rfl

lemma monomial_mem_polyDeg {k : ℕ} {f : SymF} (h : derN f = ((n : ℝ) - k) • f) :
    Polynomial.monomial k f ∈ polyDeg n := fun j => by
  rw [Polynomial.coeff_monomial]
  split_ifs with h1
  · rw [← h1, h]
  · simp

lemma derN_pderiv' (l : ℕ) (f : SymF) :
    derN (pderiv l f) - pderiv l (derN f) = (-((l : ℝ) + 1)) • pderiv l f := by
  refine comm_of_X derN (pderiv l) ((-((l : ℝ) + 1)) • pderiv l) (fun k => ?_) f
  by_cases h : k = l
  · subst h; simp [Derivation.map_smul]; module
  · simp [Derivation.map_smul, pderiv_X_of_ne h]

lemma lax_mem_polyDeg {F : Polynomial SymF} (h : F ∈ polyDeg n) : lax α F ∈ polyDeg n := by
  rw [F.as_sum_support, map_sum]
  refine Submodule.sum_mem _ fun k _ j => ?_
  have h1 := h k
  set f := F.coeff k
  rw [lax]
  rcases lt_trichotomy j k with h2 | rfl | h2
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h2
    rw [coeff_band_lt, one_smul, Derivation.leibniz, h1, derN_X, smul_eq_mul, smul_eq_mul,
      mul_smul_comm, mul_smul_comm, mul_comm f, ← add_smul]
    push_cast; congr 1; ring
  · rw [coeff_band_self, LinearMap.smul_apply, LinearMap.id_apply, Derivation.map_smul, h1,
      smul_comm]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h2
    have h3 := derN_pderiv' d f
    rw [h1, Derivation.map_smul, sub_eq_iff_eq_add] at h3
    rw [coeff_band_gt, one_smul, Derivation.map_smul, h3, smul_comm]
    congr 1
    rw [← add_smul]; push_cast; congr 1; ring

lemma aeval_lax_mem_polyDeg (q : Polynomial ℝ) {F : Polynomial SymF} (h : F ∈ polyDeg n) :
    Polynomial.aeval (lax α) q F ∈ polyDeg n := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | monomial m a =>
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    refine Submodule.smul_mem _ _ ?_
    induction m with
    | zero => simpa using h
    | succ m ih => rw [pow_succ', Module.End.mul_apply]; exact lax_mem_polyDeg ih

lemma vec_mem_polyDeg (hα : 0 < α) (μ : YoungDiagram) (i : ℕ) : vec α μ i ∈ polyDeg μ.card := by
  refine aeval_lax_mem_polyDeg _ ?_
  rw [← Polynomial.monomial_zero_left]
  refine monomial_mem_polyDeg ?_
  rw [derN_of_mem (jackFun_mem hα μ), Nat.cast_zero, sub_zero]

lemma X_mul_mem_polyDeg {F : Polynomial SymF} (h : F ∈ polyDeg n) :
    Polynomial.X * F ∈ polyDeg (n + 1) := fun k => by
  rcases k with _ | k
  · rw [Polynomial.coeff_X_mul_zero]; simp
  · rw [Polynomial.coeff_X_mul, h k]; push_cast; congr 1; ring

/-! ### Orthogonality -/

lemma wForm_vec_of_ne (hα : 0 < α) (h : μ ≠ ν) (i j : ℕ) :
    wForm α (vec α μ i) (vec α ν j) = 0 := by
  rw [vec, vec, lax_aeval_symm, ← Module.End.mul_apply, ← map_mul, wForm_C, ← ham_apply,
    ham_jackFun_eq hα, map_smul, jackFun_orthogonal hα h, smul_zero]

/-- The pairs `(μ, i)` with `|μ| = n` such that a cell can be added in row `i` of `μ`. -/
noncomputable def vecIdx (n : ℕ) : Finset (YoungDiagram × ℕ) := by
  classical exact (diagN n ×ˢ range (n + 1)).filter fun p => Addable p.1 p.2

lemma mem_vecIdx {p : YoungDiagram × ℕ} : p ∈ vecIdx n ↔ p.1.card = n ∧ Addable p.1 p.2 := by
  classical
  rw [vecIdx, mem_filter, mem_product, mem_diagN, mem_range]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
  have h1 := mem_range.1 h.2.mem_range
  have h2 := colLen_le_card p.1
  omega

lemma wForm_vecIdx (hα : 0 < α) {p q : YoungDiagram × ℕ} (hp : p ∈ vecIdx n) (hq : q ∈ vecIdx n)
    (h : p ≠ q) : wForm α (vec α p.1 p.2) (vec α q.1 q.2) = 0 := by
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h2 => h (Prod.ext h1 h2)
    have h3 := (mem_vecIdx.1 hq).2.mem_range
    rw [← h1] at h3 ⊢
    exact wForm_vec hα (mem_vecIdx.1 hp).2.mem_range h3 h2
  · exact wForm_vec_of_ne hα h1 _ _

lemma wForm_vec_self_pos (hα : 0 < α) (h : Addable μ i) :
    0 < wForm α (vec α μ i) (vec α μ i) := by
  rw [wForm_vec_self hα h.mem_range]
  exact mul_pos (weight_pos hα h) (normSq_pos hα μ)

/-! ### Counting -/

lemma addable_zero (μ : YoungDiagram) : Addable μ 0 := fun k hk => absurd hk (Nat.not_lt_zero k)

lemma addable_addCell (h : Addable μ i) : Addable (addCell μ i) (i + 1) := fun k hk => by
  rw [rowLen_addCell h, rowLen_addCell h, ite_eq_right (Nat.succ_ne_self i)]
  have h1 := μ.rowLen_anti i (i + 1) (Nat.le_succ i)
  split_ifs with h2
  · omega
  · have := h k (by omega); omega

lemma card_vecIdx (n : ℕ) : ∑ k ∈ range (n + 1), (diagN k).card ≤ (vecIdx n).card := by
  classical
  induction n with
  | zero =>
    rw [zero_add, sum_range_one]
    exact card_le_card_of_injOn (fun μ => (μ, 0)) (fun μ hμ => mem_vecIdx.2
      ⟨mem_diagN.1 hμ, addable_zero μ⟩) fun a _ b _ h => (Prod.mk.inj h).1
  | succ n ih =>
    rw [sum_range_succ, add_comm]
    refine (Nat.add_le_add_left ih _).trans ?_
    set S := (diagN (n + 1)).image fun μ => (μ, 0)
    set T := (vecIdx n).image fun p => (addCell p.1 p.2, p.2 + 1)
    have h1 : S.card = (diagN (n + 1)).card :=
      card_image_of_injective _ fun a b h => (Prod.mk.inj h).1
    have h2 : T.card = (vecIdx n).card := card_image_of_injOn fun p hp q hq h => by
      obtain ⟨h3, h4⟩ := Prod.mk.inj h
      have h5 : p.2 = q.2 := Nat.succ_injective h4
      have hp' := (mem_vecIdx.1 hp).2
      have hq' := (mem_vecIdx.1 hq).2
      refine Prod.ext (YoungDiagram.ext ?_) h5
      rw [← h5] at h3 hq'
      have h6 : p.1.rowLen p.2 = q.1.rowLen p.2 := by
        have := congrArg (fun κ => YoungDiagram.rowLen κ p.2) h3
        simp only [rowLen_addCell hp', rowLen_addCell hq', ite_true] at this
        omega
      have h7 := congrArg YoungDiagram.cells h3
      rw [cells_addCell hp', cells_addCell hq', ← h6] at h7
      rw [← erase_insert (newCell_notMem p.1 p.2), h7, erase_insert]
      rw [h6]; exact newCell_notMem q.1 p.2
    have h3 : Disjoint S T := disjoint_left.2 fun p hp hp' => by
      obtain ⟨a, -, rfl⟩ := mem_image.1 hp
      obtain ⟨b, -, h⟩ := mem_image.1 hp'
      exact absurd (Prod.mk.inj h).2 (Nat.succ_ne_zero _)
    rw [← h1, ← h2, ← card_union_of_disjoint h3]
    refine card_le_card (union_subset ?_ ?_)
    · rintro _ hp
      obtain ⟨μ, hμ, rfl⟩ := mem_image.1 hp
      exact mem_vecIdx.2 ⟨mem_diagN.1 hμ, addable_zero μ⟩
    · rintro _ hp
      obtain ⟨p, hp1, rfl⟩ := mem_image.1 hp
      obtain ⟨h4, h5⟩ := mem_vecIdx.1 hp1
      exact mem_vecIdx.2 ⟨by rw [card_addCell h5, h4], addable_addCell h5⟩

/-- The elements `w^k P_μ` of degree `n`. -/
noncomputable def monIdx (α : ℝ) (n : ℕ) : Finset (Polynomial SymF) := by
  classical exact (range (n + 1)).biUnion fun k =>
    (diagN k).image fun μ => Polynomial.monomial (n - k) (jackFun α μ)

lemma card_monIdx (α : ℝ) (n : ℕ) : (monIdx α n).card ≤ ∑ k ∈ range (n + 1), (diagN k).card := by
  classical exact card_biUnion_le.trans (sum_le_sum fun k _ => card_image_le)

lemma polyDeg_le_span (hα : 0 < α) (n : ℕ) :
    polyDeg n ≤ Submodule.span ℝ (monIdx α n : Set (Polynomial SymF)) := by
  classical
  intro F hF
  rw [F.as_sum_support]
  refine Submodule.sum_mem _ fun k _ => ?_
  have h1 := hF k
  set f := F.coeff k
  by_cases h2 : k ≤ n
  · have h3 : f ∈ symDeg (n - k) := mem_symDeg_of_derN (by rw [h1, Nat.cast_sub h2])
    rw [eq_sum_jackCoef hα h3, map_sum]
    refine Submodule.sum_mem _ fun μ hμ => ?_
    rw [← Polynomial.smul_monomial]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine mem_coe.2 (mem_biUnion.2 ⟨n - k, mem_range.2 (by omega), mem_image.2 ⟨μ, hμ, ?_⟩⟩)
    rw [show n - (n - k) = k by omega]
  · have h3 : (n : ℝ) < k := by exact_mod_cast not_le.1 h2
    have h4 : f = 0 := derN_eq_neg (sub_pos.2 h3) (by rw [h1, neg_sub])
    rw [h4, map_zero]
    exact Submodule.zero_mem _

/-! ### The formula of Parseval -/

lemma linearIndependent_vecIdx (hα : 0 < α) (n : ℕ) :
    LinearIndependent ℝ fun p : vecIdx n => vec α p.1.1 p.1.2 := by
  classical
  rw [linearIndependent_iff']
  intro s c hc q hq
  have h1 := congrArg (fun F => wForm α F (vec α q.1.1 q.1.2)) hc
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_zero,
    LinearMap.zero_apply, smul_eq_mul] at h1
  rw [sum_eq_single_of_mem q hq fun p _ hp => by
    rw [wForm_vecIdx hα p.2 q.2 fun h => hp (Subtype.ext h), mul_zero]] at h1
  exact (mul_eq_zero.1 h1).resolve_right (wForm_vec_self_pos hα (mem_vecIdx.1 q.2).2).ne'

/-- The eigenvectors of degree `n` span the part of degree `n`. -/
theorem span_vec (hα : 0 < α) (n : ℕ) :
    Submodule.span ℝ (Set.range fun p : vecIdx n => vec α p.1.1 p.1.2) = polyDeg n := by
  have h1 : Submodule.span ℝ (Set.range fun p : vecIdx n => vec α p.1.1 p.1.2) ≤ polyDeg n := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, rfl⟩
    have h2 := vec_mem_polyDeg hα p.1.1 p.1.2
    rwa [(mem_vecIdx.1 p.2).1] at h2
  have h2 := polyDeg_le_span hα n
  have : FiniteDimensional ℝ (Submodule.span ℝ (monIdx α n : Set (Polynomial SymF))) :=
    FiniteDimensional.span_finset ℝ _
  have : FiniteDimensional ℝ (polyDeg n) := Submodule.finiteDimensional_of_le h2
  refine Submodule.eq_of_le_of_finrank_le h1 ?_
  rw [finrank_span_eq_card (linearIndependent_vecIdx hα n), Fintype.card_coe]
  exact (Submodule.finrank_mono h2).trans ((finrank_span_finset_le_card _).trans
    ((card_monIdx α n).trans (card_vecIdx n)))

/-- `⟨F, F⟩ = ∑ ⟨F, v⟩² / ⟨v, v⟩` for `F` of degree `n`, the sum over the eigenvectors `v`. -/
theorem parseval_vec (hα : 0 < α) {F : Polynomial SymF} (hF : F ∈ polyDeg n) :
    wForm α F F = ∑ p ∈ vecIdx n, wForm α F (vec α p.1 p.2) ^ 2 /
      wForm α (vec α p.1 p.2) (vec α p.1 p.2) := by
  classical
  rw [← span_vec hα, Submodule.mem_span_range_iff_exists_fun] at hF
  obtain ⟨c, hc⟩ := hF
  have h1 : ∀ p : vecIdx n, wForm α F (vec α p.1.1 p.1.2) =
      c p * wForm α (vec α p.1.1 p.1.2) (vec α p.1.1 p.1.2) := fun p => by
    rw [← hc, map_sum, LinearMap.sum_apply, sum_eq_single_of_mem p (mem_univ _) fun q _ hq => by
      rw [map_smul, LinearMap.smul_apply, wForm_vecIdx hα q.2 p.2 fun h => hq (Subtype.ext h),
        smul_zero], map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← sum_coe_sort]
  have h3 : wForm α F F = ∑ p : vecIdx n, wForm α F (c p • vec α p.1.1 p.1.2) := by
    rw [← map_sum, hc]
  rw [h3]
  refine sum_congr rfl fun p _ => ?_
  have h2 := (wForm_vec_self_pos hα (mem_vecIdx.1 p.2).2).ne'
  rw [map_smul, smul_eq_mul, h1]
  field_simp

end JackFunctions
