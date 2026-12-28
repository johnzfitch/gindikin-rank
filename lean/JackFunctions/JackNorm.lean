/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3, for Corollary 12.4: the norm of the
Jack symmetric functions.

`⟨P_μ, P_μ⟩ = H(μ, D) / H'(μ, D)` for the scalar product with parameter `1/D`, with the hook
products of eq. (63) (Macdonald, *Symmetric Functions and Hall Polynomials*, Ch. VI, (10.16)). The
proof adds one cell to the last row. The formula of Parseval for the eigenvectors of the Lax
operator gives the ratio of the two norms (`normSq_ratio`), and the product formula for the weights
evaluates it.
-/
import JackFunctions.EigenBasis
import GindikinRank.Pairing

namespace JackFunctions

open Finset MvPolynomial GindikinRank Filter Topology

variable {α D : ℝ} {μ ν : YoungDiagram} {i : ℕ}

/-! ### The ratio of the norms -/

lemma wForm_X_mul_X (α : ℝ) (F G : Polynomial SymF) :
    wForm α (Polynomial.X * F) (Polynomial.X * G) = wForm α F G := by
  induction F using Polynomial.induction_on' with
  | add F₁ F₂ h1 h2 => simp only [mul_add, map_add, LinearMap.add_apply, h1, h2]
  | monomial k f => rw [Polynomial.X_mul_monomial, wForm_monomial, wForm_monomial,
      Polynomial.coeff_X_mul]

lemma tau_eq (hα : 0 < α) (h : Addable μ i) :
    zForm α (iota (vec α μ i)) (jackFun α (addCell μ i)) =
      jackEdge α μ (addCell μ i) *
        zForm α (jackFun α (addCell μ i)) (jackFun α (addCell μ i)) := by
  rw [iota_vec hα h, map_smul, LinearMap.smul_apply, smul_eq_mul]

lemma tau_ne_zero (hα : 0 < α) (h : Addable μ i) :
    zForm α (iota (vec α μ i)) (jackFun α (addCell μ i)) ≠ 0 := by
  rw [tau_eq hα h]
  exact (mul_pos (jackEdge_pos_of_mem hα (addCell_mem_covers h)) (normSq_pos hα _)).ne'

/-- `y'_q ≠ y_i + α - 1` for every row `q` of `ν` with a weight that is not zero. -/
lemma yc_ne (hα : 0 < α) (h : Addable μ i) {q : ℕ}
    (hq : q ∈ range ((addCell μ i).colLen 0 + 1)) (h1 : weight α (addCell μ i) q ≠ 0) :
    yc α (addCell μ i) q - (yc α μ i + α - 1) ≠ 0 := fun h2 => by
  have h3 := wForm_X_vec hα h.mem_range hq
  rw [h2, zero_mul] at h3
  exact mul_ne_zero h1 (tau_ne_zero hα h) h3.symm

/-- `c_i ⟨P_μ, P_μ⟩ = κ(μ, ν)² ⟨P_ν, P_ν⟩ ∑_q c'_q / (y'_q - y_i - α + 1)²`. -/
theorem normSq_ratio (hα : 0 < α) (h : Addable μ i) :
    weight α μ i * zForm α (jackFun α μ) (jackFun α μ) = jackEdge α μ (addCell μ i) ^ 2 *
      zForm α (jackFun α (addCell μ i)) (jackFun α (addCell μ i)) *
        ∑ q ∈ range ((addCell μ i).colLen 0 + 1), weight α (addCell μ i) q /
          (yc α (addCell μ i) q - (yc α μ i + α - 1)) ^ 2 := by
  classical
  set ν := addCell μ i with hν
  set m := ν.colLen 0 + 1
  have h1 := parseval_vec hα (X_mul_mem_polyDeg (vec_mem_polyDeg hα μ i))
  rw [wForm_X_mul_X, wForm_vec_self hα h.mem_range] at h1
  rw [h1]
  have h2 : ((range m).filter (Addable ν)).image (fun q => (ν, q)) ⊆ vecIdx (μ.card + 1) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    exact mem_vecIdx.2 ⟨card_addCell h, (mem_filter.1 hq).2⟩
  rw [← sum_subset h2 fun p hp hp' => by
    have h3 : p.1 ≠ ν := fun h3 => by
      have h4 := (mem_vecIdx.1 hp).2
      rw [h3] at h4
      exact hp' (mem_image.2 ⟨p.2, mem_filter.2 ⟨h4.mem_range, h4⟩, by rw [← h3]⟩)
    rw [wForm_X_vec_eq_zero hα h.mem_range (by_contra fun h4 => h3 (eq_addCell hα h.mem_range h4).2)
      (mem_vecIdx.1 hp).2.mem_range]
    simp, sum_image fun a _ b _ h => (Prod.mk.inj h).2, sum_filter, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  split_ifs with h3
  · have h4 := (weight_pos hα h3).ne'
    have h5 : yc α ν q - (yc α μ i + α - 1) ≠ 0 := yc_ne hα h hq h4
    have h6 := wForm_X_vec hα h.mem_range hq
    have h7 := (normSq_pos hα ν).ne'
    rw [tau_eq hα h, ← hν] at h6
    rw [eq_div_of_mul_eq h5 ((mul_comm _ _).trans h6), wForm_vec_self hα hq]
    field_simp
  · rw [weight_eq_zero hα hq h3]; simp

/-! ### The last row -/

lemma eq_of_eq_off_finset {f g : ℝ → ℝ} {a : ℝ} (S : Finset ℝ) (h : ∀ z ∉ S, f z = g z)
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) : f a = g a := by
  have h1 : ∀ᶠ z in 𝓝[≠] a, f z = g z := by
    have h2 : ((S.erase a : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 a :=
      (S.erase a).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with z hz hz'
    exact h z fun h3 => hz (mem_coe.2 (mem_erase.2 ⟨hz', h3⟩))
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' (h1.mono fun _ h => h.symm))

/-- `(z - y_i) G_μ(z)` when `i` is the last row. -/
noncomputable def lastG (α : ℝ) (μ : YoungDiagram) (i : ℕ) (z : ℝ) : ℝ :=
  (z - yc α μ i + 1) / (z + i + 1) * ∏ k ∈ range i, (z - yc α μ k + 1) / (z - yc α μ k)

lemma continuousAt_lastG {z : ℝ} (h1 : z + i + 1 ≠ 0) (h2 : ∀ k ∈ range i, z - yc α μ k ≠ 0) :
    ContinuousAt (lastG α μ i) z := by
  refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) h1) ?_
  exact tendsto_finsetProd _ fun k hk => ContinuousAt.div (by fun_prop) (by fun_prop) (h2 k hk)

lemma genG_mul_eq (hα : 0 < α) (hi : μ.colLen 0 ≤ i + 1) {z : ℝ} (hz : z ∉ poles α μ (i + 1)) :
    genG α μ z * (z - yc α μ i) = lastG α μ i z := by
  have h1 := ne_of_notMem_poles hz (Nat.le_succ i)
  rw [genG_eq_of_le hα hi hz, prod_range_succ, lastG]
  push_cast
  rw [add_assoc z]
  field_simp

lemma lastRow_pos (h : Addable μ i) (hα : 0 < α) {k : ℕ} (hk : k ∈ range i) :
    0 < yc α μ k - (yc α μ i + α - 1) := by
  have h1 : (μ.rowLen i : ℝ) + 1 ≤ μ.rowLen k := by exact_mod_cast h k (mem_range.1 hk)
  have h2 : (k : ℝ) < i := by exact_mod_cast mem_range.1 hk
  have h3 := mul_le_mul_of_nonneg_left h1 hα.le
  rw [yc, yc]; linarith

lemma weight_last (hα : 0 < α) (h : Addable μ i) (hi : μ.colLen 0 ≤ i + 1) :
    weight α μ i = lastG α μ i (yc α μ i) := by
  have hy := yc_strictAnti hα μ
  have h1 := eq_of_eq_off_finset (a := yc α μ i) (poles α μ (i + 1) ∪ poles α μ (μ.colLen 0))
    (f := fun z => ∑ k ∈ (range (μ.colLen 0 + 1)).erase i,
      weight α μ k * (z - yc α μ i) / (z - yc α μ k) + weight α μ i) (g := lastG α μ i)
    (fun z hz => by
      rw [notMem_union] at hz
      have h2 := ne_of_notMem_poles hz.1 (Nat.le_succ i)
      rw [← genG_mul_eq hα hi hz.1, genG, ← sum_erase_add _ _ h.mem_range, add_mul,
        div_mul_cancel₀ _ h2, sum_mul]
      congr 1
      exact sum_congr rfl fun k _ => by ring) (by
      refine ContinuousAt.add ?_ continuousAt_const
      refine tendsto_finsetSum _ fun k hk => ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      exact sub_ne_zero.2 fun h2 => (ne_of_mem_erase hk) (hy.injective h2).symm)
    (continuousAt_lastG (by
      have : 0 ≤ α * μ.rowLen i := by positivity
      rw [yc]; linarith) fun k hk =>
        sub_ne_zero.2 (hy (mem_range.1 hk)).ne)
  simpa using h1

lemma sum_last (hα : 0 < α) (h : Addable μ i) (hi : μ.colLen 0 ≤ i + 1) :
    α * ∑ q ∈ range ((addCell μ i).colLen 0 + 1), weight α (addCell μ i) q /
      (yc α (addCell μ i) q - (yc α μ i + α - 1)) ^ 2 = lastG α μ i (yc α μ i + α - 1) := by
  classical
  set ν := addCell μ i with hν
  set b := yc α μ i + α - 1 with hb
  obtain ⟨S, hS⟩ := genG_addCell hα h
  have h0 : ∑ q ∈ range (ν.colLen 0 + 1), weight α ν q / (yc α ν q - b) = 0 := by
    have h1 := sum_wForm_X_vec (ν := ν) hα (vec α μ i)
    have h2 : ∀ q ∈ range (ν.colLen 0 + 1), wForm α (Polynomial.X * vec α μ i) (vec α ν q) =
        weight α ν q / (yc α ν q - b) * zForm α (iota (vec α μ i)) (jackFun α ν) := fun q hq => by
      by_cases h3 : weight α ν q = 0
      · rw [vec_eq_zero hα hq h3, h3, map_zero, zero_div, zero_mul]
      · have h4 := yc_ne hα h hq h3
        have h5 := wForm_X_vec hα h.mem_range hq
        rw [eq_div_of_mul_eq h4 ((mul_comm _ _).trans h5)]
        ring
    rw [sum_congr rfl h2, ← sum_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_right (tau_ne_zero hα h)
  have h1 := eq_of_eq_off_finset (a := b)
    (S ∪ (poles α μ (i + 1) ∪ (poles α ν (ν.colLen 0) ∪ {b})))
    (f := fun z => ((z - yc α μ i) * (z - b) - α) * ∑ q ∈ range (ν.colLen 0 + 1),
      weight α ν q / ((z - yc α ν q) * (yc α ν q - b))) (g := lastG α μ i)
    (fun z hz => by
      simp only [notMem_union, mem_singleton] at hz
      obtain ⟨hz1, hz2, hz3, hz4⟩ := hz
      have h2 : z - b ≠ 0 := sub_ne_zero.2 hz4
      have h3 : genG α ν z = (z - b) * ∑ q ∈ range (ν.colLen 0 + 1),
          weight α ν q / ((z - yc α ν q) * (yc α ν q - b)) := by
        rw [genG, ← add_zero (∑ i ∈ _, _), ← h0, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun q hq => ?_
        by_cases h3 : weight α ν q = 0
        · simp [h3]
        · have h4 : yc α ν q - b ≠ 0 := yc_ne hα h hq h3
          have h5 := ne_of_notMem_poles hz3 (Nat.lt_succ_iff.1 (mem_range.1 hq))
          field_simp
          ring
      have h4 := hS z hz1
      rw [← genG_mul_eq hα hi hz2]
      refine mul_left_cancel₀ h2 ?_
      rw [h3] at h4
      linear_combination -h4) (by
      refine ContinuousAt.mul (by fun_prop) (tendsto_finsetSum _ fun q hq => ?_)
      by_cases h3 : weight α ν q = 0
      · simp only [h3, zero_div]; exact tendsto_const_nhds
      · have h4 := yc_ne hα h hq h3
        refine ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero ?_ h4)
        rw [← neg_sub]; exact neg_ne_zero.2 h4)
    (continuousAt_lastG (by
      have : 0 ≤ α * μ.rowLen i := by positivity
      rw [hb, yc]; linarith) fun k hk => by
        rw [← neg_sub]; exact neg_ne_zero.2 (lastRow_pos h hα hk).ne')
  rw [← h1, sub_self, mul_zero, zero_sub, mul_sum, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [show (b - yc α ν q) * (yc α ν q - b) = -(yc α ν q - b) ^ 2 by ring, div_neg]
  ring

/-! ### The hook products -/

lemma colLen_addCell (h : Addable μ i) (j : ℕ) :
    (addCell μ i).colLen j = if j = μ.rowLen i then i + 1 else μ.colLen j := by
  refine eq_of_forall_lt_iff fun k => ?_
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_addCell h, Prod.mk.injEq]
  split_ifs with h1
  · subst h1
    rw [YoungDiagram.mem_iff_lt_rowLen]
    constructor
    · rintro (⟨rfl, -⟩ | h2)
      · exact Nat.lt_succ_self _
      · by_contra h3
        exact absurd (μ.rowLen_anti i k (by omega)) (not_le.2 h2)
    · intro h2
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h3 | h3
      · exact .inr (h k h3)
      · exact .inl ⟨h3, rfl⟩
  · rw [YoungDiagram.mem_iff_lt_colLen]; simp [h1]

lemma colLen_rowLen (h : Addable μ i) : μ.colLen (μ.rowLen i) = i := by
  refine eq_of_forall_lt_iff fun k => ?_
  rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
  exact ⟨fun h2 => by_contra fun h3 => absurd (μ.rowLen_anti i k (by omega)) (not_le.2 h2), h k⟩

lemma colLen_last (hi : μ.colLen 0 ≤ i + 1) {j : ℕ} (hj : j < μ.rowLen i) :
    μ.colLen j = i + 1 := by
  refine le_antisymm ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hi) ?_
  exact YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.mem_iff_lt_rowLen.2 hj)

/-- The product of `a + l θ + β` over the cells with arm `a` and leg `l`. -/
noncomputable def hookProd (θ β : ℝ) (μ : YoungDiagram) : ℝ :=
  ∏ c ∈ μ.cells, ((arm μ c : ℝ) + leg μ c * θ + β)

/-- The product over the rows above for the cells in the column of the new cell. -/
noncomputable def colProd (θ β : ℝ) (μ : YoungDiagram) (i : ℕ) (t : ℝ) : ℝ :=
  ∏ k ∈ range i, ((μ.rowLen k : ℝ) - μ.rowLen i - 1 + (i - k - t) * θ + β)

lemma hookProd_addCell (θ β : ℝ) (h : Addable μ i) (hi : μ.colLen 0 ≤ i + 1) :
    hookProd θ β (addCell μ i) * colProd θ β μ i 1 =
      hookProd θ β μ * (μ.rowLen i + β) * colProd θ β μ i 0 := by
  have hi' : (addCell μ i).colLen 0 ≤ i + 1 := by
    rw [colLen_addCell h]; split_ifs <;> omega
  rw [hookProd, hookProd, prod_cells_rows hi', prod_cells_rows hi, prod_range_succ,
    prod_range_succ]
  have h1 : ∏ j ∈ range ((addCell μ i).rowLen i), ((arm (addCell μ i) (i, j) : ℝ) +
      leg (addCell μ i) (i, j) * θ + β) =
      (∏ j ∈ range (μ.rowLen i), ((arm μ (i, j) : ℝ) + leg μ (i, j) * θ + β)) *
        (μ.rowLen i + β) := by
    rw [rowLen_addCell h, ite_eq_left rfl, prod_range_succ']
    have e : ∀ j < μ.rowLen i + 1, leg (addCell μ i) (i, j) = 0 := fun j hj => by
      rw [leg, colLen_addCell h]
      split_ifs with h2
      · simp
      · rw [colLen_last hi (by omega)]; simp
    congr 1
    · refine prod_congr rfl fun j hj => ?_
      have hj' := mem_range.1 hj
      rw [e _ (by omega), leg, colLen_last hi hj', arm, arm, rowLen_addCell h, ite_eq_left rfl]
      simp
    · rw [e 0 (by omega), arm, rowLen_addCell h, ite_eq_left rfl]; simp
  have h2 : ∀ k ∈ range i, (∏ j ∈ range ((addCell μ i).rowLen k),
      ((arm (addCell μ i) (k, j) : ℝ) + leg (addCell μ i) (k, j) * θ + β)) *
        ((μ.rowLen k : ℝ) - μ.rowLen i - 1 + (i - k - 1) * θ + β) =
      (∏ j ∈ range (μ.rowLen k), ((arm μ (k, j) : ℝ) + leg μ (k, j) * θ + β)) *
        ((μ.rowLen k : ℝ) - μ.rowLen i - 1 + (i - k - 0) * θ + β) := fun k hk => by
    have hk' := mem_range.1 hk
    have hb := h k hk'
    have e1 : (addCell μ i).rowLen k = μ.rowLen k := by
      rw [rowLen_addCell h, ite_eq_right hk'.ne]
    rw [e1, ← mul_prod_erase _ _ (mem_range.2 hb), ← mul_prod_erase (range (μ.rowLen k))
      (fun j => (arm μ (k, j) : ℝ) + leg μ (k, j) * θ + β) (mem_range.2 hb)]
    have e2 : ∏ j ∈ (range (μ.rowLen k)).erase (μ.rowLen i),
        ((arm (addCell μ i) (k, j) : ℝ) + leg (addCell μ i) (k, j) * θ + β) =
        ∏ j ∈ (range (μ.rowLen k)).erase (μ.rowLen i),
          ((arm μ (k, j) : ℝ) + leg μ (k, j) * θ + β) := prod_congr rfl fun j hj => by
      rw [arm, arm, leg, leg, e1, colLen_addCell h, ite_eq_right (ne_of_mem_erase hj)]
    have e3 : (arm (addCell μ i) (k, μ.rowLen i) : ℝ) = μ.rowLen k - μ.rowLen i - 1 := by
      rw [arm, e1, Nat.cast_sub (by exact hb)]; push_cast; ring
    have e4 : (arm μ (k, μ.rowLen i) : ℝ) = μ.rowLen k - μ.rowLen i - 1 := by
      rw [arm, Nat.cast_sub (by exact hb)]; push_cast; ring
    have e5 : (leg (addCell μ i) (k, μ.rowLen i) : ℝ) = i - k := by
      rw [leg, colLen_addCell h, ite_eq_left rfl, Nat.add_sub_add_right, Nat.cast_sub hk'.le]
    have e6 : (leg μ (k, μ.rowLen i) : ℝ) = i - k - 1 := by
      rw [leg, colLen_rowLen h, Nat.cast_sub (by exact hk')]; push_cast; ring
    rw [e2, e3, e4, e5, e6]
    ring
  have h3 := prod_congr (rfl : range i = range i) h2
  rw [prod_mul_distrib, prod_mul_distrib] at h3
  rw [h1, colProd, colProd]
  linear_combination (∏ j ∈ range (μ.rowLen i), ((arm μ (i, j) : ℝ) + leg μ (i, j) * θ + β)) *
    (μ.rowLen i + β) * h3

lemma colProd_pos (hD : 0 < D) (h : Addable μ i) {β t : ℝ} (hβ : 0 < β) (ht : t ≤ 1) :
    0 < colProd D β μ i t := prod_pos fun k hk => by
  have h1 : (μ.rowLen i : ℝ) + 1 ≤ μ.rowLen k := by exact_mod_cast h k (mem_range.1 hk)
  have h2 : (k : ℝ) + 1 ≤ i := by exact_mod_cast mem_range.1 hk
  have h3 : 0 ≤ ((i : ℝ) - k - t) * D := mul_nonneg (by linarith) hD.le
  linarith

/-- The step of the induction: `⟨P_ν, P_ν⟩ H'(ν) H(μ) = ⟨P_μ, P_μ⟩ H'(μ) H(ν)`. -/
lemma normSq_step (hD : 0 < D) (h : Addable μ i) (hi : μ.colLen 0 ≤ i + 1)
    (ih : zForm (1 / D) (jackFun (1 / D) μ) (jackFun (1 / D) μ) = hookBO D μ / hookBO' D μ) :
    zForm (1 / D) (jackFun (1 / D) (addCell μ i)) (jackFun (1 / D) (addCell μ i)) =
      hookBO D (addCell μ i) / hookBO' D (addCell μ i) := by
  have hα : 0 < 1 / D := one_div_pos.2 hD
  have h1 := normSq_ratio hα h
  have h2 := sum_last hα h hi
  have h3 := weight_last hα h hi
  have h4 := jackEdge_eq hD h
  have h5 := hookProd_addCell D 1 h hi
  have h6 := hookProd_addCell D D h hi
  have h7 := pow_mul_hook hD μ
  have h8 := pow_mul_hook hD (addCell μ i)
  rw [card_addCell h, pow_succ] at h8
  change hookBO D (addCell μ i) * _ = hookBO D μ * _ * _ at h5
  change hookBO' D (addCell μ i) * _ = hookBO' D μ * _ * _ at h6
  have p1 := colProd_pos hD h one_pos (le_refl 1)
  have p2 := colProd_pos hD h one_pos zero_le_one
  have p3 := colProd_pos hD h hD (le_refl 1)
  have p4 := colProd_pos hD h hD zero_le_one
  have q1 := hookBO_pos hD μ
  have q2 := hookBO_pos hD (addCell μ i)
  have q3 := normSq_pos hα (addCell μ i)
  have q4 := hook_pos hD μ
  have q5 := hook_pos hD (addCell μ i)
  have q6 : (0 : ℝ) ≤ μ.rowLen i := Nat.cast_nonneg _
  have q7 : 0 < D ^ μ.card := pow_pos hD _
  -- the weight
  have e0 : yc (1 / D) μ i + i + 1 = (μ.rowLen i + D) / D := by rw [yc]; field_simp; ring
  have e0' : yc (1 / D) μ i + 1 / D - 1 + i + 1 = (μ.rowLen i + 1) / D := by
    rw [yc]; field_simp; ring
  have h9 : weight (1 / D) μ i = D / (μ.rowLen i + D) *
      (colProd D 1 μ i 1 / colProd D 1 μ i 0) := by
    rw [h3, lastG, colProd, colProd, ← prod_div_distrib]
    congr 1
    · rw [e0, sub_self, zero_add, one_div_div]
    · refine prod_congr rfl fun k hk => ?_
      have e1 : yc (1 / D) μ i - yc (1 / D) μ k + 1 =
          -(1 / D) * ((μ.rowLen k : ℝ) - μ.rowLen i - 1 + (i - k - 1) * D + 1) := by
        rw [yc, yc]; field_simp; ring
      have e2 : yc (1 / D) μ i - yc (1 / D) μ k =
          -(1 / D) * ((μ.rowLen k : ℝ) - μ.rowLen i - 1 + (i - k - 0) * D + 1) := by
        rw [yc, yc]; field_simp; ring
      rw [e1, e2, mul_div_mul_left _ _ (neg_ne_zero.2 hα.ne')]
  have h10 : lastG (1 / D) μ i (yc (1 / D) μ i + 1 / D - 1) = 1 / (μ.rowLen i + 1) *
      (colProd D D μ i 1 / colProd D D μ i 0) := by
    rw [lastG, colProd, colProd, ← prod_div_distrib]
    congr 1
    · rw [e0', show yc (1 / D) μ i + 1 / D - 1 - yc (1 / D) μ i + 1 = 1 / D by ring,
        div_div_div_cancel_right₀ hD.ne']
    · refine prod_congr rfl fun k hk => ?_
      have e1 : yc (1 / D) μ i + 1 / D - 1 - yc (1 / D) μ k + 1 =
          -(1 / D) * ((μ.rowLen k : ℝ) - μ.rowLen i - 1 + (i - k - 1) * D + D) := by
        rw [yc, yc]; field_simp; ring
      have e2 : yc (1 / D) μ i + 1 / D - 1 - yc (1 / D) μ k =
          -(1 / D) * ((μ.rowLen k : ℝ) - μ.rowLen i - 1 + (i - k - 0) * D + D) := by
        rw [yc, yc]; field_simp; ring
      rw [e1, e2, mul_div_mul_left _ _ (neg_ne_zero.2 hα.ne')]
  rw [h10] at h2
  obtain ⟨q1, q1'⟩ := q1
  obtain ⟨q2, q2'⟩ := q2
  have h11 : hook D (addCell μ i) / hook D μ =
      (μ.rowLen i + D) / D * (colProd D D μ i 0 / colProd D D μ i 1) := by
    have e1 : hook D μ = hookBO' D μ / D ^ μ.card := by rw [← h7]; field_simp
    have e2 : hook D (addCell μ i) = hookBO' D (addCell μ i) / (D ^ μ.card * D) := by
      rw [← h8]; field_simp
    rw [e1, e2, eq_div_of_mul_eq p3.ne' h6]
    field_simp
  rw [mul_div_assoc, h11] at h4
  have e3 := eq_div_of_mul_eq p1.ne' h5
  have e4 := eq_div_of_mul_eq p3.ne' h6
  set S := ∑ q ∈ range ((addCell μ i).colLen 0 + 1), weight (1 / D) (addCell μ i) q /
    (yc (1 / D) (addCell μ i) q - (yc (1 / D) μ i + 1 / D - 1)) ^ 2
  have e5 : S = D * (1 / (μ.rowLen i + 1) * (colProd D D μ i 1 / colProd D D μ i 0)) := by
    rw [← h2]; field_simp
  rw [h4, h9, ih, e5] at h1
  rw [e3, e4]
  set A := colProd D 1 μ i 1
  set A' := colProd D 1 μ i 0
  set B := colProd D D μ i 1
  set B' := colProd D D μ i 0
  set b : ℝ := (μ.rowLen i : ℝ)
  have q8 : 0 < b + D := by linarith
  have q9 : 0 < b + 1 := by linarith
  have q10 : (D / (b + D) * (A / A') * ((b + D) / D * (B' / B))) ^ 2 *
      (D * (1 / (b + 1) * (B / B'))) ≠ 0 := by positivity
  refine mul_left_cancel₀ q10 ?_
  rw [mul_right_comm, ← h1]
  field_simp

/-- A diagram that is not empty is a diagram with one more cell in the last row. -/
lemma exists_eq_addCell_last (h : ν ≠ ⊥) :
    ∃ μ i, Addable μ i ∧ μ.colLen 0 ≤ i + 1 ∧ ν = addCell μ i := by
  classical
  have h0 : 0 < ν.colLen 0 := YoungDiagram.mem_iff_lt_colLen.1 (zero_mem_of_ne_bot h)
  set a := ν.colLen 0 - 1 with ha
  have h1 : 0 < ν.rowLen a := YoungDiagram.mem_iff_lt_rowLen.1
    (YoungDiagram.mem_iff_lt_colLen.2 (by omega))
  set b := ν.rowLen a - 1 with hb
  have h2 : (a, b) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
  let μ : YoungDiagram :=
    { cells := ν.cells.erase (a, b)
      isLowerSet := by
        rintro ⟨c, d⟩ ⟨e, f⟩ hcd hab
        obtain ⟨h3, h4⟩ : e ≤ c ∧ f ≤ d := hcd
        rw [mem_coe, mem_erase, YoungDiagram.mem_cells] at hab ⊢
        refine ⟨fun h5 => hab.1 ?_, ν.up_left_mem h3 h4 hab.2⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
        have h6 : c < ν.colLen 0 := YoungDiagram.mem_iff_lt_colLen.1
          (ν.up_left_mem le_rfl (Nat.zero_le d) hab.2)
        obtain rfl : c = a := by omega
        have h7 := YoungDiagram.mem_iff_lt_rowLen.1 hab.2
        rw [show d = b by omega] }
  have h3 : ν ∈ covers μ := mem_covers.2 ⟨fun c hc => mem_of_mem_erase hc,
    (card_erase_add_one ((ν.mem_cells _).2 h2)).symm⟩
  obtain ⟨i, hi, h4⟩ := exists_of_mem_covers h3
  refine ⟨μ, i, hi, ?_, h4⟩
  rw [h4, mem_addCell hi] at h2
  have h5 : (a, b) ∉ μ := fun h5 => notMem_erase _ _ ((μ.mem_cells _).2 h5)
  have h6 : a = i := (Prod.mk.inj (h2.resolve_right h5)).1
  rw [← h6, ha, Nat.sub_add_cancel h0]
  refine le_of_forall_lt fun k hk => ?_
  exact YoungDiagram.mem_iff_lt_colLen.1
    (mem_of_mem_erase ((μ.mem_cells _).2 (YoungDiagram.mem_iff_lt_colLen.2 hk)))

/-- **The norm of the Jack symmetric functions**: `⟨P_μ, P_μ⟩ = H(μ, D) / H'(μ, D)`. -/
theorem normSq_jackFun (hD : 0 < D) (μ : YoungDiagram) :
    zForm (1 / D) (jackFun (1 / D) μ) (jackFun (1 / D) μ) = hookBO D μ / hookBO' D μ := by
  induction h : μ.card generalizing μ with
  | zero =>
    obtain rfl : μ = ⊥ := YoungDiagram.ext (card_eq_zero.1 h)
    have h1 := zForm_monomial (1 / D) 0 1 1
    rw [jackFun_bot (one_div_pos.2 hD)]
    simpa [zNorm, hookBO, hookBO'] using h1
  | succ n ih =>
    obtain ⟨κ, i, hi, h1, rfl⟩ := exists_eq_addCell_last (ν := μ) (by
      rintro rfl; exact absurd h (Nat.succ_ne_zero n).symm)
    rw [card_addCell hi, Nat.add_right_cancel_iff] at h
    exact normSq_step hD hi h1 (ih κ h)

end JackFunctions
