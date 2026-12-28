/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3: the spectral decomposition of the
Jack symmetric functions under the Lax operator.

Let `y_i = α μ_i - i` for the rows `i = 0, …, ℓ(μ)`, counted from 0; it is the content of the cell
that can be added in row `i`. By triangularity `∏_i (L - y_i)` kills `w^0 P_μ` (`nodal_jackFun`). So
`w^0 P_μ` is the sum of eigenvectors `v_i` (`vec`) with `L v_i = y_i v_i`, and `[w^0] v_i = c_i P_μ`
with weights `c_i ≥ 0` (`weight`). The generating function `∑ c_i / (z - y_i)` is a product over the
rows of `μ` (`genG_eq`), and it determines `μ` (`eq_of_genG`). It follows that the `P_μ` are
orthogonal to each other (`jackFun_orthogonal`) and form a basis of `Λ` (`span_jackFun`).
-/
import JackFunctions.Definition
import Mathlib.LinearAlgebra.Lagrange

namespace JackFunctions

open Finset MvPolynomial GindikinRank

variable {α : ℝ} {μ ν : YoungDiagram}

/-- The content `α μ_i - i` of the cell that can be added in row `i`. Rows are counted from 0. -/
def yc (α : ℝ) (μ : YoungDiagram) (i : ℕ) : ℝ := α * μ.rowLen i - i

lemma yc_strictAnti (hα : 0 < α) (μ : YoungDiagram) : StrictAnti (yc α μ) := fun i j h => by
  have h1 : (μ.rowLen j : ℝ) ≤ μ.rowLen i := by exact_mod_cast μ.rowLen_anti _ _ h.le
  have h2 : (i : ℝ) < j := by exact_mod_cast h
  have h3 := mul_le_mul_of_nonneg_left h1 hα.le
  rw [yc, yc]; linarith

lemma yc_of_le {i : ℕ} (h : μ.colLen 0 ≤ i) : yc α μ i = -i := by
  rw [yc, rowLen_eq_zero le_rfl h]; simp

/-! ### The minimal polynomial -/

/-- After the factors of the rows `i < k`, the leading coefficients of these rows are zero. -/
lemma lead_nodal {n : ℕ} (h : μ.colLen 0 ≤ n) {F : Polynomial SymF} (hF : F ∈ leW μ) (k : ℕ) :
    ∀ j < k, j < n →
      lead n μ j (Polynomial.aeval (lax α) (Lagrange.nodal (range k) (yc α μ)) F) = 0 := by
  induction k with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    intro j hj hjn
    set H := Polynomial.aeval (lax α) (Lagrange.nodal (range k) (yc α μ)) F with hH
    have h1 : Polynomial.aeval (lax α) (Lagrange.nodal (range (k + 1)) (yc α μ)) F =
        lax α H - yc α μ k • H := by
      rw [Lagrange.nodal_eq, prod_range_succ, mul_comm, map_mul, Module.End.mul_apply,
        ← Lagrange.nodal_eq, ← hH]
      simp [Module.algebraMap_end_apply]
    have hH1 : H ∈ leW μ := aeval_mem_suppW (downClosed_under _) α _ hF
    rw [h1, map_sub, map_smul, lead_lax α h hH1 hjn, smul_eq_mul, sum_eq_zero fun i hi =>
      ih i (by have := mem_range.1 hi; omega) (by have := mem_range.1 hi; omega), add_zero]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h2 | rfl
    · rw [ih j h2 hjn, mul_zero, mul_zero, sub_zero]
    · rw [yc, sub_self]

lemma aeval_nodal_mem (α : ℝ) {F : Polynomial SymF} (hF : F ∈ leW μ) : Polynomial.aeval (lax α)
    (Lagrange.nodal (range (μ.colLen 0 + 1)) (yc α μ)) F ∈ ltW μ := by
  refine mem_ltW_of_lead (aeval_mem_suppW (downClosed_under _) α _ hF) fun n i h hi => ?_
  rcases lt_or_ge i (μ.colLen 0 + 1) with h1 | h1
  · exact lead_nodal h hF _ i h1 hi
  · rw [lead_congr hi (show μ.colLen 0 < n by omega) (by
      rw [rowLen_eq_zero le_rfl (by omega : μ.colLen 0 ≤ i), rowLen_eq_zero le_rfl le_rfl])]
    exact lead_nodal h hF _ _ (Nat.lt_succ_self _) (by omega)

/-- `∏_{i ≤ ℓ(μ)} (L - y_i) w^0 P_μ = 0`. -/
theorem nodal_jackFun (hα : 0 < α) (μ : YoungDiagram) : Polynomial.aeval (lax α)
    (Lagrange.nodal (range (μ.colLen 0 + 1)) (yc α μ)) (Polynomial.C (jackFun α μ)) = 0 := by
  refine wForm_self_eq_zero hα ?_
  rw [lax_aeval_symm, wForm_C]
  exact zForm_jackFun_of_mem_ltW hα (coeff_zero_mem_suppW
    (aeval_mem_suppW (downClosed_sUnder _) α _ (aeval_nodal_mem α (C_jackFun_mem hα μ))))

/-- `P_μ` is an eigenvector of every operator `[w^0] q(L) w^0`. -/
theorem ham_jackFun (hα : 0 < α) (q : Polynomial ℝ) (μ : YoungDiagram) :
    ham α q (jackFun α μ) = mCoeff μ (ham α q (jackFun α μ)) • jackFun α μ := by
  set P := jackFun α μ
  set c := mCoeff μ (ham α q P)
  have h1 : Polynomial.C (ham α q P - c • P) ∈ ltW μ := by
    refine C_mem_ltW ?_ ?_
    · rw [map_sub, ← Polynomial.smul_C]
      exact Submodule.sub_mem _ (coeff_zero_mem_suppW
        (aeval_mem_suppW (downClosed_under _) α q (C_jackFun_mem hα μ)))
        (Submodule.smul_mem _ _ (C_jackFun_mem hα μ))
    · rw [map_sub, map_smul, mCoeff_jackFun_self hα, smul_eq_mul, mul_one, sub_self]
  refine sub_eq_zero.1 (zForm_self_eq_zero hα ?_)
  conv_lhs => rw [map_sub, map_smul]
  rw [zForm_comm α _ P, zForm_jackFun_of_mem_ltW hα h1, smul_zero, sub_zero, ← ham_symm, zForm_comm]
  exact zForm_jackFun_of_mem_ltW hα (coeff_zero_mem_suppW
    (aeval_mem_suppW (downClosed_sUnder _) α q h1))

/-! ### The eigenvectors -/

/-- The component of `w^0 P_μ` in the eigenspace of `L` for `y_i`. -/
noncomputable def vec (α : ℝ) (μ : YoungDiagram) (i : ℕ) : Polynomial SymF :=
  Polynomial.aeval (lax α) (Lagrange.basis (range (μ.colLen 0 + 1)) (yc α μ) i)
    (Polynomial.C (jackFun α μ))

/-- The weight `c_i` with `[w^0] v_i = c_i P_μ`. -/
noncomputable def weight (α : ℝ) (μ : YoungDiagram) (i : ℕ) : ℝ := mCoeff μ ((vec α μ i).coeff 0)

lemma yc_injOn (hα : 0 < α) (μ : YoungDiagram) (s : Set ℕ) : Set.InjOn (yc α μ) s :=
  (yc_strictAnti hα μ).injective.injOn

lemma sum_vec (hα : 0 < α) (μ : YoungDiagram) :
    ∑ i ∈ range (μ.colLen 0 + 1), vec α μ i = Polynomial.C (jackFun α μ) := by
  have h := Lagrange.sum_basis (yc_injOn hα μ (range (μ.colLen 0 + 1))) ⟨0, by simp⟩
  have h1 := congrArg (fun q => Polynomial.aeval (lax α) q (Polynomial.C (jackFun α μ))) h
  simp only [map_sum, map_one, Module.End.one_apply] at h1
  exact (LinearMap.sum_apply _ (fun i => Polynomial.aeval (lax α)
    (Lagrange.basis (range (μ.colLen 0 + 1)) (yc α μ) i)) _).symm.trans h1

lemma coeff_zero_vec (hα : 0 < α) (μ : YoungDiagram) (i : ℕ) :
    (vec α μ i).coeff 0 = weight α μ i • jackFun α μ := ham_jackFun hα _ μ

/-- `L v_i = y_i v_i`. -/
theorem lax_vec (hα : 0 < α) {i : ℕ} (hi : i ∈ range (μ.colLen 0 + 1)) :
    lax α (vec α μ i) = yc α μ i • vec α μ i := by
  have h1 : (Polynomial.X - Polynomial.C (yc α μ i)) *
      Lagrange.basis (range (μ.colLen 0 + 1)) (yc α μ) i =
      Polynomial.C (Lagrange.nodalWeight (range (μ.colLen 0 + 1)) (yc α μ) i) *
        Lagrange.nodal (range (μ.colLen 0 + 1)) (yc α μ) := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi, ← Lagrange.nodal_erase_eq_nodal_div hi,
      Lagrange.nodal_eq_mul_nodal_erase hi]
    ring
  have h2 := congrArg (fun q => Polynomial.aeval (lax α) q (Polynomial.C (jackFun α μ))) h1
  simp only [map_mul, Module.End.mul_apply, nodal_jackFun hα, map_zero, map_sub,
    Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
    Module.algebraMap_end_apply] at h2
  exact sub_eq_zero.1 h2

lemma aeval_of_eigen {F : Polynomial SymF} {y : ℝ} (h : lax α F = y • F) (q : Polynomial ℝ) :
    Polynomial.aeval (lax α) q F = q.eval y • F := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
  | monomial m a =>
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      Polynomial.eval_monomial, mul_smul]
    congr 1
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]

lemma wForm_vec (hα : 0 < α) {i j : ℕ} (hi : i ∈ range (μ.colLen 0 + 1))
    (hj : j ∈ range (μ.colLen 0 + 1)) (h : i ≠ j) : wForm α (vec α μ i) (vec α μ j) = 0 := by
  have h1 := lax_symm α (vec α μ i) (vec α μ j)
  rw [lax_vec hα hi, lax_vec hα hj, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
    smul_eq_mul] at h1
  have h2 : yc α μ i - yc α μ j ≠ 0 :=
    sub_ne_zero.2 fun h3 => h ((yc_strictAnti hα μ).injective h3)
  exact (mul_eq_zero.1 (show (yc α μ i - yc α μ j) * _ = 0 by linear_combination h1)).resolve_left
    h2

/-- `‖v_i‖² = c_i ‖P_μ‖²`. -/
lemma wForm_vec_self (hα : 0 < α) {i : ℕ} (hi : i ∈ range (μ.colLen 0 + 1)) :
    wForm α (vec α μ i) (vec α μ i) =
      weight α μ i * zForm α (jackFun α μ) (jackFun α μ) := by
  have h1 : wForm α (vec α μ i) (Polynomial.C (jackFun α μ)) =
      weight α μ i * zForm α (jackFun α μ) (jackFun α μ) := by
    rw [wForm_comm, wForm_C, coeff_zero_vec hα, map_smul, smul_eq_mul]
  rw [← h1, ← sum_vec hα μ, map_sum]
  exact (sum_eq_single_of_mem i hi fun j hj hne => wForm_vec hα hi hj hne.symm).symm

lemma jackFun_ne_zero (hα : 0 < α) (μ : YoungDiagram) : jackFun α μ ≠ 0 := fun h => by
  have h1 := mCoeff_jackFun_self hα μ
  rw [h, map_zero] at h1
  exact zero_ne_one h1

lemma normSq_pos (hα : 0 < α) (μ : YoungDiagram) : 0 < zForm α (jackFun α μ) (jackFun α μ) :=
  zForm_self_pos hα (jackFun_ne_zero hα μ)

lemma weight_nonneg (hα : 0 < α) {i : ℕ} (hi : i ∈ range (μ.colLen 0 + 1)) :
    0 ≤ weight α μ i := by
  have h1 := wForm_self_nonneg hα (vec α μ i)
  rw [wForm_vec_self hα hi] at h1
  exact nonneg_of_mul_nonneg_left h1 (normSq_pos hα μ)

lemma vec_eq_zero (hα : 0 < α) {i : ℕ} (hi : i ∈ range (μ.colLen 0 + 1))
    (h : weight α μ i = 0) : vec α μ i = 0 :=
  wForm_self_eq_zero hα (by rw [wForm_vec_self hα hi, h, zero_mul])

lemma aeval_C_jackFun (hα : 0 < α) (q : Polynomial ℝ) (μ : YoungDiagram) :
    Polynomial.aeval (lax α) q (Polynomial.C (jackFun α μ)) =
      ∑ i ∈ range (μ.colLen 0 + 1), q.eval (yc α μ i) • vec α μ i := by
  rw [← sum_vec hα μ, map_sum]
  exact sum_congr rfl fun i hi => aeval_of_eigen (lax_vec hα hi) q

/-- `[w^0] q(L) w^0 P_μ = (∑_i c_i q(y_i)) P_μ`. -/
theorem ham_jackFun_eq (hα : 0 < α) (q : Polynomial ℝ) (μ : YoungDiagram) :
    ham α q (jackFun α μ) =
      (∑ i ∈ range (μ.colLen 0 + 1), weight α μ i * q.eval (yc α μ i)) • jackFun α μ := by
  rw [ham_apply, aeval_C_jackFun hα, Polynomial.finsetSum_coeff, sum_smul]
  exact sum_congr rfl fun i _ => by
    rw [Polynomial.coeff_smul, coeff_zero_vec hα, smul_smul, mul_comm]

lemma smul_jackFun_injective (hα : 0 < α) {a b : ℝ} (h : a • jackFun α μ = b • jackFun α μ) :
    a = b := by
  have h1 := congrArg (mCoeff μ) h
  rwa [map_smul, map_smul, mCoeff_jackFun_self hα, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one] at h1

/-- `∑_i c_i = 1`. -/
theorem sum_weight (hα : 0 < α) (μ : YoungDiagram) :
    ∑ i ∈ range (μ.colLen 0 + 1), weight α μ i = 1 := by
  have h := ham_jackFun_eq hα 1 μ
  simp only [Polynomial.eval_one, mul_one] at h
  rw [ham_apply, map_one, Module.End.one_apply, Polynomial.coeff_C_zero] at h
  exact (smul_jackFun_injective hα (by rw [one_smul]; exact h)).symm

/-- `∑_i c_i y_i = 0`. -/
theorem sum_weight_mul_yc (hα : 0 < α) (μ : YoungDiagram) :
    ∑ i ∈ range (μ.colLen 0 + 1), weight α μ i * yc α μ i = 0 := by
  have h := ham_jackFun_eq hα Polynomial.X μ
  simp only [Polynomial.eval_X] at h
  rw [ham_apply, Polynomial.aeval_X, coeff_zero_lax_C] at h
  exact (smul_jackFun_injective hα (by rw [zero_smul]; exact h)).symm

/-! ### The generating function of the weights -/

/-- `G_μ(z) = ∑_i c_i / (z - y_i)`. -/
noncomputable def genG (α : ℝ) (μ : YoungDiagram) (z : ℝ) : ℝ :=
  ∑ i ∈ range (μ.colLen 0 + 1), weight α μ i / (z - yc α μ i)

/-- `G_μ(z) = (z + ℓ)⁻¹ ∏_{j < ℓ} (z - y_j + 1) / (z - y_j)` with `ℓ = ℓ(μ)`. -/
theorem genG_eq (hα : 0 < α) (μ : YoungDiagram) {z : ℝ}
    (hz : ∀ i ∈ range (μ.colLen 0 + 1), z ≠ yc α μ i) : genG α μ z =
      (∏ j ∈ range (μ.colLen 0), (z - yc α μ j + 1) / (z - yc α μ j)) / (z + μ.colLen 0) := by
  set l := μ.colLen 0 with hl
  set u : Polynomial SymF := ∑ i ∈ range (l + 1), (yc α μ i - z)⁻¹ • vec α μ i with hu
  have hne : ∀ i ∈ range (l + 1), yc α μ i - z ≠ 0 := fun i hi => sub_ne_zero.2 (hz i hi).symm
  -- `u` solves `(L - z) u = P_μ`
  have h1 : lax α u - z • u = Polynomial.C (jackFun α μ) := by
    rw [← sum_vec hα μ, hu, map_sum, smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [map_smul, lax_vec hα hi, smul_comm z, ← smul_sub, ← sub_smul, smul_smul,
      inv_mul_cancel₀ (hne i hi), one_smul]
  have h2 : u ∈ leW μ := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (aeval_mem_suppW (downClosed_under _) α _ (C_jackFun_mem hα μ))
  -- the leading coefficients of this equation
  have h3 : ∀ j < l + 1, (yc α μ j - z) * lead (l + 1) μ j u +
      ∑ i ∈ range j, lead (l + 1) μ i u = 1 := fun j hj => by
    have h4 := congrArg (lead (l + 1) μ j) h1
    rw [map_sub, map_smul, lead_lax α (Nat.le_succ _) h2 hj, lead_C hj (Nat.le_succ _),
      mCoeff_jackFun_self hα, smul_eq_mul] at h4
    rw [yc]; linear_combination h4
  have h5 : ∀ j ≤ l, 1 - ∑ i ∈ range j, lead (l + 1) μ i u =
      ∏ i ∈ range j, (z - yc α μ i + 1) / (z - yc α μ i) := fun j => by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h6 := h3 j (by omega)
      have h7 := hne j (mem_range.2 (by omega))
      have h8 : z - yc α μ j ≠ 0 := fun h => h7 (by linarith)
      rw [prod_range_succ, ← ih (by omega), sum_range_succ, mul_div_assoc', eq_div_iff h8]
      linear_combination h6
  -- the row `l` is empty, so its coefficient is the one of `[w^0] u`
  have h9 : lead (l + 1) μ l u = ∑ i ∈ range (l + 1), (yc α μ i - z)⁻¹ * weight α μ i := by
    rw [lead_of_lt (Nat.lt_succ_self l), coeff_mark_of_eq_zero (rowLen_eq_zero le_rfl le_rfl),
      coeff_toVars _ (tail_expo (Nat.le_succ _)), hu, Polynomial.finsetSum_coeff, map_sum]
    exact sum_congr rfl fun i _ => by rw [Polynomial.coeff_smul, map_smul, smul_eq_mul, weight]
  have h10 := h3 l (Nat.lt_succ_self l)
  have h11 : yc α μ l = -l := yc_of_le le_rfl
  have h12 : z + l ≠ 0 := fun h => hne l (mem_range.2 (Nat.lt_succ_self l)) (by
    rw [h11]; linarith)
  have h13 : genG α μ z = -lead (l + 1) μ l u := by
    rw [genG, h9, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← neg_sub z, inv_neg, div_eq_mul_inv]; ring
  rw [h13, ← h5 l le_rfl, eq_div_iff h12]
  rw [h11] at h10
  linear_combination h10

/-- The poles of `G_μ` and of the factors of the empty rows below `m`. -/
noncomputable def poles (α : ℝ) (μ : YoungDiagram) (m : ℕ) : Finset ℝ :=
  (range (m + 1)).image (yc α μ)

lemma ne_of_notMem_poles {m i : ℕ} {z : ℝ} (hz : z ∉ poles α μ m) (hi : i ≤ m) :
    z - yc α μ i ≠ 0 :=
  sub_ne_zero.2 fun h => hz (mem_image.2 ⟨i, mem_range.2 (Nat.lt_succ_of_le hi), h.symm⟩)

/-- The product formula for `G_μ` with any number `m ≥ ℓ(μ)` of rows. -/
theorem genG_eq_of_le (hα : 0 < α) {m : ℕ} (hm : μ.colLen 0 ≤ m) {z : ℝ}
    (hz : z ∉ poles α μ m) : genG α μ z =
      (∏ j ∈ range m, (z - yc α μ j + 1) / (z - yc α μ j)) / (z + m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => exact genG_eq hα μ fun i hi =>
      sub_ne_zero.1 (ne_of_notMem_poles hz (Nat.lt_succ_iff.1 (mem_range.1 hi)))
  | succ d ih =>
    have h1 := ne_of_notMem_poles hz (Nat.le_succ (μ.colLen 0 + d))
    have h2 := ne_of_notMem_poles hz (le_refl (μ.colLen 0 + d + 1))
    rw [yc_of_le (by omega)] at h1 h2
    push_cast at h1 h2
    rw [ih (Nat.le_add_right _ _) fun h => hz (image_subset_image (range_subset_range.2
      (by omega)) h), ← add_assoc, prod_range_succ, yc_of_le (Nat.le_add_right _ _)]
    push_cast
    have h3 : z + ((μ.colLen 0 : ℝ) + d) ≠ 0 := fun h => h1 (by linarith)
    have h4 : z + ((μ.colLen 0 : ℝ) + d + 1) ≠ 0 := fun h => h2 (by linarith)
    have h5 : z - -((μ.colLen 0 : ℝ) + d) ≠ 0 := h1
    rw [div_eq_div_iff h3 h4]
    field_simp
    ring

/-! ### The weights -/

/-- `c_i ∏_{j ≠ i} (y_i - y_j) = ∏_{j < ℓ} (y_i - y_j + 1)`. -/
theorem weight_mul_prod (hα : 0 < α) (μ : YoungDiagram) {i : ℕ}
    (hi : i ∈ range (μ.colLen 0 + 1)) :
    weight α μ i * ∏ j ∈ (range (μ.colLen 0 + 1)).erase i, (yc α μ i - yc α μ j) =
      ∏ j ∈ range (μ.colLen 0), (yc α μ i - yc α μ j + 1) := by
  set l := μ.colLen 0
  set p : Polynomial ℝ := ∑ i ∈ range (l + 1), Polynomial.C (weight α μ i) *
    ∏ j ∈ (range (l + 1)).erase i, (Polynomial.X - Polynomial.C (yc α μ j)) with hp
  set q : Polynomial ℝ := ∏ j ∈ range l, (Polynomial.X - Polynomial.C (yc α μ j) + 1) with hq
  have h1 : p = q := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((poles α μ l).finite_toSet.infinite_compl.mono fun z hz => ?_)
    have hz' : z ∉ poles α μ l := fun h => hz h
    have h2 : ∀ i ∈ range (l + 1), z - yc α μ i ≠ 0 := fun i hi =>
      ne_of_notMem_poles hz' (Nat.lt_succ_iff.1 (mem_range.1 hi))
    have h3 : genG α μ z * ∏ j ∈ range (l + 1), (z - yc α μ j) = p.eval z := by
      rw [genG, sum_mul, hp, Polynomial.eval_finsetSum]
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_prod_erase _ _ hi, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        ← mul_assoc, div_mul_cancel₀ _ (h2 i hi)]
      simp
    have h4 : genG α μ z * ∏ j ∈ range (l + 1), (z - yc α μ j) = q.eval z := by
      have h5 : yc α μ l = -l := yc_of_le le_rfl
      have h6 : z + l ≠ 0 := by
        have := h2 l (mem_range.2 (Nat.lt_succ_self l))
        rw [h5] at this; intro h; exact this (by linarith)
      rw [genG_eq_of_le hα (m := l) le_rfl hz', prod_range_succ, h5, sub_neg_eq_add,
        prod_div_distrib, hq, Polynomial.eval_prod]
      have h7 : ∏ j ∈ range l, (z - yc α μ j) ≠ 0 := prod_ne_zero_iff.2 fun j hj =>
        h2 j (mem_range.2 (by have := mem_range.1 hj; omega))
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_one]
      field_simp
    exact h3.symm.trans h4
  have h8 := congrArg (Polynomial.eval (yc α μ i)) h1
  rw [hp, hq, Polynomial.eval_finsetSum, Polynomial.eval_prod, sum_eq_single_of_mem i hi
    fun k hk hne => ?_] at h8
  · simpa [Polynomial.eval_prod] using h8
  · rw [Polynomial.eval_mul, Polynomial.eval_prod, prod_eq_zero (mem_erase.2 ⟨hne.symm, hi⟩),
      mul_zero]
    simp

/-- A cell can be added in row `i`: the rows above are longer. -/
def Addable (μ : YoungDiagram) (i : ℕ) : Prop := ∀ k < i, μ.rowLen i < μ.rowLen k

lemma Addable.mem_range {i : ℕ} (h : Addable μ i) : i ∈ range (μ.colLen 0 + 1) := by
  refine Finset.mem_range.2 (Nat.lt_succ_of_le (not_lt.1 fun h1 => ?_))
  have h2 := h _ h1
  rw [rowLen_eq_zero le_rfl (le_refl (μ.colLen 0))] at h2
  exact Nat.not_lt_zero _ h2

lemma prod_yc_ne_zero (hα : 0 < α) (μ : YoungDiagram) (i : ℕ) (s : Finset ℕ) :
    ∏ j ∈ s.erase i, (yc α μ i - yc α μ j) ≠ 0 :=
  prod_ne_zero_iff.2 fun _ hj => sub_ne_zero.2 fun h =>
    ne_of_mem_erase hj ((yc_strictAnti hα μ).injective h).symm

/-- The weight of a row in which a cell can be added is positive. -/
theorem weight_pos (hα : 0 < α) {i : ℕ} (h : Addable μ i) : 0 < weight α μ i := by
  refine lt_of_le_of_ne (weight_nonneg hα h.mem_range) fun h1 => ?_
  have h2 := weight_mul_prod hα μ h.mem_range
  rw [← h1, zero_mul, eq_comm, prod_eq_zero_iff] at h2
  obtain ⟨j, -, h3⟩ := h2
  rw [yc, yc] at h3
  rcases le_or_gt i j with h4 | h4
  · have h5 : (μ.rowLen j : ℝ) ≤ μ.rowLen i := by exact_mod_cast μ.rowLen_anti _ _ h4
    have h6 : (i : ℝ) ≤ j := by exact_mod_cast h4
    have h7 := mul_le_mul_of_nonneg_left h5 hα.le
    linarith
  · have h5 : (μ.rowLen i : ℝ) + 1 ≤ μ.rowLen j := by exact_mod_cast h j h4
    have h6 : (j : ℝ) + 1 ≤ i := by exact_mod_cast h4
    have h7 := mul_le_mul_of_nonneg_left h5 hα.le
    linarith

/-- The other rows have weight zero. -/
theorem weight_eq_zero (hα : 0 < α) {i : ℕ} (hi : i ∈ range (μ.colLen 0 + 1))
    (h : ¬ Addable μ i) : weight α μ i = 0 := by
  obtain ⟨k, hk, h1⟩ : ∃ k < i, μ.rowLen k ≤ μ.rowLen i := by
    simpa only [Addable, not_forall, not_lt, exists_prop] using h
  have h2 : μ.rowLen (i - 1) = μ.rowLen i :=
    le_antisymm ((μ.rowLen_anti _ _ (by omega)).trans h1) (μ.rowLen_anti _ _ (by omega))
  have h3 := weight_mul_prod hα μ hi
  have h4 : ((i - 1 : ℕ) : ℝ) = i - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [prod_eq_zero (Finset.mem_range.2 (show i - 1 < μ.colLen 0 by
    have := Finset.mem_range.1 hi; omega)) (by rw [yc, yc, h2, h4]; ring)] at h3
  exact (mul_eq_zero.1 h3).resolve_right (prod_yc_ne_zero hα μ i _)

lemma weight_pos_iff (hα : 0 < α) {i : ℕ} (hi : i ∈ range (μ.colLen 0 + 1)) :
    weight α μ i ≠ 0 ↔ Addable μ i :=
  ⟨fun h => by_contra fun h1 => h (weight_eq_zero hα hi h1), fun h => (weight_pos hα h).ne'⟩

/-! ### The generating function determines the diagram -/

/-- The factors of the rows from `j` on do not agree if the first of the poles are different. -/
lemma prod_ne_of_lt {y y' : ℕ → ℝ} (hy : StrictAnti y) (hy' : StrictAnti y') {j m : ℕ}
    (hj : j < m) (h : y' j < y j) :
    (∏ i ∈ Ico j m, (y j - y i + 1)) * ∏ i ∈ Ico j m, (y j - y' i) ≠
      (∏ i ∈ Ico j m, (y j - y' i + 1)) * ∏ i ∈ Ico j m, (y j - y i) := by
  have h1 : ∏ i ∈ Ico j m, (y j - y i) = 0 :=
    prod_eq_zero (mem_Ico.2 ⟨le_rfl, hj⟩) (sub_self (y j))
  rw [h1, mul_zero]
  refine mul_ne_zero (prod_ne_zero_iff.2 fun i hi => ?_) (prod_ne_zero_iff.2 fun i hi => ?_)
  · have := hy.antitone (mem_Ico.1 hi).1
    exact (by linarith : 0 < y j - y i + 1).ne'
  · have := hy'.antitone (mem_Ico.1 hi).1
    exact (by linarith : 0 < y j - y' i).ne'

/-- A strictly decreasing sequence is determined by the products
`∏_{j < m} (z - y_j + 1) / (z - y_j)`. -/
lemma eq_of_prod_eq {y y' : ℕ → ℝ} (hy : StrictAnti y) (hy' : StrictAnti y') {m : ℕ}
    (S : Finset ℝ) (h : ∀ z ∉ S, (∏ i ∈ range m, (z - y i + 1)) * ∏ i ∈ range m, (z - y' i) =
      (∏ i ∈ range m, (z - y' i + 1)) * ∏ i ∈ range m, (z - y i)) :
    ∀ j < m, y j = y' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    set p : (ℕ → ℝ) → Finset ℕ → Polynomial ℝ := fun y s =>
      ∏ i ∈ s, (Polynomial.X - Polynomial.C (y i) + 1) with hp
    set q : (ℕ → ℝ) → Finset ℕ → Polynomial ℝ := fun y s =>
      ∏ i ∈ s, (Polynomial.X - Polynomial.C (y i)) with hq
    have hp1 : ∀ y s z, (p y s).eval z = ∏ i ∈ s, (z - y i + 1) := fun y s z => by
      simp [hp, Polynomial.eval_prod]
    have hq1 : ∀ y s z, (q y s).eval z = ∏ i ∈ s, (z - y i) := fun y s z => by
      simp [hq, Polynomial.eval_prod]
    have h1 : p y (range m) * q y' (range m) = p y' (range m) * q y (range m) := by
      refine Polynomial.eq_of_infinite_eval_eq _ _ (S.finite_toSet.infinite_compl.mono
        fun z hz => ?_)
      change Polynomial.eval z _ = Polynomial.eval z _
      rw [Polynomial.eval_mul, Polynomial.eval_mul, hp1, hp1, hq1, hq1]
      exact h z fun h2 => hz h2
    have h2 : p y (range j) = p y' (range j) := prod_congr rfl fun i hi => by
      rw [ih i (mem_range.1 hi) ((mem_range.1 hi).trans hj)]
    have h3 : q y (range j) = q y' (range j) := prod_congr rfl fun i hi => by
      rw [ih i (mem_range.1 hi) ((mem_range.1 hi).trans hj)]
    have h4 : p y' (range j) * q y' (range j) ≠ 0 := by
      refine mul_ne_zero (prod_ne_zero_iff.2 fun i _ => ?_) (prod_ne_zero_iff.2 fun i _ =>
        Polynomial.X_sub_C_ne_zero _)
      rw [show (Polynomial.X - Polynomial.C (y' i) + 1 : Polynomial ℝ) =
        Polynomial.X - Polynomial.C (y' i - 1) by rw [map_sub, map_one]; ring]
      exact Polynomial.X_sub_C_ne_zero _
    have h5 : ∀ y, p y (range m) = p y (range j) * p y (Ico j m) := fun y =>
      (prod_range_mul_prod_Ico _ hj.le).symm
    have h6 : ∀ y, q y (range m) = q y (range j) * q y (Ico j m) := fun y =>
      (prod_range_mul_prod_Ico _ hj.le).symm
    have h7 : p y (Ico j m) * q y' (Ico j m) = p y' (Ico j m) * q y (Ico j m) := by
      refine mul_left_cancel₀ h4 ?_
      rw [h5, h5, h6, h6, h2, h3] at h1
      linear_combination h1
    have h8 : ∀ z, (∏ i ∈ Ico j m, (z - y i + 1)) * ∏ i ∈ Ico j m, (z - y' i) =
        (∏ i ∈ Ico j m, (z - y' i + 1)) * ∏ i ∈ Ico j m, (z - y i) := fun z => by
      rw [← hp1, ← hp1, ← hq1, ← hq1, ← Polynomial.eval_mul, ← Polynomial.eval_mul, h7]
    rcases lt_trichotomy (y j) (y' j) with h9 | h9 | h9
    · exact absurd (h8 _).symm (prod_ne_of_lt hy' hy hj h9)
    · exact h9
    · exact absurd (h8 _) (prod_ne_of_lt hy hy' hj h9)

/-- `G_μ` determines `μ`. -/
theorem eq_of_genG (hα : 0 < α) (S : Finset ℝ) (h : ∀ z ∉ S, genG α μ z = genG α ν z) :
    μ = ν := by
  classical
  set m := max (μ.colLen 0) (ν.colLen 0)
  have h1 : ∀ j < m, yc α μ j = yc α ν j := by
    refine eq_of_prod_eq (yc_strictAnti hα μ) (yc_strictAnti hα ν)
      (S ∪ (poles α μ m ∪ poles α ν m)) fun z hz => ?_
    rw [notMem_union, notMem_union] at hz
    have h2 := h z hz.1
    have h3 : z + m ≠ 0 := by
      have := ne_of_notMem_poles hz.2.1 le_rfl
      rwa [yc_of_le (le_max_left _ _), sub_neg_eq_add] at this
    have h4 : ∏ j ∈ range m, (z - yc α μ j) ≠ 0 := prod_ne_zero_iff.2 fun j hj =>
      ne_of_notMem_poles hz.2.1 (mem_range.1 hj).le
    have h5 : ∏ j ∈ range m, (z - yc α ν j) ≠ 0 := prod_ne_zero_iff.2 fun j hj =>
      ne_of_notMem_poles hz.2.2 (mem_range.1 hj).le
    rw [genG_eq_of_le hα (le_max_left _ _) hz.2.1, genG_eq_of_le hα (le_max_right _ _) hz.2.2,
      prod_div_distrib, prod_div_distrib, div_left_inj' h3, div_eq_div_iff h4 h5] at h2
    exact h2
  refine ext_rowLen (le_max_left _ _) (le_max_right _ _) fun j hj => ?_
  have h2 := h1 j hj
  rw [yc, yc, sub_left_inj, mul_right_inj' hα.ne'] at h2
  exact_mod_cast h2

/-! ### Orthogonality and the basis -/

/-- Two diagrams with the same eigenvalues of all operators `[w^0] q(L) w^0` are equal. -/
theorem eq_of_eigenvalues (hα : 0 < α)
    (h : ∀ q : Polynomial ℝ, ∑ i ∈ range (μ.colLen 0 + 1), weight α μ i * q.eval (yc α μ i) =
      ∑ i ∈ range (ν.colLen 0 + 1), weight α ν i * q.eval (yc α ν i)) : μ = ν := by
  classical
  set S := poles α μ (μ.colLen 0) ∪ poles α ν (ν.colLen 0)
  refine eq_of_genG hα S fun z _ => ?_
  have h1 := h (Lagrange.interpolate S id fun x => (z - x)⁻¹)
  have h2 : ∀ x ∈ S, (Lagrange.interpolate S id fun x => (z - x)⁻¹).eval x = (z - x)⁻¹ :=
    fun x hx => Lagrange.eval_interpolate_at_node _ Function.injective_id.injOn hx
  rw [genG, genG]
  simp only [div_eq_mul_inv]
  convert h1 using 1 <;> refine sum_congr rfl fun i hi => ?_
  · rw [h2 _ (mem_union_left _ (mem_image_of_mem _ hi))]
  · rw [h2 _ (mem_union_right _ (mem_image_of_mem _ hi))]

/-- The Jack symmetric functions are orthogonal to each other. -/
theorem jackFun_orthogonal (hα : 0 < α) (h : μ ≠ ν) :
    zForm α (jackFun α μ) (jackFun α ν) = 0 := by
  by_contra h1
  refine h (eq_of_eigenvalues hα fun q => ?_)
  have h2 := ham_symm α q (jackFun α μ) (jackFun α ν)
  rw [ham_jackFun_eq hα, ham_jackFun_eq hα, map_smul, map_smul, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul] at h2
  exact mul_right_cancel₀ h1 h2

/-- The Jack symmetric functions span `Λ`. -/
theorem span_jackFun (hα : 0 < α) : Submodule.span ℝ (Set.range (jackFun α)) = ⊤ := by
  rw [eq_top_iff, ← span_mFun, Submodule.span_le]
  rintro _ ⟨μ, rfl⟩
  induction h : level μ using Nat.strong_induction_on generalizing μ with
  | _ k ih =>
    obtain ⟨c, hc⟩ := (isJackFun_jackFun hα μ).triangular
    rw [SetLike.mem_coe, eq_sub_iff_add_eq.2 hc.symm]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨μ, rfl⟩)
      (Submodule.sum_mem _ fun ν hν => Submodule.smul_mem _ _ ?_)
    exact ih _ (h ▸ level_lt (mem_lowerSet_iff.1 hν)) ν rfl

/-- A symmetric function that is orthogonal to all Jack symmetric functions is zero. -/
lemma eq_zero_of_forall_jackFun (hα : 0 < α) {f : SymF} (h : ∀ ν, zForm α f (jackFun α ν) = 0) :
    f = 0 := by
  refine zForm_self_eq_zero hα ?_
  have h1 : Submodule.span ℝ (Set.range (jackFun α)) ≤ LinearMap.ker (zForm α f) :=
    Submodule.span_le.2 (by rintro _ ⟨ν, rfl⟩; exact h ν)
  exact h1 (span_jackFun hα ▸ Submodule.mem_top)

end JackFunctions
