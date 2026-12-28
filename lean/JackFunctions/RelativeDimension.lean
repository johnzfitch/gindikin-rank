/-
"The Barnes--Gindikin Symbol at Fractional Rank", proof of Theorem 12.3: the quotients `dim(μ, ν) /
dim(ν)` for large diagrams `ν`.

On the Young graph with Jack edge multiplicities let `dim(μ, ν)` be the coefficient of `P_ν` in
`p_1^{|ν| - |μ|} P_μ`, and `dim(ν)` the one in `p_1^{|ν|}`. The linear functional `f ↦ [P_ν]
(p_1^{|ν| - m} f) / dim(ν)` (`relDim`) has the value `dim(μ, ν) / dim(ν)` at `f = P_μ` with `|μ| =
m`. It is bounded on every `f`, uniformly in `ν`, because the edge multiplicities are positive
(`exists_relDim_le`).

The main result is `tendsto_relDim_X_mul`: if `|ν|` tends to infinity, then the functional
multiplies `p_{k+1} f` by the number `h_{k+2}(ν) / (α |ν|)^{k+1}`, where `h_k(ν)` is the eigenvalue
of the symmetric operator `[w^0] L^k w^0` on `P_ν`. The reason is that for large `N` the leading
term of `[w^0] L^{k+2} w^0 (p_1^N f)` is `α^{k+1} N^{k+1} p_1^{N-k-1} p_{k+1} f` (`exists_ham_pow`).
This takes the place of the shifted Jack polynomials in the paper of Kerov, Okounkov and Olshanski
(*The boundary of the Young graph with Jack edge multiplicities*, 1998).
-/
import JackFunctions.TransitionMoments
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecificLimits.Basic

namespace JackFunctions

open Finset MvPolynomial GindikinRank Filter Topology

variable {α : ℝ} {μ ν κ : YoungDiagram} {m n : ℕ} {f g : SymF}

/-! ### Expansion in the Jack functions -/

/-- The diagrams with `n` cells. -/
noncomputable def diagN (n : ℕ) : Finset YoungDiagram :=
  (finite_card_le n).toFinset.filter fun μ => μ.card = n

lemma mem_diagN : μ ∈ diagN n ↔ μ.card = n := by
  simp only [diagN, mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  exact fun h => h.le

/-- The coefficient of `P_ν` in `f`. -/
noncomputable def jackCoef (α : ℝ) (ν : YoungDiagram) (f : SymF) : ℝ :=
  zForm α f (jackFun α ν) / zForm α (jackFun α ν) (jackFun α ν)

lemma eq_sum_jackCoef (hα : 0 < α) (hf : f ∈ symDeg n) :
    f = ∑ ν ∈ diagN n, jackCoef α ν f • jackFun α ν := by
  refine sub_eq_zero.1 (eq_zero_of_forall_jackFun hα fun κ => ?_)
  simp only [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  by_cases h : κ.card = n
  · rw [sum_eq_single_of_mem κ (mem_diagN.2 h) fun ν _ hν => by
      rw [jackFun_orthogonal hα hν, mul_zero], jackCoef, div_mul_cancel₀ _ (normSq_pos hα κ).ne',
      sub_self]
  · rw [zForm_of_degree_ne α (Ne.symm h) hf (jackFun_mem hα κ), sum_eq_zero fun ν hν => by
      have h1 : ν ≠ κ := fun h1 => h (by rw [← h1]; exact mem_diagN.1 hν)
      rw [jackFun_orthogonal hα h1, mul_zero], sub_self]

lemma X_zero_pow_mem (n : ℕ) : (X 0 ^ n : SymF) ∈ symDeg n := by
  have h := (isWeightedHomogeneous_X ℝ (fun k : ℕ => k + 1) 0).pow n
  simpa [mem_symDeg] using h

lemma edge_mul_normSq (hα : 0 < α) (μ ν : YoungDiagram) :
    zForm α (X 0 * jackFun α μ) (jackFun α ν) =
      jackEdge α μ ν * zForm α (jackFun α ν) (jackFun α ν) := by
  rw [jackEdge, div_mul_cancel₀ _ (normSq_pos hα ν).ne']

lemma jackEdge_pos_of_mem (hα : 0 < α) (h : ν ∈ covers μ) : 0 < jackEdge α μ ν := by
  have h1 := jackEdge_pos (one_div_pos.2 hα) h
  rwa [one_div_one_div] at h1

/-- `⟨p_1^n P_μ, P_ν⟩ ≥ 0`. -/
lemma zForm_pow_mul_nonneg (hα : 0 < α) (n : ℕ) (μ ν : YoungDiagram) :
    0 ≤ zForm α (X 0 ^ n * jackFun α μ) (jackFun α ν) := by
  induction n generalizing μ with
  | zero =>
    rw [pow_zero, one_mul]
    by_cases h : μ = ν
    · rw [h]; exact (normSq_pos hα ν).le
    · rw [jackFun_orthogonal hα h]
  | succ n ih =>
    rw [pow_succ, mul_assoc, jack_pieri hα, mul_sum, map_sum, LinearMap.sum_apply]
    refine sum_nonneg fun κ hκ => ?_
    rw [mul_smul_comm, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_nonneg (jackEdge_pos_of_mem hα hκ).le (ih κ)

/-- `⟨p_1^{|ν|}, P_ν⟩ > 0`. -/
lemma zForm_pow_card_pos (hα : 0 < α) (ν : YoungDiagram) :
    0 < zForm α (X 0 ^ ν.card) (jackFun α ν) := by
  induction h : ν.card generalizing ν with
  | zero =>
    obtain rfl : ν = ⊥ := YoungDiagram.ext (card_eq_zero.1 h)
    have h1 := normSq_pos hα ⊥
    rw [jackFun_bot hα] at h1 ⊢
    exact h1
  | succ n ih =>
    have h1 : ν ≠ ⊥ := fun h1 => by subst h1; simp [YoungDiagram.card] at h
    obtain ⟨μ, i, hi, rfl⟩ := exists_eq_addCell h1
    rw [card_addCell hi, Nat.add_right_cancel_iff] at h
    rw [pow_succ', eq_sum_jackCoef hα (X_zero_pow_mem n), mul_sum, map_sum, LinearMap.sum_apply]
    refine sum_pos' (fun κ hκ => ?_) ⟨μ, mem_diagN.2 h, ?_⟩
    · rw [mul_smul_comm, map_smul, LinearMap.smul_apply, smul_eq_mul]
      have h2 := zForm_pow_mul_nonneg hα 1 κ (addCell μ i)
      rw [pow_one] at h2
      exact mul_nonneg (div_pos (ih κ (mem_diagN.1 hκ)) (normSq_pos hα κ)).le h2
    · rw [mul_smul_comm, map_smul, LinearMap.smul_apply, smul_eq_mul, edge_mul_normSq hα]
      exact mul_pos (div_pos (ih μ h) (normSq_pos hα μ)) (mul_pos
        (jackEdge_pos_of_mem hα (addCell_mem_covers hi)) (normSq_pos hα _))

/-! ### Relative dimensions -/

/-- The linear functional `f ↦ [P_ν] (p_1^{|ν| - m} f) / [P_ν] p_1^{|ν|}`. For `f = P_μ` with
`|μ| = m` it is the quotient `dim(μ, ν) / dim(ν)` of the numbers of paths. -/
noncomputable def relDim (α : ℝ) (ν : YoungDiagram) (m : ℕ) : SymF →ₗ[ℝ] ℝ :=
  (zForm α (X 0 ^ ν.card) (jackFun α ν))⁻¹ •
    (((zForm α).flip (jackFun α ν)).comp (LinearMap.mulLeft ℝ (X 0 ^ (ν.card - m))))

lemma relDim_apply (α : ℝ) (ν : YoungDiagram) (m : ℕ) (f : SymF) : relDim α ν m f =
    zForm α (X 0 ^ (ν.card - m) * f) (jackFun α ν) / zForm α (X 0 ^ ν.card) (jackFun α ν) := by
  rw [div_eq_inv_mul]; rfl

lemma relDim_one (hα : 0 < α) (ν : YoungDiagram) : relDim α ν 0 1 = 1 := by
  rw [relDim_apply, mul_one, Nat.sub_zero, div_self (zForm_pow_card_pos hα ν).ne']

lemma relDim_X_zero_mul (h : m < ν.card) (f : SymF) :
    relDim α ν (m + 1) (X 0 * f) = relDim α ν m f := by
  rw [relDim_apply, relDim_apply, ← mul_assoc, ← pow_succ,
    show ν.card - (m + 1) + 1 = ν.card - m by omega]

lemma relDim_jackFun_nonneg (hα : 0 < α) (ν μ : YoungDiagram) (m : ℕ) :
    0 ≤ relDim α ν m (jackFun α μ) := by
  rw [relDim_apply]
  exact div_nonneg (zForm_pow_mul_nonneg hα _ _ _) (zForm_pow_card_pos hα ν).le

lemma relDim_pow (hα : 0 < α) (h : m ≤ ν.card) : relDim α ν m (X 0 ^ m) = 1 := by
  rw [relDim_apply, ← pow_add, Nat.sub_add_cancel h, div_self (zForm_pow_card_pos hα ν).ne']

/-- The functionals `relDim α ν m` are bounded on every symmetric function, uniformly in `ν`. -/
lemma exists_relDim_le (hα : 0 < α) (m : ℕ) (f : SymF) :
    ∃ C, 0 ≤ C ∧ ∀ ν : YoungDiagram, m ≤ ν.card → |relDim α ν m f| ≤ C := by
  have h1 : f ∈ Submodule.span ℝ (Set.range (jackFun α)) := by
    rw [span_jackFun hα]; exact Submodule.mem_top
  induction h1 using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ, rfl⟩ := hf
    by_cases h : μ.card = m
    · have h2 : 0 < jackCoef α μ (X 0 ^ m) := by
        rw [← h]; exact div_pos (zForm_pow_card_pos hα μ) (normSq_pos hα μ)
      refine ⟨1 / jackCoef α μ (X 0 ^ m), (one_div_pos.2 h2).le, fun ν hν => ?_⟩
      rw [abs_of_nonneg (relDim_jackFun_nonneg hα ν μ m), le_div_iff₀ h2, ← relDim_pow hα hν]
      conv_rhs => rw [eq_sum_jackCoef hα (X_zero_pow_mem m), map_sum]
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun κ => relDim α ν m
        (jackCoef α κ (X 0 ^ m) • jackFun α κ)) (fun κ hκ => ?_) (mem_diagN.2 h))
      · rw [map_smul, smul_eq_mul, mul_comm]
      · rw [map_smul, smul_eq_mul]
        refine mul_nonneg (div_pos ?_ (normSq_pos hα κ)).le (relDim_jackFun_nonneg hα ν κ m)
        rw [← mem_diagN.1 hκ]
        exact zForm_pow_card_pos hα κ
    · refine ⟨0, le_rfl, fun ν hν => ?_⟩
      have h2 : X 0 ^ (ν.card - m) * jackFun α μ ∈ symDeg (ν.card - m + μ.card) :=
        (mem_symDeg.1 (X_zero_pow_mem _)).mul (jackFun_mem hα μ)
      rw [relDim_apply, zForm_of_degree_ne α (by omega) h2 (jackFun_mem hα ν)]
      simp
  | zero => exact ⟨0, le_rfl, fun ν _ => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨C, hC, h2⟩ := hf
    obtain ⟨C', hC', h3⟩ := hg
    exact ⟨C + C', add_nonneg hC hC', fun ν hν => by
      rw [map_add]; exact (abs_add_le _ _).trans (add_le_add (h2 ν hν) (h3 ν hν))⟩
  | smul c f _ hf =>
    obtain ⟨C, hC, h2⟩ := hf
    exact ⟨|c| * C, by positivity, fun ν hν => by
      rw [map_smul, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (h2 ν hν) (abs_nonneg _)⟩

/-! ### The operators `[w^0] L^k w^0` on `p_1^N f` -/

lemma lax_X_zero_pow_mul (α : ℝ) (N : ℕ) (F : Polynomial SymF) :
    lax α (Polynomial.C (X 0 ^ N) * F) = Polynomial.C (X 0 ^ N) * lax α F +
      (N * α) • (Polynomial.C (X 0 ^ (N - 1)) * (Polynomial.X * F)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', show Polynomial.C (X 0 * X 0 ^ N : SymF) * F =
      Polynomial.C (X 0) * (Polynomial.C (X 0 ^ N : SymF) * F) by rw [map_mul, mul_assoc],
      lax_X_mul, ih, map_mul, mul_assoc]
    simp only [Nat.cast_zero, zero_add, mul_one, pow_one, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one, mul_add, mul_smul_comm]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [show Polynomial.C (X 0) * (Polynomial.C (X 0 ^ (N - 1)) * (Polynomial.X * F)) =
        Polynomial.C (X 0 ^ N : SymF) * (Polynomial.X * F) by
          rw [← mul_assoc, ← map_mul, ← pow_succ', Nat.sub_add_cancel hN],
        show Polynomial.X * (Polynomial.C (X 0 ^ N : SymF) * F) =
          Polynomial.C (X 0 ^ N : SymF) * (Polynomial.X * F) by ring]
      module

/-- `L^j (p_1^N F) = ∑_{i ≤ j} N (N - 1) ⋯ (N - i + 1) p_1^{N - i} G_i` with elements `G_i` that
do not depend on `N`, and `G_j = α^j w^j F`. -/
lemma exists_lax_pow (α : ℝ) (F : Polynomial SymF) (j : ℕ) : ∃ G : ℕ → Polynomial SymF,
    G j = α ^ j • (Polynomial.X ^ j * F) ∧ (1 ≤ j → (G (j - 1)).coeff 0 =
      (α ^ (j - 1) • lax α (Polynomial.X ^ (j - 1) * F)).coeff 0) ∧
    ∀ N : ℕ, (lax α ^ j) (Polynomial.C (X 0 ^ N) * F) = ∑ i ∈ range (j + 1),
      (N.descFactorial i : ℝ) • (Polynomial.C (X 0 ^ (N - i)) * G i) := by
  induction j with
  | zero => exact ⟨fun _ => F, by simp, by simp, fun N => by simp⟩
  | succ j ih =>
    obtain ⟨G, h1, -, h3⟩ := ih
    refine ⟨fun i => (if i ≤ j then lax α (G i) else 0) +
      (if i = 0 then 0 else α • (Polynomial.X * G (i - 1))), ?_, fun _ => ?_, fun N => ?_⟩
    · simp only [Nat.add_sub_cancel, ite_eq_right (Nat.not_succ_le_self j),
        ite_eq_right (Nat.succ_ne_zero j), zero_add]
      rw [h1, mul_smul_comm, smul_smul, pow_succ', pow_succ', mul_assoc]
    · simp only [Nat.add_sub_cancel, ite_eq_left (le_refl j), h1]
      rw [map_smul, Polynomial.coeff_add, add_eq_left]
      split_ifs with h
      · simp
      · rw [Polynomial.coeff_smul, Polynomial.coeff_X_mul_zero, smul_zero]
    · rw [pow_succ', Module.End.mul_apply, h3, map_sum]
      simp only [smul_add, mul_add, sum_add_distrib]
      rw [sum_range_succ (fun i => (N.descFactorial i : ℝ) • (Polynomial.C (X 0 ^ (N - i)) *
          (if i ≤ j then lax α (G i) else 0))) (j + 1), ite_eq_right (Nat.not_succ_le_self j),
        mul_zero, smul_zero, add_zero,
        sum_range_succ' (fun i => (N.descFactorial i : ℝ) • (Polynomial.C (X 0 ^ (N - i)) *
          (if i = 0 then 0 else α • (Polynomial.X * G (i - 1)))))]
      simp only [ite_true, mul_zero, smul_zero, add_zero, Nat.succ_ne_zero, ite_false,
        Nat.add_sub_cancel]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hi)), map_smul, lax_X_zero_pow_mul,
        smul_add, smul_smul, Nat.descFactorial_succ, Nat.sub_sub, mul_smul_comm, smul_smul]
      congr 2
      push_cast
      ring

/-- The leading term of `[w^0] L^{k+2} w^0` on `p_1^N f` for large `N` is
`α^{k+1} N (N - 1) ⋯ (N - k) p_1^{N-k-1} p_{k+1} f`. -/
lemma exists_ham_pow (α : ℝ) (k : ℕ) (f : SymF) : ∃ g : ℕ → SymF, ∀ N : ℕ,
    ham α (Polynomial.X ^ (k + 2)) (X 0 ^ N * f) =
      ((N.descFactorial (k + 1) : ℝ) * α ^ (k + 1)) • (X 0 ^ (N - (k + 1)) * (X k * f)) +
        ∑ i ∈ range (k + 1), (N.descFactorial i : ℝ) • (X 0 ^ (N - i) * g i) := by
  obtain ⟨G, h1, h2, h3⟩ := exists_lax_pow α (Polynomial.C f) (k + 2)
  have h2 := h2 (by omega)
  refine ⟨fun i => (G i).coeff 0, fun N => ?_⟩
  rw [ham_apply, map_pow, Polynomial.aeval_X, map_mul, h3, Polynomial.finsetSum_coeff,
    sum_range_succ, sum_range_succ, h1]
  simp only [Polynomial.coeff_smul, Polynomial.coeff_C_mul]
  rw [show k + 2 - 1 = k + 1 by omega] at h2
  rw [h2, Polynomial.coeff_smul, pow_succ' Polynomial.X (k + 1), mul_assoc,
    Polynomial.coeff_X_mul_zero, pow_succ' Polynomial.X k, mul_assoc, coeff_zero_lax_w_mul,
    show Polynomial.X ^ k * Polynomial.C f = Polynomial.monomial k f by rw [monomial_eq, mul_comm],
    iota_monomial, smul_zero, mul_zero, smul_zero, add_zero, mul_smul_comm, smul_smul, add_comm]

lemma ham_pow_jackFun (hα : 0 < α) (k : ℕ) (μ : YoungDiagram) :
    ham α (Polynomial.X ^ k) (jackFun α μ) = trMoment α μ k • jackFun α μ := by
  rw [ham_jackFun_eq hα, trMoment]
  simp

/-- The symmetry of `[w^0] L^{k+2} w^0` as a relation for the functionals `relDim`. -/
lemma exists_relDim_rel (hα : 0 < α) (k m : ℕ) (f : SymF) : ∃ g : ℕ → SymF,
    ∀ ν : YoungDiagram, m + k + 1 ≤ ν.card → trMoment α ν (k + 2) * relDim α ν m f =
      ((ν.card - m).descFactorial (k + 1) * α ^ (k + 1)) * relDim α ν (m + k + 1) (X k * f) +
        ∑ i ∈ range (k + 1), ((ν.card - m).descFactorial i : ℝ) * relDim α ν (m + i) (g i) := by
  obtain ⟨g, hg⟩ := exists_ham_pow α k f
  refine ⟨g, fun ν hν => ?_⟩
  have h1 := ham_symm α (Polynomial.X ^ (k + 2)) (X 0 ^ (ν.card - m) * f) (jackFun α ν)
  rw [ham_pow_jackFun hα, map_smul, smul_eq_mul, hg, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, map_sum, LinearMap.sum_apply] at h1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Nat.sub_sub] at h1
  simp only [relDim_apply, mul_div_assoc', ← sum_div, ← add_div]
  rw [← h1, add_assoc]

/-! ### Large diagrams -/

/-- The filter `|ν| → ∞` on the diagrams. -/
def cardTop : Filter YoungDiagram := comap YoungDiagram.card atTop

lemma tendsto_card : Tendsto YoungDiagram.card cardTop atTop := tendsto_comap

lemma eventually_card_ge (m : ℕ) : ∀ᶠ ν in cardTop, m ≤ ν.card :=
  tendsto_card.eventually_ge_atTop m

lemma tendsto_descFactorial_div (m i : ℕ) :
    Tendsto (fun n : ℕ => ((n - m).descFactorial i : ℝ) / (n : ℝ) ^ i) atTop (𝓝 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : Tendsto (fun n : ℕ => ((n - m - i : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n : ℕ => 1 - ((m + i : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
      rw [sub_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop (m + i + 1)] with n hn
      have h3 : (n : ℝ) ≠ 0 := by
        have : 0 < n := by omega
        positivity
      rw [Nat.sub_sub, Nat.cast_sub (by omega), sub_div, div_self h3]
    have h2 := h1.mul ih
    rw [one_mul] at h2
    refine h2.congr fun n => ?_
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ', mul_div_mul_comm]

lemma tendsto_descFactorial_div_of_lt (m : ℕ) {i k : ℕ} (h : i < k) :
    Tendsto (fun n : ℕ => ((n - m).descFactorial i : ℝ) / (n : ℝ) ^ k) atTop (𝓝 0) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  have h1 : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ (d + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (Nat.succ_ne_zero d)).comp
      tendsto_natCast_atTop_atTop)
  have h2 := (tendsto_descFactorial_div m i).mul h1
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  rw [div_mul_div_comm, mul_one, ← pow_add, add_assoc]

/-- For large diagrams the functional `relDim α ν` multiplies `p_{k+1} f` by the moment
`∑ c_i y_i^{k+2} / (α |ν|)^{k+1}` of the diagram. -/
theorem tendsto_relDim_X_mul (hα : 0 < α) (k m : ℕ) (f : SymF) :
    Tendsto (fun ν => relDim α ν (m + k + 1) (X k * f) -
      trMoment α ν (k + 2) / (α * ν.card) ^ (k + 1) * relDim α ν m f) cardTop (𝓝 0) := by
  obtain ⟨g, hg⟩ := exists_relDim_rel hα k m f
  obtain ⟨C, -, hC⟩ := exists_relDim_le hα (m + k + 1) (X k * f)
  have h1 : Tendsto (fun ν => relDim α ν (m + k + 1) (X k * f) *
      (1 - ((ν.card - m).descFactorial (k + 1) : ℝ) / (ν.card : ℝ) ^ (k + 1))) cardTop (𝓝 0) := by
    refine bdd_le_mul_tendsto_zero' C ?_ ?_
    · filter_upwards [eventually_card_ge (m + k + 1)] with ν hν using hC ν hν
    · have h2 := ((tendsto_descFactorial_div m (k + 1)).comp tendsto_card).const_sub 1
      rwa [sub_self] at h2
  have h2 : Tendsto (fun ν => ∑ i ∈ range (k + 1), relDim α ν (m + i) (g i) *
      (((ν.card - m).descFactorial i : ℝ) / (ν.card : ℝ) ^ (k + 1) / α ^ (k + 1)))
        cardTop (𝓝 0) := by
    rw [← sum_const_zero (s := range (k + 1))]
    refine tendsto_finsetSum _ fun i hi => ?_
    obtain ⟨C', -, hC'⟩ := exists_relDim_le hα (m + i) (g i)
    refine bdd_le_mul_tendsto_zero' C' ?_ ?_
    · filter_upwards [eventually_card_ge (m + i)] with ν hν using hC' ν hν
    · have h3 := ((tendsto_descFactorial_div_of_lt m (mem_range.1 hi)).comp
        tendsto_card).div_const (α ^ (k + 1))
      rwa [zero_div] at h3
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_card_ge (m + k + 1)] with ν hν
  have h4 : (ν.card : ℝ) ≠ 0 := by
    have : 0 < ν.card := by omega
    positivity
  have h5 : trMoment α ν (k + 2) / (α * ν.card) ^ (k + 1) * relDim α ν m f =
      (trMoment α ν (k + 2) * relDim α ν m f) / (α * ν.card) ^ (k + 1) := by ring
  have h6 := hα.ne'
  rw [h5, hg ν hν, add_div, sum_div, mul_pow, mul_sub, mul_one, sub_sub]
  congr 1
  congr 1
  · field_simp
  · refine sum_congr rfl fun i _ => ?_
    field_simp

end JackFunctions
