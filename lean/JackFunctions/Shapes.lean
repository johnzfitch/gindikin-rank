/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3: exponent vectors, partitions and
the dominance order.

An exponent vector `a : Fin n → ℕ` is described by its tail function `t ↦ ∑_i (a_i - t)₊`, which
does not change when the entries are permuted or zeros are added. The tail function determines the
partition formed by the nonzero entries (`dtail_injective`, `tail_eq_dtail_iff`), and the dominance
order is the pointwise order of the tail functions (`dom_iff`). This description needs no sorting,
and it makes the triangularity of the operators in `MarkedVariable.lean` a short computation.
-/
import GindikinRank.JackPolynomials

namespace JackFunctions

open Finset GindikinRank

variable {μ ν : YoungDiagram} {n : ℕ}

/-- The tail function `t ↦ ∑_i (a_i - t)₊` of an exponent vector. -/
def tail (a : Fin n → ℕ) (t : ℕ) : ℕ := ∑ i, (a i - t)

/-- The tail function `t ↦ ∑_i (μ_i - t)₊` of a partition. -/
def dtail (μ : YoungDiagram) (t : ℕ) : ℕ := ∑ i ∈ range (μ.colLen 0), (μ.rowLen i - t)

lemma tail_comp_perm (a : Fin n → ℕ) (π : Equiv.Perm (Fin n)) : tail (a ∘ π) = tail a :=
  funext fun t => Equiv.sum_comp π fun i => a i - t

lemma sum_sub_le (μ : YoungDiagram) (k t : ℕ) :
    ∑ i ∈ range k, (μ.rowLen i - t) ≤ dtail μ t := by
  rcases le_total k (μ.colLen 0) with h | h
  · exact sum_le_sum_of_subset (range_subset_range.2 h)
  · refine (sum_subset (range_subset_range.2 h) fun i _ hi => ?_).ge
    rw [rowLen_eq_zero le_rfl (not_lt.1 fun h1 => hi (mem_range.2 h1)), Nat.zero_sub]

lemma dtail_eq_sum {k t : ℕ} (h : ∀ i, k ≤ i → μ.rowLen i ≤ t) :
    dtail μ t = ∑ i ∈ range k, (μ.rowLen i - t) := by
  refine le_antisymm ?_ (sum_sub_le μ k t)
  rw [dtail]
  refine sum_le_sum_of_ne_zero fun i _ hi => mem_range.2 (not_le.1 fun h1 => hi ?_)
  exact Nat.sub_eq_zero_of_le (h i h1)

lemma dtail_eq_of_le (h : μ.colLen 0 ≤ n) (t : ℕ) :
    dtail μ t = ∑ i ∈ range n, (μ.rowLen i - t) :=
  dtail_eq_sum fun i hi => by rw [rowLen_eq_zero h hi]; exact Nat.zero_le _

lemma tail_expo (h : μ.colLen 0 ≤ n) : tail (expo n μ) = dtail μ := funext fun t => by
  rw [dtail_eq_of_le h]
  exact Fin.sum_univ_eq_sum_range (fun i => μ.rowLen i - t) n

lemma dtail_zero (μ : YoungDiagram) : dtail μ 0 = μ.card := sum_rowLen le_rfl

lemma sum_add_mul (f : ℕ → ℕ) (k t : ℕ) :
    ∑ i ∈ range k, f i + k * t = ∑ i ∈ range k, (f i + t) := by
  simp [sum_add_distrib]

/-- The dominance order is the pointwise order of the tail functions. -/
theorem dom_iff : Dom ν μ ↔ ν.card = μ.card ∧ dtail ν ≤ dtail μ := by
  refine and_congr_right fun _ => ⟨fun h t => ?_, fun h k => ?_⟩
  · -- the rows of `ν` longer than `t` are the first `k`
    set k := ν.colLen t
    have h1 : ∀ i, i < k ↔ t < ν.rowLen i := fun i => by
      rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
    rw [dtail_eq_sum (k := k) fun i hi => not_lt.1 fun h2 => absurd ((h1 i).2 h2) (not_lt.2 hi)]
    refine le_trans ?_ (sum_sub_le μ k t)
    have h2 : ∑ i ∈ range k, (ν.rowLen i - t) + k * t = ∑ i ∈ range k, ν.rowLen i := by
      rw [sum_add_mul]
      exact sum_congr rfl fun i hi => Nat.sub_add_cancel ((h1 i).1 (mem_range.1 hi)).le
    have h3 : ∑ i ∈ range k, μ.rowLen i ≤ ∑ i ∈ range k, (μ.rowLen i - t) + k * t := by
      rw [sum_add_mul]
      exact sum_le_sum fun i _ => by omega
    exact Nat.le_of_add_le_add_right (h2.le.trans ((h k).trans h3))
  · set t := μ.rowLen k
    have h1 : dtail μ t = ∑ i ∈ range k, (μ.rowLen i - t) :=
      dtail_eq_sum fun i hi => μ.rowLen_anti _ _ hi
    have h2 : ∑ i ∈ range k, (μ.rowLen i - t) + k * t = ∑ i ∈ range k, μ.rowLen i := by
      rw [sum_add_mul]
      exact sum_congr rfl fun i hi => Nat.sub_add_cancel (μ.rowLen_anti _ _ (mem_range.1 hi).le)
    have h3 : ∑ i ∈ range k, ν.rowLen i ≤ ∑ i ∈ range k, (ν.rowLen i - t) + k * t := by
      rw [sum_add_mul]
      exact sum_le_sum fun i _ => by omega
    have h4 := sum_sub_le ν k t
    have h5 : dtail ν t ≤ dtail μ t := h t
    omega

/-- A partition is determined by its tail function. -/
theorem dtail_injective : Function.Injective dtail := fun μ ν h => by
  have hc : μ.card = ν.card := by rw [← dtail_zero, ← dtail_zero, h]
  have h1 := (dom_iff.2 ⟨hc, h.le⟩).2
  have h2 := (dom_iff.2 ⟨hc.symm, h.ge⟩).2
  have h3 : ∀ k, ∑ i ∈ range k, μ.rowLen i = ∑ i ∈ range k, ν.rowLen i :=
    fun k => le_antisymm (h1 k) (h2 k)
  refine ext_rowLen (n := max (μ.colLen 0) (ν.colLen 0)) (le_max_left _ _) (le_max_right _ _)
    fun i _ => ?_
  have h4 := h3 (i + 1)
  rw [sum_range_succ, sum_range_succ, h3 i] at h4
  exact Nat.add_left_cancel h4

/-- Every exponent vector is a rearrangement of the rows of a partition. -/
theorem exists_perm (a : Fin n → ℕ) : ∃ μ : YoungDiagram, μ.colLen 0 ≤ n ∧
    ∃ π : Equiv.Perm (Fin n), a = expo n μ ∘ π := by
  set s := Tuple.sort fun i => OrderDual.toDual (a i)
  set b : Fin n → ℕ := a ∘ s with hb
  have h1 : Antitone b := fun i j hij => Tuple.monotone_sort (fun i => OrderDual.toDual (a i)) hij
  set μ : YoungDiagram :=
    { cells := (range n ×ˢ range (∑ i, b i)).filter fun c => ∃ h : c.1 < n, c.2 < b ⟨c.1, h⟩
      isLowerSet := by
        rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨h2, h3⟩ h
        simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at h h2 h3 ⊢
        obtain ⟨⟨h4, h5⟩, h6, h7⟩ := h
        exact ⟨⟨h2.trans_lt h4, h3.trans_lt h5⟩, h2.trans_lt h4,
          h3.trans_lt (h7.trans_le (h1 (Fin.mk_le_mk.2 h2)))⟩ } with hμ
  have h2 : ∀ i j, (i, j) ∈ μ ↔ ∃ h : i < n, j < b ⟨i, h⟩ := fun i j => by
    rw [← YoungDiagram.mem_cells]
    simp only [hμ, mem_filter, mem_product, mem_range, and_iff_right_iff_imp]
    rintro ⟨h, h3⟩
    exact ⟨h, h3.trans_le (single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ _))⟩
  have h3 : expo n μ = b := funext fun i => eq_of_forall_lt_iff fun j => by
    rw [expo, ← YoungDiagram.mem_iff_lt_rowLen, h2]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.2, h⟩⟩
  refine ⟨μ, not_lt.1 fun h => ?_, s.symm, ?_⟩
  · obtain ⟨h4, -⟩ := (h2 n 0).1 (YoungDiagram.mem_iff_lt_colLen.2 h)
    exact lt_irrefl _ h4
  · rw [h3, hb]; ext i; simp

lemma exists_dtail (a : Fin n → ℕ) : ∃ μ : YoungDiagram, tail a = dtail μ := by
  obtain ⟨μ, h, π, rfl⟩ := exists_perm a
  exact ⟨μ, by rw [tail_comp_perm, tail_expo h]⟩

/-- `a` and `μ` have the same tail function exactly if `a` is a rearrangement of the rows of `μ`,
with zeros added. -/
theorem tail_eq_dtail_iff {a : Fin n → ℕ} : tail a = dtail μ ↔
    μ.colLen 0 ≤ n ∧ ∃ π : Equiv.Perm (Fin n), a = expo n μ ∘ π := by
  constructor
  · intro h
    obtain ⟨ν, h1, π, h2⟩ := exists_perm a
    have h3 : ν = μ := dtail_injective (by rw [← h, h2, tail_comp_perm, tail_expo h1])
    exact h3 ▸ ⟨h1, π, h2⟩
  · rintro ⟨h, π, rfl⟩
    rw [tail_comp_perm, tail_expo h]

/-! ### Partitions below and above a given one -/

/-- The order on tail functions of the same degree. -/
def Under (x y : ℕ → ℕ) : Prop := x 0 = y 0 ∧ x ≤ y

/-- The strict order on tail functions of the same degree. -/
def SUnder (x y : ℕ → ℕ) : Prop := Under x y ∧ x ≠ y

lemma mem_lowerSet_iff : ν ∈ lowerSet μ.card μ ↔ SUnder (dtail ν) (dtail μ) := by
  rw [mem_lowerSet, dom_iff, SUnder, Under, dtail_zero, dtail_zero, dtail_injective.ne_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1 ▸ colLen_le_card ν, h⟩⟩

lemma dtail_anti (μ : YoungDiagram) : Antitone (dtail μ) :=
  fun _ _ h => sum_le_sum fun _ _ => by omega

lemma dtail_eq_zero (h : μ.card ≤ n) : dtail μ n = 0 := by
  refine sum_eq_zero fun i hi => Nat.sub_eq_zero_of_le (le_trans ?_ h)
  rw [← sum_rowLen (le_refl (μ.colLen 0))]
  exact single_le_sum (f := fun i => μ.rowLen i) (fun _ _ => Nat.zero_le _) hi

open scoped Classical in
/-- The partitions strictly above `μ` in the dominance order. -/
noncomputable def upperSet (μ : YoungDiagram) : Finset YoungDiagram :=
  (finite_card_le μ.card).toFinset.filter fun ν => SUnder (dtail μ) (dtail ν)

lemma mem_upperSet : ν ∈ upperSet μ ↔ SUnder (dtail μ) (dtail ν) := by
  simp only [upperSet, mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    and_iff_right_iff_imp]
  intro h
  have := h.1.1
  rw [dtail_zero, dtail_zero] at this
  exact this.ge

/-- A function that is strictly monotone for the dominance order. -/
def level (μ : YoungDiagram) : ℕ := ∑ t ∈ range μ.card, dtail μ t

lemma level_lt (h : SUnder (dtail μ) (dtail ν)) : level μ < level ν := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hc : μ.card = ν.card := by rwa [dtail_zero, dtail_zero] at h1
  obtain ⟨t, ht⟩ : ∃ t, dtail μ t ≠ dtail ν t := by
    by_contra h4
    exact h3 (funext fun t => not_not.1 fun h5 => h4 ⟨t, h5⟩)
  have h4 : t < μ.card := not_le.1 fun h5 => ht (by
    rw [dtail_eq_zero h5, dtail_eq_zero (hc ▸ h5)])
  rw [level, level, ← hc]
  exact sum_lt_sum (fun t _ => h2 t) ⟨t, mem_range.2 h4, lt_of_le_of_ne (h2 t) ht⟩

lemma level_le (μ : YoungDiagram) : level μ ≤ μ.card * μ.card := by
  refine (sum_le_card_nsmul _ _ μ.card fun t _ => ?_).trans (by rw [card_range, smul_eq_mul])
  rw [← dtail_zero μ]
  exact dtail_anti μ (Nat.zero_le t)

/-- A bound for the length of the chains above `μ`. -/
def height (μ : YoungDiagram) : ℕ := μ.card * μ.card - level μ

lemma height_lt (h : ν ∈ upperSet μ) : height ν < height μ := by
  have h1 := mem_upperSet.1 h
  have hc : μ.card = ν.card := by
    have := h1.1.1
    rwa [dtail_zero, dtail_zero] at this
  have h2 := level_lt h1
  have h3 := level_le ν
  rw [height, height, hc]
  omega

end JackFunctions
