/-
"The Barnes--Gindikin Symbol at Fractional Rank", Theorem 10.12 (i): if `D` is rational or `rD`
is a cell root, the loci `W_N` are constant from a least cutoff on, and this cutoff is the larger
of the values `ij` at the least cells with roots `e₊` and `e₋`, or the one that exists. Also the
first part of Theorem 10.8 (rational steps stabilize) and Corollary 10.9 (finite certificate).

Each statement is proved for the part of the locus above `rD`; the part below follows by
conjugation.
-/
import GindikinRank.ExactLocus
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Topology.Algebra.Module.Cardinality

namespace GindikinRank

open Finset

variable {r D s : ℝ} {N : ℕ} {c c' c₀ c₁ : ℕ × ℕ}

/-- The cutoff `N` is stabilizing: `W_M = W_∞` for every `M ≥ N`. -/
def Stab (r D : ℝ) (N : ℕ) : Prop := ∀ M, N ≤ M → locus r D M = locusInf r D

/-- A cutoff is stabilizing as soon as `W_N = W_∞`, because the loci decrease. -/
lemma stab_iff_eq : Stab r D N ↔ locus r D N = locusInf r D := by
  refine ⟨fun h => h N le_rfl, fun h M hM => ?_⟩
  exact ((locus_anti r D hM).trans h.le).antisymm (locusInf_subset r D M)

lemma Stab.mono {M : ℕ} (h : Stab r D N) (hM : N ≤ M) : Stab r D M :=
  fun K hK => h K (hM.trans hK)

/-- The cells with root `e₊`. The cell `c₊` of the paper is the least one. -/
def cellsEPlus (r D : ℝ) : Set (ℕ × ℕ) := {c | (root D c : EReal) = ePlus r D}

/-- The cells with root `e₋`. The cell `c₋` of the paper is the least one. -/
def cellsEMinus (r D : ℝ) : Set (ℕ × ℕ) := {c | (root D c : EReal) = eMinus r D}

/-! ### The part of the locus above `rD` -/

/-- `N` is stabilizing for the part of the locus above `rD`. -/
def StabAbove (r D : ℝ) (N : ℕ) : Prop := ∀ s, r * D < s → s ∈ locus r D N → s ∈ locusInf r D

/-- The cutoff `N` is stabilizing if and only if it is so above `rD`, and above the dual point for
the conjugate pair. -/
lemma stab_iff_above (hD : 0 < D) :
    Stab r D N ↔ StabAbove r D N ∧ StabAbove (-(r * D)) (1 / D) N := by
  rw [stab_iff_eq]
  constructor
  · refine fun h => ⟨fun s _ hs => h ▸ hs, fun s _ hs => ?_⟩
    rw [locusInf_transpose hD, ← h, ← locus_transpose hD]; exact hs
  · rintro ⟨h1, h2⟩
    refine Set.Subset.antisymm (fun s hs => ?_) (locusInf_subset r D N)
    rcases lt_trichotomy s (r * D) with h | rfl | h
    · rw [← mem_locusInf_transpose hD]
      exact h2 _ ((dual_lt hD).2 h) ((mem_locus_transpose hD).2 hs)
    · exact balanced_mem hD r
    · exact h1 s h hs

/-- Below any bound, `A` has only finitely many roots, if `D` is rational or `rD` is a root. -/
lemma finite_root_cellsA (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D) (y : ℝ) :
    (root D '' {c | c ∈ cellsA r D ∧ root D c ≤ y}).Finite := by
  rcases h with h | ⟨c₀, h0⟩
  · obtain ⟨a, b, -, hb, -, rfl⟩ := exists_coprime_of_rat hD h
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    refine ((Set.finite_Icc ⌊r * ((a : ℝ) / b) * b⌋ ⌈y * b⌉).image
      fun m : ℤ => (m : ℝ) / b).subset ?_
    rintro _ ⟨c, ⟨hc, hy⟩, rfl⟩
    have h1 := hc.1
    rw [root_rat hb] at h1 hy ⊢
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · exact Int.floor_le_iff.2 (((lt_div_iff₀ hb').1 h1).trans (lt_add_one _))
    · exact Int.le_ceil_iff.2 ((sub_one_lt _).trans_le ((div_le_iff₀ hb').1 hy))
  · obtain ⟨n, hn⟩ := exists_nat_ge ((y + c₀.2) / D)
    refine (((finite_row_le D (r * D) n).subset ?_)).image _
    rintro c ⟨hc, hy⟩
    refine ⟨?_, hc.1.le⟩
    have h1 : (c.2 : ℝ) ≤ c₀.2 := by exact_mod_cast (hc.2 c₀ h0).le
    have h2 : (c.1 : ℝ) * D ≤ y + c₀.2 := by simp only [root] at hy; linarith
    exact_mod_cast ((le_div_iff₀ hD).2 h2).trans hn

/-- If `A` is not empty, it has a cell with the smallest root. -/
lemma exists_min_root (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D)
    (hA : (cellsA r D).Nonempty) : ∃ c ∈ cellsA r D, ∀ c' ∈ cellsA r D, root D c ≤ root D c' := by
  obtain ⟨c, hc⟩ := hA
  obtain ⟨y, ⟨⟨c₁, ⟨h1, h2⟩, rfl⟩, h3⟩⟩ := (finite_root_cellsA hD h (root D c)).exists_minimal
    ⟨_, c, ⟨hc, le_rfl⟩, rfl⟩
  refine ⟨c₁, h1, fun c' hc' => ?_⟩
  rcases le_total (root D c') (root D c₁) with h4 | h4
  · exact h3 ⟨c', ⟨hc', h4.trans h2⟩, rfl⟩ h4
  · exact h4

lemma ePlus_eq (hc : c ∈ cellsA r D) (h : ∀ c' ∈ cellsA r D, root D c ≤ root D c') :
    ePlus r D = root D c :=
  le_antisymm (iInf₂_le c hc) (le_ePlus_iff.2 h)

/-- Theorem 10.12 (i): `e₊` is attained if it is finite. -/
theorem ePlus_attained (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D)
    (hA : ePlus r D ≠ ⊤) : ∃ c ∈ cellsA r D, (root D c : EReal) = ePlus r D := by
  have hne : (cellsA r D).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro h0
    exact hA (by simp [ePlus, h0])
  obtain ⟨c, hc, h1⟩ := exists_min_root hD h hne
  exact ⟨c, hc, (ePlus_eq hc h1).symm⟩

/-- If `e₊` is attained, the cells with root `e₊` have a least element, and it lies in `A`. -/
lemma isLeast_cellsEPlus_iff (hc : c ∈ cellsA r D)
    (h : ∀ c' ∈ cellsA r D, root D c ≤ root D c') :
    IsLeast (cellsEPlus r D) c₁ ↔ IsLeast {c' | root D c' = root D c} c₁ := by
  have : cellsEPlus r D = {c' | root D c' = root D c} := by
    ext c'; simp only [cellsEPlus, Set.mem_ofPred_eq, ePlus_eq hc h, EReal.coe_eq_coe_iff]
  rw [this]

/-- The three facts about the cell `c₊` that are used below. -/
lemma cornerPlus_spec (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D)
    (hc : IsLeast (cellsEPlus r D) c) : c ∈ cellsA r D ∧
      (∀ c' ∈ cellsA r D, root D c ≤ root D c') ∧ ∀ c', root D c' = root D c → c ≤ c' := by
  have h0 : ePlus r D ≠ ⊤ := by rw [← hc.1]; exact EReal.coe_ne_top _
  obtain ⟨c₀, h1, h2⟩ := ePlus_attained hD h h0
  have h3 : root D c = root D c₀ := EReal.coe_injective (hc.1.trans h2.symm)
  have h4 : ∀ c' ∈ cellsA r D, root D c ≤ root D c' := by
    rw [← le_ePlus_iff, hc.1]
  refine ⟨cellsA_of_le hD h1 (hc.2 h2) (h3 ▸ h1.1), h4, fun c' h5 => hc.2 ?_⟩
  exact (congrArg _ h5).trans hc.1

/-- Theorem 10.12 (i): the cell `c₊` exists if `A` is not empty. -/
theorem exists_cornerPlus (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D)
    (hA : (cellsA r D).Nonempty) : ∃ c, IsLeast (cellsEPlus r D) c := by
  obtain ⟨c, hc, h1⟩ := exists_min_root hD h hA
  obtain ⟨c₁, h2⟩ := exists_isLeast_root hD ⟨c, rfl⟩
  exact ⟨c₁, (isLeast_cellsEPlus_iff hc h1).2 h2⟩

/-- The cutoff `i₊j₊` is enough above `rD`. -/
lemma stabAbove_of_area_le (hD : 0 < D) (hc : c ∈ cellsA r D)
    (h : ∀ c' ∈ cellsA r D, root D c ≤ root D c') (hN : area c ≤ N) : StabAbove r D N := by
  intro s hs hsN
  rw [mem_locus_gt hD hs] at hsN
  rw [mem_locusInf_gt hD hs]
  intro c' hc' hlt
  have h1 := (h c' hc').trans_lt hlt
  obtain ⟨c₂, h2, h3⟩ := hsN c hc hN h1
  obtain ⟨c₁, h4, h5⟩ := exists_min_fst ⟨c₂, h2⟩
  refine ⟨c₁, h4, not_lt.1 fun h6 => ?_⟩
  have h7 : c'.1 < c.1 := h6.trans_le ((h5 _ h2).trans h3)
  have h8 : c'.2 ≤ c.2 := by
    have h9 : (c'.1 : ℝ) * D ≤ c.1 * D := by gcongr
    have h10 := h c' hc'
    simp only [root] at h10
    have : (c'.2 : ℝ) ≤ c.2 := by linarith
    exact_mod_cast this
  obtain ⟨c₃, h11, h12⟩ := hsN c' hc' ((area_mono ⟨h7.le, h8⟩).trans hN) hlt
  exact ((h5 c₃ h11).trans h12).not_gt h6

/-- Below the cutoff `i₊j₊` the locus above `rD` is larger than `W_∞`. -/
lemma not_stabAbove_of_lt (hD : 0 < D) (hc : c ∈ cellsA r D)
    (h : ∀ c' ∈ cellsA r D, root D c ≤ root D c') (hl : ∀ c', root D c' = root D c → c ≤ c')
    (hN : N < area c) : ¬ StabAbove r D N := by
  have h1 : ∃ η, root D c < η ∧ ∀ c' ∈ cellsA r D, area c' ≤ N → η ≤ root D c' := by
    have hf : (root D '' {c' | c' ∈ cellsA r D ∧ area c' ≤ N}).Finite :=
      ((finite_area_le N).subset fun c' hc' => hc'.2).image _
    rcases (root D '' {c' | c' ∈ cellsA r D ∧ area c' ≤ N}).eq_empty_or_nonempty with h2 | h2
    · refine ⟨root D c + 1, lt_add_one _, fun c' h3 h4 => ?_⟩
      exact (Set.eq_empty_iff_forall_notMem.1 h2 _ ⟨c', ⟨h3, h4⟩, rfl⟩).elim
    · obtain ⟨η, ⟨c₁, ⟨h3, h4⟩, rfl⟩, h5⟩ := hf.exists_minimal h2
      refine ⟨_, lt_of_le_of_ne (h c₁ h3) fun h6 => ?_, fun c' h7 h8 => ?_⟩
      · exact (area_mono (hl c₁ h6.symm)).not_gt (h4.trans_lt hN)
      · exact (le_total _ _).elim id fun h9 => h5 ⟨c', ⟨h7, h8⟩, rfl⟩ h9
  obtain ⟨η, h2, h3⟩ := h1
  obtain ⟨s, hs, h4, h5⟩ := (Set.Countable.dense_compl ℝ
    (countable_contentSet D)).exists_between h2
  intro hst
  have hx := hc.1.trans h4
  have h6 := hst s hx ((mem_locus_gt hD hx).2 fun c' h7 h8 h9 =>
    absurd ((h3 c' h7 h8).trans_lt h9) h5.le.not_gt)
  obtain ⟨c₁, h7, -⟩ := (mem_locusInf_gt hD hx).1 h6 c hc h4
  exact hs ⟨c₁, h7⟩

lemma stabAbove_of_empty (hD : 0 < D) (h : ¬ (cellsA r D).Nonempty) (N : ℕ) :
    StabAbove r D N := fun _ hs _ =>
  (mem_locusInf_gt hD hs).2 fun c hc => (h ⟨c, hc⟩).elim

/-- The least cutoff above `rD` is `i₊j₊`. -/
lemma stabAbove_iff (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D) :
    StabAbove r D N ↔ ∀ c, IsLeast (cellsEPlus r D) c → area c ≤ N := by
  constructor
  · intro hst c hc
    obtain ⟨h1, h2, h3⟩ := cornerPlus_spec hD h hc
    exact not_lt.1 fun hN => not_stabAbove_of_lt hD h1 h2 h3 hN hst
  · intro hN
    by_cases hA : (cellsA r D).Nonempty
    · obtain ⟨c, hc⟩ := exists_cornerPlus hD h hA
      obtain ⟨h1, h2, -⟩ := cornerPlus_spec hD h hc
      exact stabAbove_of_area_le hD h1 h2 (hN c hc)
    · exact stabAbove_of_empty hD hA N

/-! ### Both sides -/

lemma dual_mem_contentSet (hD : 0 < D) :
    -(r * D) * (1 / D) ∈ contentSet (1 / D) ↔ r * D ∈ contentSet D := by
  rw [dual_point]
  constructor
  · rintro ⟨c, hc⟩
    rw [← Prod.swap_swap c] at hc
    exact ⟨_, (root_swap_eq hD).1 hc⟩
  · rintro ⟨c, hc⟩; exact ⟨c.swap, (root_swap_eq hD).2 hc⟩

lemma dual_hyp (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D) :
    (∃ q : ℚ, 1 / D = q) ∨ -(r * D) * (1 / D) ∈ contentSet (1 / D) := by
  rcases h with ⟨q, rfl⟩ | h
  · exact .inl ⟨1 / q, by push_cast; rfl⟩
  · exact .inr ((dual_mem_contentSet hD).2 h)

lemma dual_nonempty (hD : 0 < D) :
    (cellsA (-(r * D)) (1 / D)).Nonempty ↔ (cellsB r D).Nonempty := by
  constructor
  · rintro ⟨c, hc⟩
    rw [← Prod.swap_swap c] at hc
    exact ⟨_, (swap_mem_cellsA hD).1 hc⟩
  · rintro ⟨c, hc⟩; exact ⟨c.swap, (swap_mem_cellsA hD).2 hc⟩

/-- A real number equals `e₊` if and only if it is the greatest lower bound of the roots. -/
lemma coe_eq_ePlus_iff {y : ℝ} : (y : EReal) = ePlus r D ↔
    (∀ c ∈ cellsA r D, y ≤ root D c) ∧ ∀ z : ℝ, (∀ c ∈ cellsA r D, z ≤ root D c) → z ≤ y := by
  rw [le_antisymm_iff, le_ePlus_iff, ← EReal.ge_of_forall_gt_iff_ge]
  refine and_congr_right fun _ => ⟨fun h z hz => ?_, fun h z hz => ?_⟩
  · refine le_of_forall_lt fun w hw => ?_
    obtain ⟨w', h1, h2⟩ := exists_between hw
    have h3 := h w' ((EReal.coe_lt_coe_iff.2 h2).trans_le (le_ePlus_iff.2 hz))
    exact h1.trans_le (by exact_mod_cast h3)
  · exact_mod_cast h z (le_ePlus_iff.1 hz.le)

/-- A real number equals `e₋` if and only if it is the least upper bound of the roots. -/
lemma coe_eq_eMinus_iff {y : ℝ} : (y : EReal) = eMinus r D ↔
    (∀ c ∈ cellsB r D, root D c ≤ y) ∧ ∀ z : ℝ, (∀ c ∈ cellsB r D, root D c ≤ z) → y ≤ z := by
  rw [eq_comm, le_antisymm_iff, eMinus_le_iff, ← EReal.le_of_forall_lt_iff_le]
  refine and_congr_right fun _ => ⟨fun h z hz => ?_, fun h z hz => ?_⟩
  · refine le_of_forall_gt fun w hw => ?_
    obtain ⟨w', h1, h2⟩ := exists_between hw
    have h3 := h w' ((eMinus_le_iff.2 hz).trans_lt (EReal.coe_lt_coe_iff.2 h1))
    exact lt_of_le_of_lt (by exact_mod_cast h3) h2
  · exact_mod_cast h z (eMinus_le_iff.1 hz.le)

/-- Conjugation carries `e₋` to `e₊` of the dual pair. -/
lemma coe_eq_eMinus_dual (hD : 0 < D) {y : ℝ} :
    (y : EReal) = eMinus r D ↔ ((-y / D : ℝ) : EReal) = ePlus (-(r * D)) (1 / D) := by
  rw [coe_eq_eMinus_iff, coe_eq_ePlus_iff, forall_cellsA_dual hD]
  refine and_congr_right fun _ => ⟨fun h z hz => ?_, fun h z hz => ?_⟩
  · have h1 : z = -(-(z * D)) / D := by field_simp
    rw [h1] at hz ⊢
    rw [div_le_div_iff_of_pos_right hD, neg_le_neg_iff]
    exact h _ ((forall_cellsA_dual hD).1 hz)
  · have h1 := h _ ((forall_cellsA_dual hD).2 hz)
    rwa [div_le_div_iff_of_pos_right hD, neg_le_neg_iff] at h1

lemma swap_mem_cellsEPlus (hD : 0 < D) :
    c.swap ∈ cellsEPlus (-(r * D)) (1 / D) ↔ c ∈ cellsEMinus r D := by
  rw [cellsEPlus, cellsEMinus, Set.mem_ofPred_eq, Set.mem_ofPred_eq, coe_eq_eMinus_dual hD,
    root_swap hD]

lemma isLeast_swap (hD : 0 < D) :
    IsLeast (cellsEPlus (-(r * D)) (1 / D)) c.swap ↔ IsLeast (cellsEMinus r D) c := by
  refine and_congr (swap_mem_cellsEPlus hD) ⟨fun h c' hc' => ?_, fun h c' hc' => ?_⟩
  · exact Prod.swap_le_swap.1 (h ((swap_mem_cellsEPlus hD).2 hc'))
  · rw [← Prod.swap_swap c'] at hc' ⊢
    exact Prod.swap_le_swap.2 (h ((swap_mem_cellsEPlus hD).1 hc'))

@[simp] lemma area_swap (c : ℕ × ℕ) : area c.swap = area c := mul_comm _ _

/-- Theorem 10.12 (i): `e₋` is attained if it is finite. -/
theorem eMinus_attained (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D)
    (hB : eMinus r D ≠ ⊥) : ∃ c ∈ cellsB r D, (root D c : EReal) = eMinus r D := by
  have hne : (cellsB r D).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro h0
    exact hB (by simp [eMinus, h0])
  have h1 := (dual_nonempty hD).2 hne
  obtain ⟨c, hc, h2⟩ := exists_min_root (one_div_pos.2 hD) (dual_hyp hD h) h1
  have h3 : (root (1 / D) c : EReal) = _ := (ePlus_eq hc h2).symm
  rw [← Prod.swap_swap c] at hc h3
  exact ⟨_, (swap_mem_cellsA hD).1 hc, (swap_mem_cellsEPlus hD).1 h3⟩

/-- Theorem 10.12 (i): the cell `c₋` exists if `B` is not empty. -/
theorem exists_cornerMinus (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D)
    (hB : (cellsB r D).Nonempty) : ∃ c, IsLeast (cellsEMinus r D) c := by
  obtain ⟨c, hc⟩ := exists_cornerPlus (one_div_pos.2 hD) (dual_hyp hD h) ((dual_nonempty hD).2 hB)
  rw [← Prod.swap_swap c, isLeast_swap hD] at hc
  exact ⟨_, hc⟩

/-- Theorem 10.12 (i): a cutoff `N` is stabilizing if and only if it is at least the value `ij` at
`c₊` and at `c₋`, as far as these cells exist. -/
theorem stab_iff (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D) :
    Stab r D N ↔ (∀ c, IsLeast (cellsEPlus r D) c → area c ≤ N) ∧
      ∀ c, IsLeast (cellsEMinus r D) c → area c ≤ N := by
  rw [stab_iff_above hD, stabAbove_iff hD h, stabAbove_iff (one_div_pos.2 hD) (dual_hyp hD h)]
  refine and_congr_right fun _ => ⟨fun h1 c hc => ?_, fun h1 c hc => ?_⟩
  · rw [← area_swap]; exact h1 _ ((isLeast_swap hD).2 hc)
  · rw [← Prod.swap_swap c, isLeast_swap hD] at hc
    rw [← area_swap]; exact h1 _ hc

/-- `A` is empty exactly when `rD = pD` for a natural number `p`. -/
lemma cellsA_nonempty_iff (hD : 0 < D) : (cellsA r D).Nonempty ↔ ∀ p : ℕ, r ≠ p := by
  constructor
  · rintro ⟨c, hc⟩ p rfl
    exact absurd (hc.2 (p, 0) (root_col D p)) (Nat.not_lt_zero _)
  · intro h
    obtain ⟨p, hp⟩ := exists_nat_gt r
    refine ⟨(p, 0), (mem_cellsA_iff hD).2 ⟨by rw [root_col]; gcongr, fun c₀ h0 h1 => ?_⟩⟩
    have h2 : c₀.2 = 0 := Nat.le_zero.1 h0.2
    rw [root, h2, Nat.cast_zero, sub_zero] at h1
    exact h c₀.1 (mul_right_cancel₀ hD.ne' h1).symm

/-- `B` is empty exactly when `rD = -q` for a natural number `q`. -/
lemma cellsB_nonempty_iff (hD : 0 < D) : (cellsB r D).Nonempty ↔ ∀ q : ℕ, r * D ≠ -q := by
  rw [← dual_nonempty hD, cellsA_nonempty_iff (one_div_pos.2 hD)]
  exact forall_congr' fun q => not_congr ⟨fun h => by linarith, fun h => by linarith⟩

/-- Theorem 10.12 (i): for `r ≠ 0` at least one of the cells `c₊`, `c₋` exists. -/
theorem cellsA_or_cellsB_nonempty (hD : 0 < D) (hr : r ≠ 0) :
    (cellsA r D).Nonempty ∨ (cellsB r D).Nonempty := by
  rw [cellsA_nonempty_iff hD, cellsB_nonempty_iff hD]
  by_contra! h
  obtain ⟨⟨p, hp⟩, q, hq⟩ := h
  have h1 : (0 : ℝ) ≤ p := by positivity
  have h2 : (0 : ℝ) ≤ q := by positivity
  have h3 : 0 ≤ r * D := by rw [hp]; positivity
  have h4 : r * D = 0 := by linarith
  exact hr ((mul_eq_zero.1 h4).resolve_right hD.ne')

/-- Theorem 10.12 (i): if both cells exist, the least stabilizing cutoff is the larger of the two
values `ij`. -/
theorem leastCutoff_eq_max (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D)
    (hc : IsLeast (cellsEPlus r D) c) (hc' : IsLeast (cellsEMinus r D) c') :
    IsLeast {N | Stab r D N} (max (area c) (area c')) := by
  refine ⟨(stab_iff hD h).2 ⟨fun c₁ h1 => ?_, fun c₁ h1 => ?_⟩, fun N hN => ?_⟩
  · rw [h1.unique hc]; exact le_max_left _ _
  · rw [h1.unique hc']; exact le_max_right _ _
  · obtain ⟨h1, h2⟩ := (stab_iff hD h).1 hN
    exact max_le (h1 c hc) (h2 c' hc')

/-- Theorem 10.12 (i): if only `c₊` exists, the least stabilizing cutoff is `i₊j₊`. -/
theorem leastCutoff_eq_plus (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D)
    (hc : IsLeast (cellsEPlus r D) c) (hB : eMinus r D = ⊥) :
    IsLeast {N | Stab r D N} (area c) := by
  refine ⟨(stab_iff hD h).2 ⟨fun c₁ h1 => by rw [h1.unique hc], fun c₁ h1 => ?_⟩, fun N hN => ?_⟩
  · exact (EReal.coe_ne_bot _ (h1.1.trans hB)).elim
  · exact ((stab_iff hD h).1 hN).1 c hc

/-- Theorem 10.12 (i): if only `c₋` exists, the least stabilizing cutoff is `i₋j₋`. -/
theorem leastCutoff_eq_minus (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D)
    (hc : IsLeast (cellsEMinus r D) c) (hA : ePlus r D = ⊤) :
    IsLeast {N | Stab r D N} (area c) := by
  refine ⟨(stab_iff hD h).2 ⟨fun c₁ h1 => ?_, fun c₁ h1 => by rw [h1.unique hc]⟩, fun N hN => ?_⟩
  · exact (EReal.coe_ne_top _ (h1.1.trans hA)).elim
  · exact ((stab_iff hD h).1 hN).2 c hc

/-- Stabilization at a finite cutoff if `D` is rational or `rD` is a cell root. -/
theorem exists_stab (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D) :
    ∃ N, Stab r D N := by
  have key : ∀ S : Set (ℕ × ℕ), ∃ N, ∀ c, IsLeast S c → area c ≤ N := fun S => by
    by_cases hS : ∃ c, IsLeast S c
    · obtain ⟨c, hc⟩ := hS
      exact ⟨area c, fun c' hc' => by rw [hc'.unique hc]⟩
    · exact ⟨0, fun c hc => (hS ⟨c, hc⟩).elim⟩
  obtain ⟨N₁, h1⟩ := key (cellsEPlus r D)
  obtain ⟨N₂, h2⟩ := key (cellsEMinus r D)
  exact ⟨max N₁ N₂, (stab_iff hD h).2 ⟨fun c hc => (h1 c hc).trans (le_max_left _ _),
    fun c hc => (h2 c hc).trans (le_max_right _ _)⟩⟩

/-- Theorem 10.8, first part: at a rational step the loci are eventually equal to `W_∞`. -/
theorem rational_stab (hD : 0 < D) (hq : ∃ q : ℚ, D = q) (r : ℝ) :
    ∃ N₀, ∀ N, N₀ ≤ N → locus r D N = locusInf r D :=
  exists_stab hD (.inl hq)

/-! ### A finite certificate -/

lemma cells_subset_of_card_le {μ : YoungDiagram} (h : μ.card ≤ N) :
    μ.cells ⊆ Finset.range N ×ˢ Finset.range N := by
  intro c hc
  have h1 := (area_le_card hc).trans h
  rw [area] at h1
  rw [mem_product, mem_range, mem_range]
  constructor <;> nlinarith [Nat.zero_le (c.1 * c.2)]

/-- There are finitely many Young diagrams with at most `N` cells. -/
lemma finite_card_le (N : ℕ) : {μ : YoungDiagram | μ.card ≤ N}.Finite := by
  refine Set.Finite.of_finite_image (f := YoungDiagram.cells) ?_
    fun μ _ ν _ h => YoungDiagram.ext h
  refine (Finset.range N ×ˢ Finset.range N).powerset.finite_toSet.subset ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact mem_coe.2 (mem_powerset.2 (cells_subset_of_card_le hμ))

/-- Corollary 10.9: at a rational step finitely many partitions decide `W_∞(r, d)`. -/
theorem finite_certificate (hD : 0 < D) (hq : ∃ q : ℚ, D = q) (r : ℝ) :
    ∃ F : Finset YoungDiagram, locusInf r D = ⋂ μ ∈ F, {s | 0 ≤ pivot r D μ s} := by
  obtain ⟨N, hN⟩ := rational_stab hD hq r
  refine ⟨(finite_card_le N).toFinset, ?_⟩
  rw [← hN N le_rfl]
  ext s
  simp [locus]

/-! ### Duality of the stabilization degree -/

/-- Corollary 10.10: a cutoff is stabilizing at `(-rD, 4/d)` if and only if it is stabilizing at
`(r, d)`. -/
theorem stab_transpose (hD : 0 < D) : Stab (-(r * D)) (1 / D) N ↔ Stab r D N := by
  have hinj : Function.Injective fun s : ℝ => -s / D := fun s t hst => by
    simpa [hD.ne', div_left_inj'] using hst
  rw [stab_iff_eq, stab_iff_eq, locus_transpose hD, locusInf_transpose hD,
    hinj.image_injective.eq_iff]

/-- Corollary 10.10: the least stabilizing cutoffs at `(-rD, 4/d)` and `(r, d)` agree; if one side
has none, neither has the other. -/
theorem leastCutoff_transpose (hD : 0 < D) :
    IsLeast {N | Stab (-(r * D)) (1 / D) N} N ↔ IsLeast {N | Stab r D N} N := by
  simp only [stab_transpose hD]

end GindikinRank
