/-
"The Barnes--Gindikin Symbol at Fractional Rank", Theorem 10.12 (iii): an irrational step `D` with
`rD` not a cell root. Then `e₋ = e₊ = rD`, the sets `R₊` and `R₋` are infinite and accumulate only
at `rD`, and no cutoff is stabilizing. With Theorem 10.12 (i) this gives Corollary 10.13: the loci
are eventually constant if and only if `D` is rational or `rD` is a cell root.
-/
import GindikinRank.Stabilize
import Mathlib.Topology.DiscreteSubset

namespace GindikinRank

open Filter Topology

variable {r D s : ℝ} {N : ℕ} {c c' c₀ c₁ : ℕ × ℕ}

/-! ### A set that accumulates only at one point -/

/-- `S` accumulates at `x` and only there: it has points arbitrarily near `x`, and finitely many
at a distance at least `ε`. -/
lemma infinite_and_accPt {S : Set ℝ} {x : ℝ} (hx : x ∉ S)
    (h1 : ∀ ε > 0, ∃ s ∈ S, |s - x| < ε) (h2 : ∀ ε > 0, {s ∈ S | ε ≤ |s - x|}.Finite) :
    S.Infinite ∧ ∀ y, AccPt y (𝓟 S) ↔ y = x := by
  have h3 : AccPt x (𝓟 S) := by
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨ε, hε, h4⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨s, hs, h5⟩ := h1 ε hε
    exact ⟨s, ⟨h4 (by rwa [Metric.mem_ball, Real.dist_eq]), hs⟩, fun h6 => hx (h6 ▸ hs)⟩
  refine ⟨Set.Infinite.of_accPt h3, fun y => ⟨fun hy => ?_, fun h => h ▸ h3⟩⟩
  by_contra hne
  have h4 : 0 < |y - x| / 2 := by have := abs_pos.2 (sub_ne_zero.2 hne); linarith
  have h5 : Metric.ball y (|y - x| / 2) ∈ 𝓝 y := Metric.ball_mem_nhds y h4
  refine Set.Infinite.of_accPt (hy.nhds_inter h5) ((h2 _ h4).subset ?_)
  rintro s ⟨hs, hsS⟩
  refine ⟨hsS, ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hs
  have h6 := abs_sub_le y s x
  rw [abs_sub_comm y s] at h6
  linarith

/-! ### The part of the locus above `rD` -/

/-- `e₊ = x`. -/
theorem ePlus_eq_of_irrational (hD : 0 < D) (h : Irrational D) (hx : r * D ∉ contentSet D) :
    ePlus r D = ((r * D : ℝ) : EReal) := by
  refine le_antisymm (not_lt.1 fun h1 => ?_) (le_ePlus r D)
  obtain ⟨y, h2, h3⟩ := EReal.lt_iff_exists_real_btwn.1 h1
  obtain ⟨c, -, h4⟩ := exists_root_near hD h (EReal.coe_lt_coe_iff.1 h2) 0
  exact (le_ePlus_iff.1 h3.le c ((mem_cellsA_iff_of_notMem hx).2 h4.1)).not_gt h4.2

/-- `R₊` has points arbitrarily near `x`: the first row with a root in `(x, x + ε)` contains a
cell with a root in `R₊`. -/
lemma recPlus_near (hD : 0 < D) (h : Irrational D) (hx : r * D ∉ contentSet D) {ε : ℝ}
    (hε : 0 < ε) : ∃ s ∈ recPlus r D, |s - r * D| < ε := by
  classical
  have h1 : ∃ p, ∃ c : ℕ × ℕ, c.1 = p ∧ root D c ∈ Set.Ioo (r * D) (r * D + ε) := by
    obtain ⟨c, -, hc⟩ := exists_root_near hD h (lt_add_of_pos_right (r * D) hε) 0
    exact ⟨_, c, rfl, hc⟩
  obtain ⟨c, h2, h3⟩ := Nat.find_spec h1
  refine ⟨root D c, ⟨c, (mem_cellsA_iff_of_notMem hx).2 h3.1, rfl, fun c' hc' h4 h5 => ?_⟩, ?_⟩
  · exact Nat.find_min h1 (h2 ▸ h4) ⟨c', rfl, hc'.1, h5.trans h3.2⟩
  · rw [abs_of_pos (sub_pos.2 h3.1)]; linarith [h3.2]

/-- `R₊` has finitely many points above `x + ε`: they come from the rows up to one that has a root
in `(x, x + ε)`. -/
lemma recPlus_far (hD : 0 < D) (h : Irrational D) (hx : r * D ∉ contentSet D) {ε : ℝ}
    (hε : 0 < ε) : {s ∈ recPlus r D | ε ≤ |s - r * D|}.Finite := by
  obtain ⟨c, -, hc⟩ := exists_root_near hD h (lt_add_of_pos_right (r * D) hε) 0
  refine ((finite_row_le D (r * D) c.1).image (root D)).subset ?_
  rintro s ⟨⟨c₁, h1, rfl, h2⟩, h3⟩
  rw [abs_of_pos (sub_pos.2 h1.1)] at h3
  refine ⟨c₁, ⟨not_lt.1 fun h4 => ?_, h1.1.le⟩, rfl⟩
  exact h2 c ((mem_cellsA_iff_of_notMem hx).2 hc.1) h4 (by linarith [hc.2])

/-- `R₊` is infinite, and `x = rD` is its only accumulation point. -/
theorem recPlus_infinite_accPt (hD : 0 < D) (h : Irrational D) (hx : r * D ∉ contentSet D) :
    (recPlus r D).Infinite ∧ ∀ y, AccPt y (𝓟 (recPlus r D)) ↔ y = r * D :=
  infinite_and_accPt (fun h1 => (lt_of_mem_recPlus h1).ne rfl)
    (fun _ => recPlus_near hD h hx) fun _ => recPlus_far hD h hx

/-! ### The part of the locus below `rD` -/

lemma irrational_one_div (h : Irrational D) : Irrational (1 / D) := by
  rw [one_div]; exact h.inv

/-- `e₋ = x`. -/
theorem eMinus_eq_of_irrational (hD : 0 < D) (h : Irrational D) (hx : r * D ∉ contentSet D) :
    eMinus r D = ((r * D : ℝ) : EReal) := by
  rw [eq_comm, coe_eq_eMinus_dual hD, ← dual_point, eq_comm]
  exact ePlus_eq_of_irrational (one_div_pos.2 hD) (irrational_one_div h)
    (by rwa [dual_mem_contentSet hD])

lemma dual_dist (hD : 0 < D) (s : ℝ) :
    |-s / D - -(r * D) * (1 / D)| = |s - r * D| / D := by
  rw [dual_point, ← sub_div, abs_div, abs_of_pos hD, neg_sub_neg, abs_sub_comm]

/-- `R₋` is infinite, and `x = rD` is its only accumulation point. -/
theorem recMinus_infinite_accPt (hD : 0 < D) (h : Irrational D) (hx : r * D ∉ contentSet D) :
    (recMinus r D).Infinite ∧ ∀ y, AccPt y (𝓟 (recMinus r D)) ↔ y = r * D := by
  have hD' := one_div_pos.2 hD
  have h' := irrational_one_div h
  have hx' : -(r * D) * (1 / D) ∉ contentSet (1 / D) := by rwa [dual_mem_contentSet hD]
  refine infinite_and_accPt (fun h1 => (lt_of_mem_recMinus h1).ne rfl) (fun ε hε => ?_)
    fun ε hε => ?_
  · obtain ⟨t, h1, h2⟩ := recPlus_near hD' h' hx' (div_pos hε hD)
    have h3 : t = -(-(t * D)) / D := by field_simp
    rw [h3, dual_dist hD, div_lt_div_iff_of_pos_right hD] at h2
    rw [h3] at h1
    exact ⟨_, (mem_recMinus_iff hD).2 h1, h2⟩
  · refine ((recPlus_far hD' h' hx' (div_pos hε hD)).preimage
      (f := fun s => -s / D) fun s _ t _ hst => ?_).subset ?_
    · simpa [hD.ne', div_left_inj'] using hst
    · rintro s ⟨h1, h2⟩
      refine ⟨(mem_recMinus_iff hD).1 h1, ?_⟩
      rwa [dual_dist hD, div_le_div_iff_of_pos_right hD]

/-! ### No cutoff is stabilizing -/

/-- Every `W_N` contains a neighborhood of `x = rD`, if `x` is not a cell root. -/
theorem locus_mem_nhds (hD : 0 < D) (hx : r * D ∉ contentSet D) (N : ℕ) :
    locus r D N ∈ 𝓝 (r * D) := by
  have h1 : ∀ᶠ s in 𝓝 (r * D), ∀ c ∈ {c : ℕ × ℕ | area c ≤ N}, root D c ∉ Set.uIoo (r * D) s := by
    rw [eventually_all_finite (finite_area_le N)]
    intro c _
    have h2 : 0 < |root D c - r * D| := abs_pos.2 (sub_ne_zero.2 fun h => hx ⟨c, h⟩)
    filter_upwards [Metric.ball_mem_nhds _ h2] with s hs h3
    rw [Metric.mem_ball, Real.dist_eq] at hs
    rw [Set.uIoo_eq_union] at h3
    rcases h3 with h3 | h3
    · rw [abs_of_pos (sub_pos.2 h3.1), abs_of_pos (sub_pos.2 (h3.1.trans h3.2))] at hs
      linarith [h3.2]
    · rw [abs_of_neg (sub_neg.2 h3.2), abs_of_neg (sub_neg.2 (h3.1.trans h3.2))] at hs
      linarith [h3.1]
  filter_upwards [h1] with s hs
  exact (mem_locus_iff hD).2 fun c hN hc => (hs c hN hc).elim

/-- `W_∞` is countable, at an irrational step with `rD` not a root. -/
lemma countable_locusInf (hD : 0 < D) (h : Irrational D) (hx : r * D ∉ contentSet D) :
    (locusInf r D).Countable := by
  refine ((countable_contentSet D).insert (r * D)).mono fun s hs => ?_
  rw [locusInf_eq hD, ePlus_eq_of_irrational hD h hx, eMinus_eq_of_irrational hD h hx] at hs
  rcases hs with (⟨c, -, rfl, -⟩ | ⟨h1, h2⟩) | ⟨c, -, rfl, -⟩
  · exact .inr ⟨c, rfl⟩
  · exact .inl (le_antisymm (EReal.coe_le_coe_iff.1 h2) (EReal.coe_le_coe_iff.1 h1))
  · exact .inr ⟨c, rfl⟩

/-- `W_∞` contains no interval. -/
theorem not_Ioo_subset_locusInf (hD : 0 < D) (h : Irrational D) (hx : r * D ∉ contentSet D)
    {u v : ℝ} (huv : u < v) : ¬ Set.Ioo u v ⊆ locusInf r D := by
  intro hs
  obtain ⟨s, h1, h2⟩ := ((countable_locusInf hD h hx).dense_compl ℝ).exists_between huv
  exact h1 (hs h2)

/-- No cutoff is stabilizing. -/
theorem not_stab_of_irrational (hD : 0 < D) (h : Irrational D) (hx : r * D ∉ contentSet D)
    (N : ℕ) : ¬ Stab r D N := by
  intro hN
  have h1 := locus_mem_nhds hD hx N
  rw [hN N le_rfl] at h1
  obtain ⟨u, v, h2, h3⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
  exact not_Ioo_subset_locusInf hD h hx (h2.1.trans h2.2) h3

/-- Theorem 10.12 (iii): for irrational `D` and `x = rD` not a cell root, `e₋ = e₊ = x`; the sets
`R₊` and `R₋` are infinite and `x` is their only accumulation point; no cutoff is stabilizing;
every `W_N` contains a neighborhood of `x`, and `W_∞` contains no interval. -/
theorem irrational_step (hD : 0 < D) (h : Irrational D) (hx : r * D ∉ contentSet D) :
    (eMinus r D = ((r * D : ℝ) : EReal) ∧ ePlus r D = ((r * D : ℝ) : EReal)) ∧
    ((recPlus r D).Infinite ∧ ∀ y, AccPt y (𝓟 (recPlus r D)) ↔ y = r * D) ∧
    ((recMinus r D).Infinite ∧ ∀ y, AccPt y (𝓟 (recMinus r D)) ↔ y = r * D) ∧
    (∀ N, ¬ Stab r D N) ∧ (∀ N, locus r D N ∈ 𝓝 (r * D)) ∧
    ∀ u v, u < v → ¬ Set.Ioo u v ⊆ locusInf r D :=
  ⟨⟨eMinus_eq_of_irrational hD h hx, ePlus_eq_of_irrational hD h hx⟩,
    recPlus_infinite_accPt hD h hx, recMinus_infinite_accPt hD h hx,
    not_stab_of_irrational hD h hx, locus_mem_nhds hD hx,
    fun _ _ => not_Ioo_subset_locusInf hD h hx⟩

/-! ### Corollary 10.13 -/

/-- If the loci are constant from a cutoff on, their constant value is `W_∞`. -/
lemma eventually_const_iff (r D : ℝ) :
    (∃ N₀, ∀ N, N₀ ≤ N → locus r D N = locus r D N₀) ↔ ∃ N, Stab r D N := by
  refine exists_congr fun N₀ => ⟨fun h => stab_iff_eq.2 ?_, fun h N hN => ?_⟩
  · refine Set.Subset.antisymm (fun s hs => ?_) (locusInf_subset r D N₀)
    rw [locusInf_eq_iInter, Set.mem_iInter]
    intro N
    rcases le_total N₀ N with h1 | h1
    · rw [h N h1]; exact hs
    · exact locus_anti r D h1 hs
  · rw [h N hN, h N₀ le_rfl]

/-- Corollary 10.13: the loci `W_N(r, d)` are eventually constant in `N` if and only if `D` is
rational or `rD` is a cell root. -/
theorem eventually_const_iff_rational (hD : 0 < D) (r : ℝ) :
    (∃ N₀, ∀ N, N₀ ≤ N → locus r D N = locus r D N₀) ↔
      (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D := by
  rw [eventually_const_iff]
  refine ⟨fun ⟨N, hN⟩ => ?_, exists_stab hD⟩
  by_contra! h
  exact not_stab_of_irrational hD (fun ⟨q, hq⟩ => h.1 q hq.symm) h.2 N hN

end GindikinRank
