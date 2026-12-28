/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3, after Corollary 12.4: the measure at
the retained points `s = j D`.

For `r > 0` nonintegral and `1 ≤ j ≤ ⌈r⌉` the law of `(ω, ρ)` is the image of the `j`-variable
Laguerre law
`const · ∏_i x_i^{(r-j+1)D-1} e^{-x_i} ∏_{i<k} |x_i - x_k|^{2D} dx` on `x_1 ≥ … ≥ x_j ≥ 0`
under `ρ = ∑ x_i`, `u_i = x_i / ρ` and `v = 0` (`laguerre_law`). `laguerre_law_of_lt` has the same
statement for all real `r > j - 1`, so also for integers `r ≥ j`.
-/
import JackFunctions.LaguerreIntegral
import JackFunctions.ConeUniqueness
import GindikinRank.Ladder

namespace JackFunctions

open Finset MvPolynomial GindikinRank MeasureTheory ProbabilityTheory

variable {a D r : ℝ} {j : ℕ}

/-! ### The law -/

/-- The ordered cone `x_1 ≥ … ≥ x_j ≥ 0`. -/
def orderedCone (j : ℕ) : Set (Fin j → ℝ) := {x | Antitone x ∧ ∀ i, 0 ≤ x i}

/-- The density `∏_i x_i^{(r-j+1)D-1} e^{-x_i} ∏_{i<k} |x_i - x_k|^{2D}`. -/
noncomputable def laguerreDensity (D r : ℝ) (j : ℕ) (x : Fin j → ℝ) : ℝ :=
  (∏ i, x i ^ ((r - j + 1) * D - 1) * Real.exp (-x i)) *
    ∏ p : Fin j × Fin j with p.1 < p.2, |x p.1 - x p.2| ^ (2 * D)

/-- **The `j`-variable Laguerre law**: the density on the ordered cone, divided by its integral. -/
noncomputable def laguerreLaw (D r : ℝ) (j : ℕ) : Measure (Fin j → ℝ) :=
  (volume.restrict (orderedCone j)).withDensity fun x =>
    ENNReal.ofReal (laguerreDensity D r j x / ∫ y in orderedCone j, laguerreDensity D r j y)

/-- The sequences `u = (x_1 / ρ, …, x_j / ρ, 0, …)`, `ρ = ∑ x_i`, and `v = 0`. -/
noncomputable def normSeq (x : Fin j → ℝ) : (ℕ → ℝ) × (ℕ → ℝ) :=
  (fun i => if h : i < j then x ⟨i, h⟩ / ∑ k, x k else 0, 0)

open Classical in
/-- A point of `Ω`, with a fixed point outside `Ω`. -/
noncomputable def toThoma (w : (ℕ → ℝ) × (ℕ → ℝ)) : Thoma :=
  if h : w ∈ thomaSet then ⟨w, h⟩ else rowPoint

/-- **The map of the paper** to the Thoma cone: `ρ = ∑ x_i`, `u_i = x_i / ρ` and `v = 0`. For `x` in
the ordered cone with `ρ > 0` the pair `(u, 0)` belongs to `Ω` (`normSeq_mem`). -/
noncomputable def conePoint (x : Fin j → ℝ) : Thoma × ℝ := (toThoma (normSeq x), ∑ i, x i)

lemma normSeq_mem {x : Fin j → ℝ} (hx : x ∈ orderedCone j) (h0 : 0 < ∑ i, x i) :
    normSeq x ∈ thomaSet := by
  have h1 : ∀ i, 0 ≤ (normSeq x).1 i := fun i => by
    change 0 ≤ if h : i < j then x ⟨i, h⟩ / ∑ k, x k else 0
    split_ifs with h
    · exact div_nonneg (hx.2 _) h0.le
    · exact le_rfl
  refine ⟨fun i k hik => ?_, fun _ _ _ => le_rfl, h1, fun _ => le_rfl, fun N => ?_⟩
  · by_cases hk : k < j
    · have hi := lt_of_le_of_lt hik hk
      change (if h : k < j then x ⟨k, h⟩ / ∑ k, x k else 0) ≤
        if h : i < j then x ⟨i, h⟩ / ∑ k, x k else 0
      rw [dite_eq_left hk, dite_eq_left hi]
      exact div_le_div_of_nonneg_right (hx.1 hik) h0.le
    · have h2 : (normSeq x).1 k = 0 := dite_eq_right hk
      rw [h2]; exact h1 i
  · have h2 : ∑ i ∈ range (max N j), (normSeq x).1 i = 1 := by
      rw [← sum_subset (range_subset_range.2 (le_max_right N j)) fun i _ hi =>
        dite_eq_right fun h => hi (mem_range.2 h), ← Fin.sum_univ_eq_sum_range]
      have h3 : ∀ i : Fin j, (normSeq x).1 i = x i / ∑ k, x k := fun i => dite_eq_left i.2
      rw [sum_congr rfl fun i _ => h3 i, ← sum_div, div_self h0.ne']
    rw [← h2]
    change ∑ i ∈ range N, ((normSeq x).1 i + 0) ≤ _
    simp only [add_zero]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (le_max_left N j))
      fun i _ _ => h1 i

lemma measurable_conePoint : Measurable (conePoint : (Fin j → ℝ) → Thoma × ℝ) := by
  have hs : Measurable fun x : Fin j → ℝ => ∑ i, x i := by fun_prop
  have h1 : Measurable (normSeq : (Fin j → ℝ) → _) := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun i => ?_) measurable_const
    by_cases h : i < j
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply _).div hs
    · simp only [dite_eq_right h]
      exact measurable_const
  have h2 : Measurable toThoma := by
    classical
    exact Measurable.dite (s := thomaSet) (f := fun w => w) measurable_id
      (g := fun _ => rowPoint) measurable_const isClosed_thomaSet.measurableSet
  exact (h2.comp h1).prodMk hs

/-- A symmetric function at the image of `x` is its value at the variables `x_1, …, x_j`. -/
lemma coneEval_conePoint (D : ℝ) {x : Fin j → ℝ} (hx : x ∈ orderedCone j) (h0 : 0 < ∑ i, x i)
    (f : SymF) : coneEval D (conePoint x) f = eval x (toVars j f) := by
  have h1 : (conePoint x).1.1 = normSeq x := by
    change (toThoma (normSeq x)).1 = _
    rw [toThoma, dite_eq_left (normSeq_mem hx h0)]
  have h2 : coneEval D (conePoint x) = (aeval x).comp (toVars j) := algHom_ext fun k => by
    have h3 := thomaEval_of_finite D (fun i => x i / ∑ k, x k)
      (by rw [← sum_div, div_self h0.ne']) (X k)
    have h4 : thomaPow D (normSeq x) k = ∑ i, (x i / ∑ k, x k) ^ (k + 1) := by
      rw [← thomaEval_X]
      refine h3.trans ?_
      rw [toVars_X, psum, map_sum]
      simp
    rw [AlgHom.comp_apply, toVars_X, psum, map_sum, coneEval, aeval_X, h1, h4]
    change (∑ i, x i) ^ (k + 1) * _ = _
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_pow, aeval_X, ← mul_pow, mul_div_cancel₀ _ h0.ne']
  rw [h2]
  rfl

/-! ### The product of gamma laws and the ordered cone -/

/-- The density of the product of gamma laws. -/
lemma gammaPi_eq (ha : 0 < a) (n : ℕ) : gammaPi n a =
    (volume.restrict (Set.univ.pi fun _ : Fin n => Set.Ioi (0 : ℝ))).withDensity fun x =>
      ENNReal.ofReal (∏ i, (1 / Real.Gamma a * (x i ^ (a - 1) * Real.exp (-x i)))) := by
  have := (hasMoments_gamma ha).prob
  have hΓ := Real.Gamma_pos_of_pos ha
  set d : ℝ → ℝ := fun t => 1 / Real.Gamma a * (t ^ (a - 1) * Real.exp (-t)) with hd
  have hdm : Measurable d := by fun_prop
  have hd0 : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ d t := fun t ht => by
    have : (0 : ℝ) < t := ht
    positivity
  have hdi : IntegrableOn d (Set.Ioi 0) := by
    have h1 := (integrableOn_of_gamma ha (integrable_const (1 : ℝ))).const_mul (1 / Real.Gamma a)
    exact h1.congr (.of_forall fun t => by simp only [hd, mul_one])
  refine Measure.pi_eq fun s hs => ?_
  have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  set g : Fin n → ℝ → ℝ := fun i => (s i ∩ Set.Ioi 0).indicator d
  have hsi : ∀ i, MeasurableSet (s i ∩ Set.Ioi (0 : ℝ)) := fun i => (hs i).inter measurableSet_Ioi
  have hg0 : ∀ i t, 0 ≤ g i t := fun i t => Set.indicator_nonneg (fun t ht => hd0 t ht.2) t
  have hgi : ∀ i, Integrable (g i) := fun i =>
    (integrable_indicator_iff (hsi i)).2 (hdi.mono_set Set.inter_subset_right)
  have h2 : ∀ i, gammaMeasure a 1 (s i) = ENNReal.ofReal (∫ t, g i t) := fun i => by
    rw [gammaMeasure_eq, withDensity_apply _ (hs i), Measure.restrict_restrict (hs i),
      integral_indicator (hsi i), ofReal_integral_eq_lintegral_ofReal
        (hdi.mono_set Set.inter_subset_right)]
    filter_upwards [ae_restrict_mem (hsi i)] with t ht using hd0 t ht.2
  have h3 : (fun x : Fin n → ℝ => ∏ i, g i (x i)) =
      (Set.univ.pi s ∩ Set.univ.pi fun _ => Set.Ioi 0).indicator fun x => ∏ i, d (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s ∩ Set.univ.pi fun _ => Set.Ioi 0
    · rw [Set.indicator_of_mem hx]
      refine prod_congr rfl fun i _ => ?_
      have h4 : x i ∈ s i ∩ Set.Ioi 0 := ⟨hx.1 i (Set.mem_univ i), hx.2 i (Set.mem_univ i)⟩
      exact Set.indicator_of_mem h4 _
    · rw [Set.indicator_of_notMem hx]
      have h4 : ∃ i, x i ∉ s i ∩ Set.Ioi 0 := by
        by_contra h5
        push Not at h5
        exact hx ⟨fun i _ => (h5 i).1, fun i _ => (h5 i).2⟩
      obtain ⟨i, hi⟩ := h4
      exact prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)
  have hpos : MeasurableSet (Set.univ.pi fun _ : Fin n => Set.Ioi (0 : ℝ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  have h4 : Integrable (fun x : Fin n → ℝ => ∏ i, g i (x i)) := Integrable.fintype_prod hgi
  have h5 : IntegrableOn (fun x : Fin n → ℝ => ∏ i, d (x i))
      (Set.univ.pi s ∩ Set.univ.pi fun _ => Set.Ioi 0) := by
    rw [h3] at h4
    exact (integrable_indicator_iff (hbox.inter hpos)).1 h4
  rw [withDensity_apply _ hbox, Measure.restrict_restrict hbox,
    ← ofReal_integral_eq_lintegral_ofReal h5, ← integral_indicator (hbox.inter hpos), ← h3,
    integral_fintype_prod_volume_eq_prod, ENNReal.ofReal_prod_of_nonneg fun i _ =>
      integral_nonneg (hg0 i)]
  · exact prod_congr rfl fun i _ => (h2 i).symm
  · filter_upwards [ae_restrict_mem (hbox.inter hpos)] with x hx
    exact prod_nonneg fun i _ => hd0 _ (hx.2 i (Set.mem_univ i))

lemma measurableSet_antitone (j : ℕ) : MeasurableSet {x : Fin j → ℝ | Antitone x} := by
  have h : {x : Fin j → ℝ | Antitone x} =
      ⋂ (i : Fin j) (k : Fin j) (_ : i ≤ k), {x | x k ≤ x i} := by
    ext x; simp [Antitone]
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply k) (measurable_pi_apply i)

lemma measurableSet_orderedCone (j : ℕ) : MeasurableSet (orderedCone j) := by
  have h : orderedCone j = {x : Fin j → ℝ | Antitone x} ∩ ⋂ i, {x | 0 ≤ x i} := by
    ext x; simp [orderedCone]
  rw [h]
  exact (measurableSet_antitone j).inter
    (MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i))

lemma vdm_perm (D : ℝ) (σ : Equiv.Perm (Fin j)) (x : Fin j → ℝ) :
    vdm D (fun i => x (σ i)) = vdm D x := by
  -- the square is the product over all ordered pairs
  have h1 : ∀ y : Fin j → ℝ, vdm D y * vdm D y =
      ∏ p : Fin j × Fin j with p.1 ≠ p.2, |y p.1 - y p.2| ^ (2 * D) := fun y => by
    have h2 : (univ.filter fun p : Fin j × Fin j => p.1 ≠ p.2) =
        pairs j ∪ (pairs j).map (Equiv.prodComm _ _).toEmbedding := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_map_equiv, pairs,
        Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      exact ne_iff_lt_or_gt
    have h3 : Disjoint (pairs j) ((pairs j).map (Equiv.prodComm _ _).toEmbedding) := by
      refine disjoint_left.2 fun p hp hp' => ?_
      simp only [mem_filter, mem_univ, true_and, mem_map_equiv, pairs, Equiv.prodComm_symm,
        Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at hp hp'
      exact lt_asymm hp hp'
    rw [h2, prod_union h3, prod_map]
    congr 1
    exact prod_congr rfl fun p _ => by
      simp only [Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      rw [abs_sub_comm]
  have h2 : vdm D (fun i => x (σ i)) * vdm D (fun i => x (σ i)) = vdm D x * vdm D x := by
    rw [h1, h1]
    refine prod_equiv (Equiv.prodCongr σ σ) (fun p => ?_) fun p _ => rfl
    simp
  have h3 := vdm_nonneg D x
  have h4 := vdm_nonneg D fun i => x (σ i)
  nlinarith [mul_self_eq_mul_self_iff.1 h2 |>.elim id fun h => by linarith]

/-- The integral over the ordered part, for a symmetric function. -/
lemma integral_antitone (ha : 0 < a) (hD : 0 < D) {F : MvPolynomial (Fin j) ℝ}
    (hF : F.IsSymmetric) : ∫ x, vdm D x * eval x F ∂(gammaPi j a) =
      (j.factorial : ℝ) * ∫ x in {x | Antitone x}, vdm D x * eval x F ∂(gammaPi j a) := by
  classical
  have := (hasMoments_gamma ha).prob
  set G : (Fin j → ℝ) → ℝ := fun x => vdm D x * eval x F
  have hG : Integrable G (gammaPi j a) := integrable_vdm_mul ha hD F
  set A : Set (Fin j → ℝ) := {x | Antitone x}
  have hA : MeasurableSet A := measurableSet_antitone j
  have hGσ : ∀ (σ : Equiv.Perm (Fin j)) x, G (fun i => x (σ i)) = G x := fun σ x => by
    change vdm D _ * eval _ F = _
    rw [vdm_perm]
    congr 1
    have h1 := congrArg (eval x) (hF σ)
    rw [eval_rename] at h1
    exact h1
  -- exactly one permutation sorts `x` if `V(x) ≠ 0`
  have h1 : ∀ x, G x = ∑ σ : Equiv.Perm (Fin j), A.indicator G (fun i => x (σ i)) := fun x => by
    by_cases hx : Function.Injective x
    · set τ := Tuple.sort fun i => -x i
      have h2 : (fun i => x (τ i)) ∈ A := fun i k hik => by
        have h3 := Tuple.monotone_sort (fun i => -x i) hik
        simpa using h3
      rw [sum_eq_single_of_mem τ (mem_univ _) fun σ _ hσ => ?_, Set.indicator_of_mem h2, hGσ]
      refine Set.indicator_of_notMem (fun h3 => hσ ?_) _
      have e1 : StrictMono fun i => -x (σ i) := fun i k h =>
        neg_lt_neg (h3.strictAnti_of_injective (hx.comp σ.injective) h)
      have e2 : StrictMono fun i => -x (τ i) := fun i k h =>
        neg_lt_neg (h2.strictAnti_of_injective (hx.comp τ.injective) h)
      have e3 : Set.range (fun i => -x (σ i)) = Set.range fun i => -x (τ i) := by
        rw [show (fun i => -x (σ i)) = (fun i => -x i) ∘ σ from rfl,
          show (fun i => -x (τ i)) = (fun i => -x i) ∘ τ from rfl,
          σ.surjective.range_comp, τ.surjective.range_comp]
      have e4 := (e1.range_inj_of_wellFoundedLT e2).1 e3
      exact Equiv.ext fun i => hx (neg_injective (congrFun e4 i))
    · have h2 : ∀ y : Fin j → ℝ, ¬Function.Injective y → G y = 0 := fun y hy => by
        have h3 : ∃ p ∈ pairs j, y p.1 = y p.2 := by
          simp only [Function.Injective, not_forall] at hy
          obtain ⟨i, k, h4, h5⟩ := hy
          rcases lt_or_gt_of_ne h5 with h6 | h6
          · exact ⟨(i, k), mem_filter.2 ⟨mem_univ _, h6⟩, h4⟩
          · exact ⟨(k, i), mem_filter.2 ⟨mem_univ _, h6⟩, h4.symm⟩
        obtain ⟨p, hp, h4⟩ := h3
        change vdm D y * _ = 0
        rw [vdm, prod_eq_zero hp (by rw [h4, sub_self, abs_zero, Real.zero_rpow (by positivity)]),
          zero_mul]
      rw [h2 x hx]
      refine (sum_eq_zero fun σ _ => ?_).symm
      refine Set.indicator_apply_eq_zero.2 fun _ => h2 _ fun h3 => hx ?_
      have h4 := h3.comp σ.symm.injective
      simpa [Function.comp_def] using h4
  have h2 : ∀ σ : Equiv.Perm (Fin j), MeasurePreserving
      (fun x : Fin j → ℝ => fun i => x (σ i)) (gammaPi j a) (gammaPi j a) := fun σ => by
    have h3 := measurePreserving_piCongrLeft (α := fun _ : Fin j => ℝ)
      (fun _ : Fin j => gammaMeasure a 1) σ.symm
    have h4 : (fun x : Fin j → ℝ => fun i => x (σ i)) =
        MeasurableEquiv.piCongrLeft (fun _ : Fin j => ℝ) σ.symm := by
      funext x i
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      simp
    rw [h4]; exact h3
  have hI : Integrable (A.indicator G) (gammaPi j a) := hG.indicator hA
  have h3 : ∀ σ : Equiv.Perm (Fin j), ∫ x, A.indicator G (fun i => x (σ i)) ∂(gammaPi j a) =
      ∫ x in A, G x ∂(gammaPi j a) := fun σ => by
    have h4 := integral_map (μ := gammaPi j a) (h2 σ).aemeasurable (f := A.indicator G)
      (by rw [(h2 σ).map_eq]; exact hI.aestronglyMeasurable)
    rw [(h2 σ).map_eq, integral_indicator hA] at h4
    exact h4.symm
  calc ∫ x, G x ∂(gammaPi j a)
      = ∫ x, ∑ σ : Equiv.Perm (Fin j), A.indicator G (fun i => x (σ i)) ∂(gammaPi j a) :=
        integral_congr_ae (.of_forall h1)
    _ = ∑ σ : Equiv.Perm (Fin j), ∫ x in A, G x ∂(gammaPi j a) := by
        have h4 : ∀ σ : Equiv.Perm (Fin j), Integrable
            (fun x => A.indicator G (fun i => x (σ i))) (gammaPi j a) := fun σ =>
          (h2 σ).integrable_comp_of_integrable hI
        rw [integral_finsetSum _ fun σ _ => h4 σ]
        exact sum_congr rfl fun σ _ => h3 σ
    _ = _ := by rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-! ### The law through the gamma laws -/

lemma ae_pos_gammaPi (ha : 0 < a) (n : ℕ) : ∀ᵐ x ∂(gammaPi n a), ∀ i, 0 < x i := by
  rw [gammaPi_eq ha]
  refine withDensity_absolutelyContinuous _ _ |>.ae_le ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] with x hx i
  exact hx i (Set.mem_univ i)

/-- `∫ V` over the ordered part. -/
noncomputable def orderedMass (D a : ℝ) (j : ℕ) : ℝ :=
  ∫ x in {x : Fin j → ℝ | Antitone x}, vdm D x ∂(gammaPi j a)

lemma orderedMass_pos (ha : 0 < a) (hD : 0 < D) (j : ℕ) : 0 < orderedMass D a j := by
  have h1 := integral_antitone ha hD (IsSymmetric.one (σ := Fin j) (R := ℝ))
  simp only [map_one, mul_one] at h1
  have h2 := integral_vdm_pos (n := j) ha hD
  rw [h1] at h2
  exact pos_of_mul_pos_right h2 (by positivity)

/-- The Laguerre law has the density `V / ∫ V` for the product of gamma laws on the ordered part. -/
lemma laguerreLaw_eq (hr : 0 < (r - j + 1) * D) : laguerreLaw D r j =
    ((gammaPi j ((r - j + 1) * D)).restrict {x | Antitone x}).withDensity fun x =>
      ENNReal.ofReal (vdm D x / orderedMass D ((r - j + 1) * D) j) := by
  set a := (r - j + 1) * D with ha
  have hΓ := Real.Gamma_pos_of_pos hr
  set A : Set (Fin j → ℝ) := {x | Antitone x}
  have hA : MeasurableSet A := measurableSet_antitone j
  set K : ℝ := (1 / Real.Gamma a) ^ j
  have hK : 0 < K := by positivity
  set W : (Fin j → ℝ) → ℝ := fun x => ∏ i, x i ^ (a - 1) * Real.exp (-x i)
  have hWm : Measurable W := by fun_prop
  have hδ : ∀ x : Fin j → ℝ, ∏ i, (1 / Real.Gamma a * (x i ^ (a - 1) * Real.exp (-x i))) =
      K * W x := fun x => by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hL : ∀ x : Fin j → ℝ, laguerreDensity D r j x = W x * vdm D x := fun x => rfl
  -- the faces `x_i = 0` have volume zero
  have h1 : (volume.restrict (Set.univ.pi fun _ : Fin j => Set.Ioi (0 : ℝ))).restrict A =
      volume.restrict (orderedCone j) := by
    rw [Measure.restrict_restrict hA]
    refine Measure.restrict_congr_set ?_
    have h2 : ∀ᵐ x : Fin j → ℝ, ∀ i, x i ≠ 0 := ae_all_iff.2 fun i => by
      have h3 : (volume : Measure (Fin j → ℝ)) {x | x i = 0} = 0 := by
        rw [volume_pi]; exact Measure.pi_hyperplane _ i 0
      simpa [ae_iff] using h3
    filter_upwards [h2] with x hx
    refine propext ⟨fun h => ⟨h.1, fun i => (h.2 i (Set.mem_univ i)).le⟩, fun h => ⟨h.1, ?_⟩⟩
    exact fun i _ => lt_of_le_of_ne (h.2 i) (hx i).symm
  have h2 : (gammaPi j a).restrict A = (volume.restrict (orderedCone j)).withDensity fun x =>
      ENNReal.ofReal (K * W x) := by
    rw [gammaPi_eq hr, restrict_withDensity hA, h1]
    simp only [hδ]
  have hKm : Measurable fun x => ENNReal.ofReal (K * W x) := (hWm.const_mul K).ennreal_ofReal
  have hW0 : ∀ x ∈ orderedCone j, 0 ≤ W x := fun x hx =>
    prod_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hx.2 i) _) (Real.exp_pos _).le
  have h3 : orderedMass D a j = K * ∫ y in orderedCone j, laguerreDensity D r j y := by
    rw [orderedMass, h2, integral_withDensity_eq_integral_toReal_smul hKm
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_orderedCone j) fun x hx => ?_
    change (ENNReal.ofReal (K * W x)).toReal • vdm D x = K * laguerreDensity D r j x
    rw [ENNReal.toReal_ofReal (mul_nonneg hK.le (hW0 x hx)), hL, smul_eq_mul, mul_assoc]
  have hVm : Measurable fun x : Fin j → ℝ =>
      ENNReal.ofReal (vdm D x / orderedMass D a j) :=
    ((measurable_vdm D).div_const _).ennreal_ofReal
  rw [h2, ← withDensity_mul _ hKm hVm, laguerreLaw]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_orderedCone j)] with x hx
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (mul_nonneg hK.le (hW0 x hx)), h3, hL]
  congr 1
  rw [mul_div_assoc', mul_assoc, mul_div_mul_left _ _ hK.ne']

lemma measurable_lawDensity (D m : ℝ) :
    Measurable fun x : Fin j → ℝ => ENNReal.ofReal (vdm D x / m) :=
  ((measurable_vdm D).div_const _).ennreal_ofReal

/-- Integrals for the Laguerre law. -/
lemma integral_laguerreLaw (hD : 0 < D) (hr : 0 < (r - j + 1) * D) (H : (Fin j → ℝ) → ℝ) :
    ∫ x, H x ∂(laguerreLaw D r j) = (orderedMass D ((r - j + 1) * D) j)⁻¹ *
      ∫ x in {x | Antitone x}, vdm D x * H x ∂(gammaPi j ((r - j + 1) * D)) := by
  rw [laguerreLaw_eq hr, integral_withDensity_eq_integral_toReal_smul (measurable_lawDensity D _)
    (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change (ENNReal.ofReal _).toReal • H x = _
  rw [ENNReal.toReal_ofReal (div_nonneg (vdm_nonneg D x) (orderedMass_pos hr hD j).le), smul_eq_mul]
  ring

lemma integrable_laguerreLaw (hD : 0 < D) (hr : 0 < (r - j + 1) * D) {H : (Fin j → ℝ) → ℝ}
    (hH : Integrable (fun x => vdm D x * H x) (gammaPi j ((r - j + 1) * D))) :
    Integrable H (laguerreLaw D r j) := by
  rw [laguerreLaw_eq hr, integrable_withDensity_iff_integrable_smul' (measurable_lawDensity D _)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine ((hH.const_mul (orderedMass D ((r - j + 1) * D) j)⁻¹).restrict).congr
    (.of_forall fun x => ?_)
  change _ = (ENNReal.ofReal _).toReal • H x
  rw [ENNReal.toReal_ofReal (div_nonneg (vdm_nonneg D x) (orderedMass_pos hr hD j).le), smul_eq_mul]
  ring

/-- The Laguerre law is a probability measure. -/
theorem isProbabilityMeasure_laguerreLaw (hD : 0 < D) (hr : 0 < (r - j + 1) * D) :
    IsProbabilityMeasure (laguerreLaw D r j) := by
  have hm := orderedMass_pos hr hD j
  have hi : Integrable (vdm D : (Fin j → ℝ) → ℝ) (gammaPi j ((r - j + 1) * D)) := by
    simpa using integrable_vdm_mul (n := j) hr hD 1
  refine ⟨?_⟩
  rw [laguerreLaw_eq hr, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.restrict.div_const _)
      (.of_forall fun x => div_nonneg (vdm_nonneg D x) hm.le), integral_div]
  change ENNReal.ofReal (orderedMass D ((r - j + 1) * D) j / _) = 1
  rw [div_self hm.ne', ENNReal.ofReal_one]

/-- The integral of a symmetric function for the Laguerre law is `E f` at `s = j D`. In particular
`P_μ` has the integral `π_μ(j D)`. -/
theorem integral_laguerreLaw_toVars (hD : 0 < D) (hr : 0 < (r - j + 1) * D) (f : SymF) :
    ∫ x, eval x (toVars j f) ∂(laguerreLaw D r j) = lagE hD r (j * D) f := by
  have h1 := integral_antitone hr hD (isSymmetric_toVars j f)
  have h2 := integral_antitone hr hD (IsSymmetric.one (σ := Fin j) (R := ℝ))
  simp only [map_one, mul_one] at h2
  have h3 := integral_vdm_eq (n := j) hD hr f
  have hm := (orderedMass_pos hr hD j).ne'
  have h4 : (j.factorial : ℝ) ≠ 0 := by positivity
  rw [h1, h2, mul_assoc] at h3
  rw [integral_laguerreLaw hD hr, mul_left_cancel₀ h4 h3]
  change _⁻¹ * (orderedMass D ((r - j + 1) * D) j * _) = _
  field_simp

lemma ae_laguerreLaw (hr : 0 < (r - j + 1) * D) (hj : 1 ≤ j) :
    ∀ᵐ x ∂(laguerreLaw D r j), x ∈ orderedCone j ∧ 0 < ∑ i, x i := by
  rw [laguerreLaw_eq hr]
  refine withDensity_absolutelyContinuous _ _ |>.ae_le ?_
  filter_upwards [ae_restrict_mem (measurableSet_antitone j),
    ae_restrict_of_ae (ae_pos_gammaPi hr j)] with x h1 h2
  have : Nonempty (Fin j) := ⟨⟨0, hj⟩⟩
  exact ⟨⟨h1, fun i => (h2 i).le⟩, sum_pos (fun i _ => h2 i) univ_nonempty⟩

lemma coneMeasure_laguerreLaw (hD : 0 < D) (hr : 0 < (r - j + 1) * D) (hj : 1 ≤ j) :
    ConeMeasure ((laguerreLaw D r j).map conePoint) := by
  have := isProbabilityMeasure_laguerreLaw hD hr
  have := (hasMoments_gamma hr).prob
  refine ⟨inferInstance, ?_, 1 / 4, by norm_num, ?_⟩
  · rw [ae_map_iff measurable_conePoint.aemeasurable (measurableSet_lt measurable_const
      measurable_snd)]
    exact (ae_laguerreLaw hr hj).mono fun x hx => hx.2
  · have h0 : Measurable fun p : Thoma × ℝ => Real.exp (1 / 4 * p.2) := by fun_prop
    rw [integrable_map_measure h0.aestronglyMeasurable measurable_conePoint.aemeasurable]
    refine integrable_laguerreLaw hD hr ?_
    have h1 : MemLp (vdm D : (Fin j → ℝ) → ℝ) 2 (gammaPi j ((r - j + 1) * D)) := by
      rw [memLp_two_iff_integrable_sq (measurable_vdm D).aestronglyMeasurable]
      have h2 : PolyBd (vdm D : (Fin j → ℝ) → ℝ) :=
        (polyBd_regV hD le_rfl zero_le_one).mono fun x => by rw [regV_zero]
      simpa only [pow_two] using
        PolyBd.integrable hr (h2.mul h2) ((measurable_vdm D).mul (measurable_vdm D))
    have h3 : MemLp (fun x : Fin j → ℝ => Real.exp (1 / 4 * ∑ i, x i)) 2
        (gammaPi j ((r - j + 1) * D)) := by
      have h4 : Measurable fun x : Fin j → ℝ => Real.exp (1 / 4 * ∑ i, x i) := by fun_prop
      rw [memLp_two_iff_integrable_sq h4.aestronglyMeasurable]
      have h5 : Integrable (fun x : Fin j → ℝ => ∏ i, Real.exp (1 / 2 * x i))
          (gammaPi j ((r - j + 1) * D)) :=
        Integrable.fintype_prod (f := fun _ t => Real.exp (1 / 2 * t))
          fun _ => integrable_exp_gamma hr (by norm_num)
      refine h5.congr (.of_forall fun x => ?_)
      change ∏ i, Real.exp (1 / 2 * x i) = Real.exp (1 / 4 * ∑ i, x i) ^ 2
      rw [← Real.exp_sum, ← mul_sum, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    exact h1.integrable_mul h3

/-! ### The measure at the retained points -/

lemma mul_mem_locusInf (hD : 0 < D) (hj : 1 ≤ j) (hr : (j : ℝ) - 1 < r) :
    (j : ℝ) * D ∈ locusInf r D := fun μ => by
  have h1 : r * D ∈ locusInf (j : ℝ) D := by
    rw [locusInf_int hD hj]
    exact Or.inr (mul_le_mul_of_nonneg_right hr.le hD.le)
  rw [pivot_symm_grid]
  exact h1 μ

/-- **The measure at `s = j D`** for real `r > j - 1`: the image of the `j`-variable Laguerre law
under `ρ = ∑ x_i`, `u_i = x_i / ρ`, `v = 0` is the law of `(ω, ρ)` in Theorem 12.3. -/
theorem laguerre_law_of_lt (hD : 0 < D) (hj : 1 ≤ j) (hr : (j : ℝ) - 1 < r) {M : Measure Thoma}
    (hM : IsMomentMeasure r D (j * D) M) :
    (laguerreLaw D r j).map conePoint = coneLaw M (r * (j * D)) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have ha : 0 < (r - j + 1) * D := mul_pos (by linarith) hD
  have hrs : 0 < r * (j * D) := by
    have : 0 < r := by linarith
    positivity
  have := hM.1
  refine coneMeasure_ext hD (coneMeasure_laguerreLaw hD ha hj) (coneMeasure_coneLaw hrs M)
    fun f => ?_
  rw [integral_coneEval hD hrs hM, ← integral_laguerreLaw_toVars hD ha,
    integral_map measurable_conePoint.aemeasurable (measurable_coneEval D f).aestronglyMeasurable]
  exact integral_congr_ae ((ae_laguerreLaw ha hj).mono fun x hx =>
    coneEval_conePoint D hx.1 hx.2 f)

/-- **The measure at the retained points.** Let `r > 0` be nonintegral and `1 ≤ j ≤ ⌈r⌉`. Then
`j D ∈ W_∞(r, d)`, the `j`-variable Laguerre law is a probability measure, and its image under
`ρ = ∑ x_i`, `u_i = x_i / ρ`, `v = 0` is the law of `(ω, ρ)` for the unique measure `M` of Theorem
12.3 at `s = j D`. -/
theorem laguerre_law (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) (hj : 1 ≤ j)
    (hj' : j ≤ ⌈r⌉₊) : (j : ℝ) * D ∈ locusInf r D ∧ IsProbabilityMeasure (laguerreLaw D r j) ∧
      ∃ M : Measure Thoma, IsMomentMeasure r D (j * D) M ∧
        (∀ M', IsMomentMeasure r D (j * D) M' → M' = M) ∧
          (laguerreLaw D r j).map conePoint = coneLaw M (r * (j * D)) := by
  obtain ⟨h1, h2, -⟩ := ceil_spec hr hr'
  have h3 : (j : ℝ) - 1 < r := by
    have h4 : (j : ℝ) ≤ ⌊r⌋₊ + 1 := by exact_mod_cast h1 ▸ hj'
    linarith
  have h5 : (0 : ℝ) < j := by exact_mod_cast hj
  have hs := mul_mem_locusInf hD hj h3
  obtain ⟨M, hM, h6⟩ := existsUnique_isMomentMeasure hD (by positivity : 0 < r * (j * D)) hs
  exact ⟨hs, isProbabilityMeasure_laguerreLaw hD (mul_pos (by linarith) hD), M, hM, h6,
    laguerre_law_of_lt hD hj h3 hM⟩

end JackFunctions
