/-
"The Barnes--Gindikin Symbol at Fractional Rank", Theorem 12.3, "The measure `M_{r,s}` is then
unique": a probability measure on the Thoma simplex is determined by its Jack moments
(`measure_eq_of_jackMoment_eq`).

The power sums `p_q`, `q ≥ 2`, separate the points of the Thoma simplex (`eq_of_thomaPow_eq`).
The proof of Corollary 12.4 uses this fact too. For a point `ω = (u, v)` the numbers `p_{k+2}(ω)`
are the values at `x^k` of the functional `h ↦ ∑ u_i² h(u_i) - D ∑ v_i² h(-D v_i)`. By the
Weierstrass theorem they determine it on all continuous `h`. The functions `h(x) = (x - t)₊` and
`h(x) = (-x - t)₊` with `t ≥ 0` then give `u` and `v`, entry by entry. So the symmetric functions
are dense in the continuous functions on the Thoma simplex, by the Stone--Weierstrass theorem,
and a finite measure is determined by the integrals of the continuous functions. The Jack
functions span the symmetric functions.
-/
import JackFunctions.ThomaSimplex
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.MetricSpace.PiNat

namespace JackFunctions

open Finset MvPolynomial GindikinRank MeasureTheory

variable {D : ℝ} {ω ω' : (ℕ → ℝ) × (ℕ → ℝ)}

/-! ### A functional on the functions of one variable -/

/-- The functional `h ↦ ∑_i (u_i² h(u_i) - D v_i² h(-D v_i))` of a point `ω = (u, v)`. Its value
at `h(x) = x^k` is `p_{k+2}(ω)`. -/
noncomputable def thomaFun (D : ℝ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) (h : ℝ → ℝ) : ℝ :=
  ∑' i, (ω.1 i ^ 2 * h (ω.1 i) - D * (ω.2 i ^ 2 * h (-D * ω.2 i)))

lemma sq_le_bound {x : ℝ} {i : ℕ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / ((i : ℝ) + 1)) :
    x ^ 2 ≤ 1 / ((i : ℝ) + 1) ^ 2 :=
  pow_le_bound h0 h1 one_ne_zero

lemma thomaTerm_le (hD : 0 < D) (hω : ω ∈ thomaSet) {h : ℝ → ℝ} {C : ℝ}
    (hC : ∀ x ∈ Set.Icc (-D) 1, |h x| ≤ C) (i : ℕ) :
    ‖ω.1 i ^ 2 * h (ω.1 i) - D * (ω.2 i ^ 2 * h (-D * ω.2 i))‖ ≤
      C * (1 + D) * (1 / ((i : ℝ) + 1) ^ 2) := by
  have ha0 := hω.2.2.1 i
  have hb0 := hω.2.2.2.1 i
  have ha1 := (fst_le_one_div hω i).trans (one_div_le_one i)
  have hb1 := (snd_le_one_div hω i).trans (one_div_le_one i)
  have h1 := hC (ω.1 i) ⟨by linarith, ha1⟩
  have h2 := hC (-D * ω.2 i) ⟨by nlinarith, by nlinarith⟩
  have h3 := sq_le_bound ha0 (fst_le_one_div hω i)
  have h4 := sq_le_bound hb0 (snd_le_one_div hω i)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans h1
  rw [Real.norm_eq_abs]
  calc |ω.1 i ^ 2 * h (ω.1 i) - D * (ω.2 i ^ 2 * h (-D * ω.2 i))|
      ≤ |ω.1 i ^ 2 * h (ω.1 i)| + |D * (ω.2 i ^ 2 * h (-D * ω.2 i))| := abs_sub _ _
    _ = ω.1 i ^ 2 * |h (ω.1 i)| + D * (ω.2 i ^ 2 * |h (-D * ω.2 i)|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ω.1 i)),
          abs_of_nonneg (sq_nonneg (ω.2 i)), abs_of_pos hD]
    _ ≤ 1 / ((i : ℝ) + 1) ^ 2 * C + D * (1 / ((i : ℝ) + 1) ^ 2 * C) := by gcongr
    _ = C * (1 + D) * (1 / ((i : ℝ) + 1) ^ 2) := by ring

lemma exists_bound_Icc (D : ℝ) {h : ℝ → ℝ} (hh : Continuous h) :
    ∃ C, ∀ x ∈ Set.Icc (-D) 1, |h x| ≤ C :=
  isCompact_Icc.exists_bound_of_continuousOn hh.continuousOn

lemma summable_thomaTerm (hD : 0 < D) (hω : ω ∈ thomaSet) {h : ℝ → ℝ} (hh : Continuous h) :
    Summable fun i => ω.1 i ^ 2 * h (ω.1 i) - D * (ω.2 i ^ 2 * h (-D * ω.2 i)) := by
  obtain ⟨C, hC⟩ := exists_bound_Icc D hh
  exact .of_norm_bounded (summable_bound.mul_left _) (thomaTerm_le hD hω hC)

lemma thomaFun_add (hD : 0 < D) (hω : ω ∈ thomaSet) {h g : ℝ → ℝ} (hh : Continuous h)
    (hg : Continuous g) :
    thomaFun D ω (fun x => h x + g x) = thomaFun D ω h + thomaFun D ω g := by
  rw [thomaFun, thomaFun, thomaFun,
    ← (summable_thomaTerm hD hω hh).tsum_add (summable_thomaTerm hD hω hg)]
  exact tsum_congr fun i => by ring

/-- The functional is continuous for the uniform norm on `[-D, 1]`. -/
lemma thomaFun_sub_le (hD : 0 < D) (hω : ω ∈ thomaSet) {h g : ℝ → ℝ} (hh : Continuous h)
    (hg : Continuous g) {ε : ℝ} (hε : ∀ x ∈ Set.Icc (-D) 1, |h x - g x| ≤ ε) :
    |thomaFun D ω h - thomaFun D ω g| ≤ ε * (1 + D) * ∑' i : ℕ, 1 / ((i : ℝ) + 1) ^ 2 := by
  rw [thomaFun, thomaFun,
    ← (summable_thomaTerm hD hω hh).tsum_sub (summable_thomaTerm hD hω hg),
    ← summable_bound.tsum_mul_left, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (summable_bound.mul_left _).hasSum fun i => ?_
  have h1 := thomaTerm_le hD hω (h := fun x => h x - g x) hε i
  rw [show ω.1 i ^ 2 * h (ω.1 i) - D * (ω.2 i ^ 2 * h (-D * ω.2 i)) -
      (ω.1 i ^ 2 * g (ω.1 i) - D * (ω.2 i ^ 2 * g (-D * ω.2 i))) =
      ω.1 i ^ 2 * (h (ω.1 i) - g (ω.1 i)) -
        D * (ω.2 i ^ 2 * (h (-D * ω.2 i) - g (-D * ω.2 i))) by ring]
  exact h1

lemma summable_fst_pow (hω : ω ∈ thomaSet) {k : ℕ} (hk : k ≠ 0) :
    Summable fun i => ω.1 i ^ (k + 1) :=
  .of_nonneg_of_le (fun i => pow_nonneg (hω.2.2.1 i) _)
    (fun i => pow_le_bound (hω.2.2.1 i) (fst_le_one_div hω i) hk) summable_bound

lemma summable_snd_pow (hω : ω ∈ thomaSet) {k : ℕ} (hk : k ≠ 0) :
    Summable fun i => ω.2 i ^ (k + 1) :=
  .of_nonneg_of_le (fun i => pow_nonneg (hω.2.2.2.1 i) _)
    (fun i => pow_le_bound (hω.2.2.2.1 i) (snd_le_one_div hω i) hk) summable_bound

lemma thomaFun_monomial (hω : ω ∈ thomaSet) (n : ℕ) (a : ℝ) :
    thomaFun D ω (fun x => a * x ^ n) = a * thomaPow D ω (n + 1) := by
  have h1 := summable_fst_pow hω (Nat.add_one_ne_zero n)
  have h2 := summable_snd_pow hω (Nat.add_one_ne_zero n)
  rw [thomaFun, thomaPow, ite_eq_right (Nat.add_one_ne_zero n), ← h2.tsum_mul_left,
    ← h1.tsum_add (h2.mul_left _), ← Summable.tsum_mul_left _ (h1.add (h2.mul_left _))]
  exact tsum_congr fun i => by ring

/-- Two points with the same power sums `p_q`, `q ≥ 2`, have the same functional on
polynomials. -/
lemma thomaFun_polynomial (hD : 0 < D) (hω : ω ∈ thomaSet) (hω' : ω' ∈ thomaSet)
    (h : ∀ k, thomaPow D ω (k + 1) = thomaPow D ω' (k + 1)) (p : Polynomial ℝ) :
    thomaFun D ω (fun x => p.eval x) = thomaFun D ω' (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    rw [thomaFun_add hD hω p.continuous q.continuous, thomaFun_add hD hω' p.continuous
      q.continuous, hp, hq]
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    rw [thomaFun_monomial hω, thomaFun_monomial hω', h]

/-- Two points with the same power sums `p_q`, `q ≥ 2`, have the same functional on continuous
functions, by the Weierstrass approximation theorem. -/
lemma thomaFun_continuous (hD : 0 < D) (hω : ω ∈ thomaSet) (hω' : ω' ∈ thomaSet)
    (h : ∀ k, thomaPow D ω (k + 1) = thomaPow D ω' (k + 1)) {g : ℝ → ℝ} (hg : Continuous g) :
    thomaFun D ω g = thomaFun D ω' g := by
  set S := ∑' i : ℕ, 1 / ((i : ℝ) + 1) ^ 2 with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun i => by positivity
  set K := 2 * ((1 + D) * S) with hK
  have hK0 : 0 ≤ K := by positivity
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-D) 1 g hg.continuousOn
    (ε / (K + 1)) (by positivity)
  have h1 := thomaFun_sub_le hD hω hg p.continuous fun x hx => by
    rw [abs_sub_comm]; exact (hp x hx).le
  have h2 := thomaFun_sub_le hD hω' hg p.continuous fun x hx => by
    rw [abs_sub_comm]; exact (hp x hx).le
  rw [thomaFun_polynomial hD hω hω' h p] at h1
  have h3 : ε / (K + 1) * K ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [Real.dist_eq]
  have h4 := abs_sub_le (thomaFun D ω g) (thomaFun D ω' fun x => p.eval x) (thomaFun D ω' g)
  rw [abs_sub_comm (thomaFun D ω' fun x => p.eval x)] at h4
  nlinarith

/-! ### The power sums separate the points of the Thoma simplex -/

lemma summable_sq_mul_max {x : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h0 : ∀ i, 0 ≤ x i)
    (h1 : ∀ i, x i ≤ 1 / ((i : ℝ) + 1)) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun i => x i ^ 2 * max (c * x i - t) 0 := by
  refine .of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (summable_bound.mul_left c)
  have h2 := sq_le_bound (h0 i) (h1 i)
  have h3 : max (c * x i - t) 0 ≤ c := max_le (by
    nlinarith [mul_le_mul_of_nonneg_left ((h1 i).trans (one_div_le_one i)) hc]) hc
  calc x i ^ 2 * max (c * x i - t) 0 ≤ 1 / ((i : ℝ) + 1) ^ 2 * c :=
        mul_le_mul h2 h3 (le_max_right _ _) (by positivity)
    _ = c * (1 / ((i : ℝ) + 1) ^ 2) := mul_comm _ _

lemma tsum_lt_of_first_diff {x y : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hy : Antitone y)
    (hy0 : ∀ i, 0 ≤ y i) {k : ℕ} (hk : ∀ i < k, x i = y i)
    (hlt : y k < x k) (hsx : Summable fun i => x i ^ 2 * max (c * x i - c * y k) 0) :
    ∑' i, y i ^ 2 * max (c * y i - c * y k) 0 < ∑' i, x i ^ 2 * max (c * x i - c * y k) 0 := by
  refine Summable.tsum_lt_tsum_of_nonneg (i := k) (fun i => by positivity) (fun i => ?_) ?_ hsx
  · rcases lt_or_ge i k with h | h
    · rw [hk i h]
    · rw [max_eq_right (by nlinarith [hy h] : c * y i - c * y k ≤ 0), mul_zero]
      positivity
  · rw [sub_self, max_self, mul_zero]
    exact mul_pos (pow_pos ((hy0 k).trans_lt hlt) 2) (lt_max_of_lt_left (by nlinarith))

/-- A nonincreasing sequence `x ≥ 0` is determined by the function
`t ↦ ∑_i x_i² (c x_i - t)₊` on `t ≥ 0`. -/
lemma eq_of_tsum_eq {x y : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hx : Antitone x) (hy : Antitone y)
    (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i) (hx1 : ∀ i, x i ≤ 1 / ((i : ℝ) + 1))
    (hy1 : ∀ i, y i ≤ 1 / ((i : ℝ) + 1))
    (h : ∀ t, 0 ≤ t → ∑' i, x i ^ 2 * max (c * x i - t) 0 =
      ∑' i, y i ^ 2 * max (c * y i - t) 0) : x = y := by
  classical
  by_contra hne
  have hex : ∃ k, x k ≠ y k := Function.ne_iff.1 hne
  have hmin : ∀ i < Nat.find hex, x i = y i := fun i hi => not_not.1 (Nat.find_min hex hi)
  rcases lt_or_gt_of_ne (Nat.find_spec hex) with h1 | h1
  · have h2 := tsum_lt_of_first_diff hc hx hx0 (fun i hi => (hmin i hi).symm) h1
      (summable_sq_mul_max hc.le hy0 hy1 (mul_nonneg hc.le (hx0 _)))
    exact h2.ne (h _ (mul_nonneg hc.le (hx0 _)))
  · have h2 := tsum_lt_of_first_diff hc hy hy0 hmin h1
      (summable_sq_mul_max hc.le hx0 hx1 (mul_nonneg hc.le (hy0 _)))
    exact h2.ne' (h _ (mul_nonneg hc.le (hy0 _)))

/-- **The power sums `p_q`, `q ≥ 2`, separate the points of the Thoma simplex.** -/
theorem eq_of_thomaPow_eq (hD : 0 < D) (hω : ω ∈ thomaSet) (hω' : ω' ∈ thomaSet)
    (h : ∀ k, thomaPow D ω (k + 1) = thomaPow D ω' (k + 1)) : ω = ω' := by
  have hc1 : ∀ t : ℝ, Continuous fun x : ℝ => max (x - t) 0 := fun t =>
    (continuous_id.sub continuous_const).max continuous_const
  have hc2 : ∀ t : ℝ, Continuous fun x : ℝ => max (-x - t) 0 := fun t =>
    (continuous_neg.sub continuous_const).max continuous_const
  have e1 : ∀ {η : (ℕ → ℝ) × (ℕ → ℝ)}, η ∈ thomaSet → ∀ t, 0 ≤ t →
      thomaFun D η (fun x => max (x - t) 0) = ∑' i, η.1 i ^ 2 * max (1 * η.1 i - t) 0 :=
    fun {η} hη t ht => tsum_congr fun i => by
      beta_reduce
      rw [max_eq_right (by nlinarith [hη.2.2.2.1 i] : -D * η.2 i - t ≤ 0), one_mul]
      ring
  have e2 : ∀ {η : (ℕ → ℝ) × (ℕ → ℝ)}, η ∈ thomaSet → ∀ t, 0 ≤ t →
      thomaFun D η (fun x => max (-x - t) 0) = -D * ∑' i, η.2 i ^ 2 * max (D * η.2 i - t) 0 :=
    fun {η} hη t ht => by
      rw [← Summable.tsum_mul_left _ (summable_sq_mul_max hD.le hη.2.2.2.1
        (snd_le_one_div hη) ht)]
      refine tsum_congr fun i => ?_
      beta_reduce
      rw [max_eq_right (by linarith [hη.2.2.1 i] : -η.1 i - t ≤ 0)]
      ring_nf
  refine Prod.ext ?_ ?_
  · refine eq_of_tsum_eq one_pos hω.1 hω'.1 hω.2.2.1 hω'.2.2.1 (fst_le_one_div hω)
      (fst_le_one_div hω') fun t ht => ?_
    rw [← e1 hω t ht, ← e1 hω' t ht]
    exact thomaFun_continuous hD hω hω' h (hc1 t)
  · refine eq_of_tsum_eq hD hω.2.1 hω'.2.1 hω.2.2.2.1 hω'.2.2.2.1 (snd_le_one_div hω)
      (snd_le_one_div hω') fun t ht => ?_
    have h1 := thomaFun_continuous hD hω hω' h (hc2 t)
    rw [e2 hω t ht, e2 hω' t ht] at h1
    exact mul_left_cancel₀ (neg_ne_zero.2 hD.ne') h1

/-! ### Uniqueness of a measure with given Jack moments -/

/-- The symmetric functions as continuous functions on the Thoma simplex. -/
noncomputable def thomaMap (D : ℝ) : SymF →ₐ[ℝ] C(Thoma, ℝ) where
  toFun f := ⟨fun ω => thomaEval D ω.1 f, continuous_thomaEval D f⟩
  map_one' := by ext; simp
  map_mul' f g := by ext; simp
  map_zero' := by ext; simp
  map_add' f g := by ext; simp
  commutes' c := by ext; simp

lemma thomaMap_apply (D : ℝ) (f : SymF) (ω : Thoma) : thomaMap D f ω = thomaEval D ω.1 f := rfl

lemma separatesPoints_thomaMap (hD : 0 < D) : (thomaMap D).range.SeparatesPoints := by
  intro ω ω' hne
  have h1 : ∃ k, thomaPow D ω.1 (k + 1) ≠ thomaPow D ω'.1 (k + 1) := by
    by_contra h2
    exact hne (Subtype.ext (eq_of_thomaPow_eq hD ω.2 ω'.2 fun k =>
      not_not.1 fun h3 => h2 ⟨k, h3⟩))
  obtain ⟨k, hk⟩ := h1
  refine ⟨_, ⟨thomaMap D (X (k + 1)), ⟨X (k + 1), rfl⟩, rfl⟩, ?_⟩
  simpa [thomaMap_apply] using hk

/-- Two probability measures on the Thoma simplex with the same integrals of all symmetric
functions are equal. -/
lemma measure_eq_of_integral_eq (hD : 0 < D) {M M' : Measure Thoma} [IsProbabilityMeasure M]
    [IsProbabilityMeasure M']
    (h : ∀ f : SymF, ∫ ω : Thoma, thomaEval D ω.1 f ∂M = ∫ ω : Thoma, thomaEval D ω.1 f ∂M') :
    M = M' := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨⟨_, f, rfl⟩, hf⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      (thomaMap D).range (separatesPoints_thomaMap hD) g.toContinuousMap (ε / 2) (by positivity)
  have h1 : ∀ ω : Thoma, ‖g ω - thomaEval D ω.1 f‖ ≤ ε / 2 := fun ω => by
    have h2 := (ContinuousMap.norm_coe_le_norm (thomaMap D f - g.toContinuousMap) ω).trans hf.le
    rw [norm_sub_rev]
    exact h2
  have h2 : ∀ N : Measure Thoma, IsProbabilityMeasure N →
      |∫ ω, g ω ∂N - ∫ ω : Thoma, thomaEval D ω.1 f ∂N| ≤ ε / 2 := fun N _ => by
    rw [← integral_sub (g.integrable N) (integrable_thomaEval D N f), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (.of_forall h1)).trans ?_
    rw [probReal_univ, mul_one]
  have h3 := h2 M inferInstance
  have h4 := h2 M' inferInstance
  rw [h f] at h3
  rw [Real.dist_eq]
  have h5 := abs_sub_le (∫ ω, g ω ∂M) (∫ ω : Thoma, thomaEval D ω.1 f ∂M') (∫ ω, g ω ∂M')
  rw [abs_sub_comm (∫ ω : Thoma, thomaEval D ω.1 f ∂M')] at h5
  linarith

/-- **A probability measure on the Thoma simplex is determined by its Jack moments.** This is
the injectivity in the theorem of Kerov, Okounkov and Olshanski. -/
theorem measure_eq_of_jackMoment_eq (hD : 0 < D) {M M' : Measure Thoma} [IsProbabilityMeasure M]
    [IsProbabilityMeasure M'] (h : ∀ μ, jackMoment D M μ = jackMoment D M' μ) : M = M' := by
  refine measure_eq_of_integral_eq hD fun f => ?_
  have h1 : f ∈ Submodule.span ℝ (Set.range (jackFun (1 / D))) := by
    rw [span_jackFun (one_div_pos.2 hD)]
    exact Submodule.mem_top
  induction h1 using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ, rfl⟩ := hf
    exact h μ
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [map_add]
    rw [integral_add (integrable_thomaEval D M f) (integrable_thomaEval D M g),
      integral_add (integrable_thomaEval D M' f) (integrable_thomaEval D M' g), hf, hg]
  | smul c f _ hf =>
    simp only [map_smul, smul_eq_mul]
    rw [integral_const_mul, integral_const_mul, hf]

end JackFunctions
