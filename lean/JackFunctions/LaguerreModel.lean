/-
"The Barnes--Gindikin Symbol at Fractional Rank", for Corollary 12.4: the symmetric
functions in the `L²` space of the law of `(ω, ρ)`.

Let `r s > 0` and `s ∈ W_∞(r, d)`. By Theorem 12.3 there is exactly one probability measure `M` on
the Thoma simplex with `E[ρ^{|λ|} P_λ(ω)] = π_λ(s)`. This file is about the `L²` space of the law
of `(ω, ρ)`. `LaguerreUnitary.lean` has the unitary map.

* `integral_coneEval`: `∫ f = E f = [e^Δ f]_0` for all symmetric functions `f`.
* `integral_lagFun_mul`: `E[L_λ L_μ] = δ_{λμ} H(λ, D) π_λ(s)`.
* `eq_zero_of_forall_integral_coneEval`: symmetric functions are dense in `L²`.
-/
import JackFunctions.LaguerreSymmetric
import JackFunctions.MomentDeterminacy
import JackFunctions.HarmonicRepresentation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace JackFunctions

open Finset MvPolynomial GindikinRank MeasureTheory ProbabilityTheory

variable {D r s a : ℝ} {μ : YoungDiagram} {n : ℕ}

/-! ### Symmetric functions on the Thoma cone -/

/-- The value of a symmetric function at the point `(ω, ρ)` of the Thoma cone: `p_1 = ρ` and
`p_q = ρ^q p_q(ω)`. -/
noncomputable def coneEval (D : ℝ) (p : Thoma × ℝ) : SymF →ₐ[ℝ] ℝ :=
  aeval fun k => p.2 ^ (k + 1) * thomaPow D p.1.1 k

/-- On functions of degree `n` the value is `ρ^n f(ω)`. -/
lemma coneEval_of_mem {f : SymF} (hf : f ∈ symDeg n) (D : ℝ) (p : Thoma × ℝ) :
    coneEval D p f = p.2 ^ n * thomaEval D p.1.1 f :=
  aeval_scale hf p.2 _

lemma coneEval_X_zero (D : ℝ) (p : Thoma × ℝ) : coneEval D p (X 0) = p.2 := by
  simp [coneEval, thomaPow]

lemma measurable_coneEval (D : ℝ) (f : SymF) : Measurable fun p : Thoma × ℝ => coneEval D p f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [coneEval]
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | mul_X f k hf =>
    simp only [map_mul]
    refine hf.mul ?_
    simp only [coneEval, aeval_X]
    exact (measurable_snd.pow_const _).mul
      ((continuous_thomaPow D k).measurable.comp measurable_fst)

/-- The law of `(ω, ρ)`: `ω` has the law `M` and `ρ` is an independent gamma variable. -/
noncomputable abbrev coneLaw (M : Measure Thoma) (a : ℝ) : Measure (Thoma × ℝ) :=
  M.prod (gammaMeasure a 1)

lemma integrable_coneEval (hD : 0 < D) (ha : 0 < a) (M : Measure Thoma) [IsProbabilityMeasure M]
    (f : SymF) : Integrable (fun p => coneEval D p f) (coneLaw M a) := by
  have hα : 0 < 1 / D := one_div_pos.2 hD
  have h1 : f ∈ Submodule.span ℝ (Set.range (jackFun (1 / D))) := by
    rw [span_jackFun hα]; exact Submodule.mem_top
  induction h1 using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ, rfl⟩ := hf
    simpa only [coneEval_of_mem (jackFun_mem hα μ)] using integrable_moment M ha D μ
  | zero => simp
  | add f g _ _ hf hg => simp only [map_add]; exact hf.add hg
  | smul c f _ hf => simp only [map_smul, smul_eq_mul]; exact hf.const_mul c

lemma memLp_coneEval (hD : 0 < D) (ha : 0 < a) (M : Measure Thoma) [IsProbabilityMeasure M]
    (f : SymF) : MemLp (fun p => coneEval D p f) 2 (coneLaw M a) := by
  rw [memLp_two_iff_integrable_sq (measurable_coneEval D f).aestronglyMeasurable]
  exact (integrable_coneEval hD ha M (f ^ 2)).congr (.of_forall fun p => map_pow _ _ _)

/-- `∫ f = E f` for all symmetric functions `f`. -/
theorem integral_coneEval (hD : 0 < D) (hrs : 0 < r * s) {M : Measure Thoma}
    (hM : IsMomentMeasure r D s M) (f : SymF) :
    ∫ p, coneEval D p f ∂(coneLaw M (r * s)) = lagE hD r s f := by
  have hα : 0 < 1 / D := one_div_pos.2 hD
  have := hM.1
  let I : SymF →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ p, coneEval D p f ∂(coneLaw M (r * s))
      map_add' := fun f g => by
        simp only [map_add]
        exact integral_add (integrable_coneEval hD hrs M f) (integrable_coneEval hD hrs M g)
      map_smul' := fun c f => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul _ _ }
  have h : I = lagE hD r s := ext_jackFun hα fun μ => by
    rw [lagE_jackFun, ← hM.2 μ]
    exact integral_congr_ae (.of_forall fun p => coneEval_of_mem (jackFun_mem hα μ) D p)
  exact LinearMap.congr_fun h f

/-- **`E[L_λ L_μ] = δ_{λμ} H(λ, D) π_λ(s)`** for the law of `(ω, ρ)`. -/
theorem integral_lagFun_mul [DecidableEq YoungDiagram] (hD : 0 < D) (hrs : 0 < r * s)
    {M : Measure Thoma} (hM : IsMomentMeasure r D s M) (l μ : YoungDiagram) :
    ∫ p, coneEval D p (lagFun D r s l) * coneEval D p (lagFun D r s μ) ∂(coneLaw M (r * s)) =
      if l = μ then hookBO D l * pivot r D l s else 0 := by
  simp only [← map_mul]
  rw [integral_coneEval hD hrs hM, lagE_lagFun_mul hD]

/-! ### Density -/

lemma measurable_gammaPDF (a : ℝ) : Measurable (gammaPDF a 1) :=
  (measurable_gammaPDFReal a 1).ennreal_ofReal

/-- `e^{t ρ}` is integrable for `t < 1`. -/
lemma integrable_exp_gamma (ha : 0 < a) {t : ℝ} (ht : t < 1) :
    Integrable (fun x => Real.exp (t * x)) (gammaMeasure a 1) := by
  rw [gammaMeasure, integrable_withDensity_iff_integrable_smul' (measurable_gammaPDF a)
    (.of_forall fun x => by rw [gammaPDF]; exact ENNReal.ofReal_lt_top)]
  have h1 : IntegrableOn (fun x : ℝ => x ^ (a - 1) * Real.exp (-(1 - t) * x ^ (1 : ℝ)))
      (Set.Ioi 0) := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos (by linarith)
  have h2 := ((integrableOn_Ici_iff_integrableOn_Ioi).2
    (h1.const_mul (1 / Real.Gamma a))).integrable_indicator measurableSet_Ici
  refine h2.congr (.of_forall fun x => ?_)
  change _ = (ENNReal.ofReal (gammaPDFReal a 1 x)).toReal • _
  rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha one_pos x), gammaPDFReal, smul_eq_mul]
  by_cases hx : 0 ≤ x
  · rw [Set.indicator_of_mem (Set.mem_Ici.2 hx), ite_eq_left hx, Real.rpow_one, Real.one_rpow,
      show -(1 - t) * x = -(1 * x) + t * x by ring, Real.exp_add]
    ring
  · rw [Set.indicator_of_notMem (by simpa using hx), ite_eq_right hx, zero_mul]

lemma zero_mem_interior_gamma (ha : 0 < a) {t : ℝ} (ht : t < 1) :
    t ∈ interior (integrableExpSet id (gammaMeasure a 1)) :=
  mem_interior.2 ⟨Set.Iio 1, fun _ hu => integrable_exp_gamma ha hu, isOpen_Iio, ht⟩

lemma ae_pos_coneLaw (ha : 0 < a) (M : Measure Thoma) [IsProbabilityMeasure M] :
    ∀ᵐ p ∂(coneLaw M a), 0 < p.2 := by
  have := (hasMoments_gamma ha).prob
  have h1 : ∀ᵐ x ∂(gammaMeasure a 1), (0 : ℝ) < x := by
    rw [gammaMeasure, ae_withDensity_iff (measurable_gammaPDF a)]
    have h2 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [h2] with x hx h3
    refine lt_of_le_of_ne (le_of_not_gt fun h4 => h3 ?_) (Ne.symm hx)
    rw [gammaPDF, gammaPDFReal, ite_eq_right (not_le.2 h4), ENNReal.ofReal_zero]
  exact Measure.quasiMeasurePreserving_snd.ae h1

lemma exists_bound_thomaEval (D : ℝ) (g : SymF) : ∃ C, ∀ ω : Thoma, |thomaEval D ω.1 g| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_thomaEval D g).continuousOn
  exact ⟨C, fun ω => hC ω (Set.mem_univ ω)⟩

/-- A finite measure on the Thoma cone with `ρ > 0` and with an exponential moment of `ρ`. -/
structure ConeMeasure (B : Measure (Thoma × ℝ)) : Prop where
  finite : IsFiniteMeasure B
  pos : ∀ᵐ p ∂B, 0 < p.2
  exp : ∃ δ : ℝ, 0 < δ ∧ Integrable (fun p : Thoma × ℝ => Real.exp (δ * p.2)) B

/-- `ρ^k e^{tρ}` is integrable for small `t`. -/
lemma ConeMeasure.integrable_pow {B : Measure (Thoma × ℝ)} (hB : ConeMeasure B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ k : ℕ,
      Integrable (fun p : Thoma × ℝ => p.2 ^ k * Real.exp (t * p.2)) B := by
  have := hB.finite
  obtain ⟨δ, hδ, h1⟩ := hB.exp
  refine ⟨δ, hδ, fun t ht k => integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (X := fun p : Thoma × ℝ => p.2) (mem_interior.2 ⟨Set.Iio δ, fun u hu => ?_, isOpen_Iio,
      (abs_lt.1 ht).2⟩) k⟩
  have h2 : Measurable fun p : Thoma × ℝ => Real.exp (u * p.2) := by fun_prop
  refine h1.mono' h2.aestronglyMeasurable
    (hB.pos.mono fun p hp => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_of_lt hu) hp.le)

lemma ConeMeasure.memLp_exp_mul {B : Measure (Thoma × ℝ)} (hB : ConeMeasure B) (D : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ (k : ℕ) (g : SymF), MemLp
      (fun p : Thoma × ℝ => Real.exp (t * p.2) * (p.2 ^ k * thomaEval D p.1.1 g)) 2 B := by
  obtain ⟨δ, hδ, h1⟩ := hB.integrable_pow
  refine ⟨δ / 2, by positivity, fun t ht k g => ?_⟩
  obtain ⟨C, hC⟩ := exists_bound_thomaEval D (g ^ 2)
  have hG : ∀ g : SymF, Measurable fun p : Thoma × ℝ => thomaEval D p.1.1 g := fun g =>
    (continuous_thomaEval D g).measurable.comp measurable_fst
  have hm : Measurable fun p : Thoma × ℝ =>
      Real.exp (t * p.2) * (p.2 ^ k * thomaEval D p.1.1 g) :=
    (by fun_prop : Measurable fun p : Thoma × ℝ => Real.exp (t * p.2)).mul
      ((measurable_snd.pow_const k).mul (hG g))
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have h2 := (h1 (2 * t) (by rw [abs_mul, abs_two]; linarith) (2 * k)).bdd_mul
    (hG (g ^ 2)).aestronglyMeasurable (.of_forall fun p => hC p.1)
  refine h2.congr (.of_forall fun p => ?_)
  simp only [map_pow]
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← pow_mul, mul_comm k 2]
  push_cast
  rw [show 2 * t * p.2 = 2 * (t * p.2) by ring]
  ring

lemma ConeMeasure.memLp_coneEval {B : Measure (Thoma × ℝ)} (hB : ConeMeasure B) (hD : 0 < D)
    (f : SymF) : MemLp (fun p => coneEval D p f) 2 B := by
  have hα : 0 < 1 / D := one_div_pos.2 hD
  obtain ⟨δ, hδ, h1⟩ := hB.memLp_exp_mul D
  have h2 : f ∈ Submodule.span ℝ (Set.range (jackFun (1 / D))) := by
    rw [span_jackFun hα]; exact Submodule.mem_top
  induction h2 using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ, rfl⟩ := hf
    refine (memLp_congr_ae (.of_forall fun p => ?_)).1
      (h1 0 (by simpa using hδ) μ.card (jackFun (1 / D) μ))
    rw [coneEval_of_mem (jackFun_mem hα μ), zero_mul, Real.exp_zero, one_mul]
  | zero => simp
  | add f g _ _ hf hg => simp only [map_add]; exact hf.add hg
  | smul c f _ hf => simp only [map_smul]; exact hf.const_smul c

lemma coneMeasure_coneLaw (ha : 0 < a) (M : Measure Thoma) [IsProbabilityMeasure M] :
    ConeMeasure (coneLaw M a) := by
  have := (hasMoments_gamma ha).prob
  refine ⟨inferInstance, ae_pos_coneLaw ha M, 1 / 2, by norm_num, ?_⟩
  exact (integrable_exp_gamma ha (by norm_num : (1 / 2 : ℝ) < 1)).comp_snd M

/-- The first step of the density: if `ψ` is orthogonal to all symmetric functions, then
`E[g(ω) h(ρ) ψ] = 0` for `g` of degree `n` and all bounded measurable `h`. -/
lemma integral_thomaEval_mul_eq_zero (hD : 0 < D) {B : Measure (Thoma × ℝ)} (hB : ConeMeasure B)
    {ψ : Thoma × ℝ → ℝ} (hψ : MemLp ψ 2 B)
    (h0 : ∀ f : SymF, ∫ p, coneEval D p f * ψ p ∂B = 0) {g : SymF}
    (hg : g ∈ symDeg n) {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ x, |h x| ≤ C) :
    ∫ p, h p.2 * (thomaEval D p.1.1 g * ψ p) ∂B = 0 := by
  have := hB.finite
  obtain ⟨K, hK⟩ := exists_bound_thomaEval D g
  obtain ⟨δ, hδ, hL⟩ := hB.memLp_exp_mul D
  have hψ1 : Integrable ψ B := hψ.integrable one_le_two
  have hG : Measurable fun p : Thoma × ℝ => thomaEval D p.1.1 g :=
    (continuous_thomaEval D g).measurable.comp measurable_fst
  -- `ρ^n g(ω) ψ`
  set χ : Thoma × ℝ → ℝ := fun p => coneEval D p g * ψ p with hχ
  have hχi : Integrable χ B := (hB.memLp_coneEval hD g).integrable_mul hψ
  have hX : ∀ (k : ℕ) (p : Thoma × ℝ), p.2 ^ k * χ p = coneEval D p (X 0 ^ k * g) * ψ p :=
    fun k p => by rw [hχ, map_mul, map_pow, coneEval_X_zero, mul_assoc]
  have hexp : ∀ t : ℝ, |t| < δ → Integrable (fun p => Real.exp (t * p.2) * χ p) B :=
    fun t ht => ((hL t ht n g).integrable_mul hψ).congr (.of_forall fun p => by
      change Real.exp (t * p.2) * (p.2 ^ n * thomaEval D p.1.1 g) * ψ p =
        Real.exp (t * p.2) * (coneEval D p g * ψ p)
      rw [coneEval_of_mem hg, mul_assoc])
  have h1 := integral_comp_mul_eq_zero (X := fun p : Thoma × ℝ => p.2) (ψ := χ)
    (P := B) measurable_snd hχi hδ hexp
    (fun k => ((hB.memLp_coneEval hD (X 0 ^ k * g)).integrable_mul hψ).congr
      (.of_forall fun p => (hX k p).symm))
    (fun k => by simp only [hX]; exact h0 _) (h := fun x => h x * (x ^ n)⁻¹)
    (hh.mul (measurable_id.pow_const n).inv)
  have h2 : (fun p : Thoma × ℝ => h p.2 * (p.2 ^ n)⁻¹ * χ p) =ᵐ[B]
      fun p => h p.2 * (thomaEval D p.1.1 g * ψ p) := by
    filter_upwards [hB.pos] with p hp
    have h3 := (pow_pos hp n).ne'
    change h p.2 * (p.2 ^ n)⁻¹ * (coneEval D p g * ψ p) = _
    rw [coneEval_of_mem hg]
    field_simp
  have h3 : Integrable (fun p : Thoma × ℝ => h p.2 * (thomaEval D p.1.1 g * ψ p))
      B :=
    (hψ1.bdd_mul hG.aestronglyMeasurable (.of_forall fun p => hK p.1)).bdd_mul
      (hh.comp measurable_snd).aestronglyMeasurable (.of_forall fun p => hC p.2)
  rw [← integral_congr_ae h2]
  exact h1 (h3.congr h2.symm)

/-- **Density**: a function in `L²` that is orthogonal to all symmetric functions is zero, for every
measure with an exponential moment of `ρ`. -/
theorem eq_zero_of_forall_integral_coneEval (hD : 0 < D) {B : Measure (Thoma × ℝ)}
    (hB : ConeMeasure B) {ψ : Thoma × ℝ → ℝ} (hψ : MemLp ψ 2 B)
    (h0 : ∀ f : SymF, ∫ p, coneEval D p f * ψ p ∂B = 0) : ψ =ᵐ[B] 0 := by
  have hα : 0 < 1 / D := one_div_pos.2 hD
  have := hB.finite
  have hψ1 : Integrable ψ B := hψ.integrable one_le_two
  refine ae_eq_zero_of_integral_mul_mul_eq_zero hψ1 fun F h => ?_
  have hhm : Measurable fun p : Thoma × ℝ => h p.2 := h.continuous.measurable.comp measurable_snd
  have hφ : Integrable (fun p : Thoma × ℝ => h p.2 * ψ p) B :=
    hψ1.bdd_mul hhm.aestronglyMeasurable (.of_forall fun p => h.norm_coe_le_norm p.2)
  have hF : ∀ G : C(Thoma, ℝ), Integrable (fun p : Thoma × ℝ => G p.1 * (h p.2 * ψ p))
      B := fun G =>
    hφ.bdd_mul (G.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      (.of_forall fun p => G.norm_coe_le_norm p.1)
  -- the symmetric functions
  have h1 : ∀ g : SymF, ∫ p, thomaEval D p.1.1 g * (h p.2 * ψ p) ∂B = 0 := fun g => by
    have h2 : g ∈ Submodule.span ℝ (Set.range (jackFun (1 / D))) := by
      rw [span_jackFun hα]; exact Submodule.mem_top
    induction h2 using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨μ, rfl⟩ := hg
      rw [← integral_thomaEval_mul_eq_zero hD hB hψ h0 (jackFun_mem hα μ) h.continuous.measurable
        (C := ‖h‖) fun x => h.norm_coe_le_norm x]
      exact integral_congr_ae (.of_forall fun p => by ring)
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [map_add, add_mul]
      exact (integral_add (hF (thomaMap D f)) (hF (thomaMap D g))).trans
        ((congrArg₂ (· + ·) hf hg).trans (add_zero 0))
    | smul c f _ hf =>
      simp only [map_smul, smul_eq_mul, mul_assoc]
      rw [integral_const_mul, hf, mul_zero]
  -- all continuous functions
  set K := ∫ p, ‖h p.2 * ψ p‖ ∂B
  have hK : 0 ≤ K := integral_nonneg fun p => norm_nonneg _
  have h2 : ∫ p, F p.1 * (h p.2 * ψ p) ∂B = 0 := by
    refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
    obtain ⟨⟨_, f, rfl⟩, hf⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
        (thomaMap D).range (separatesPoints_thomaMap hD) F.toContinuousMap (ε / (K + 1))
        (by positivity)
    have h3 : ∫ p, F p.1 * (h p.2 * ψ p) ∂B =
        ∫ p, (F p.1 - thomaEval D p.1.1 f) * (h p.2 * ψ p) ∂B := by
      simp only [sub_mul]
      exact ((integral_sub (hF F.toContinuousMap) (hF (thomaMap D f))).trans
        ((congrArg _ (h1 f)).trans (sub_zero _))).symm
    rw [h3, zero_add, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hφ.norm.const_mul (ε / (K + 1)))
      (.of_forall fun p => ?_)).trans ?_
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h4 := (ContinuousMap.norm_coe_le_norm (thomaMap D f - F.toContinuousMap) p.1).trans hf.le
      rw [← norm_neg, neg_sub]
      exact h4
    · rw [integral_const_mul]
      calc ε / (K + 1) * K ≤ ε / (K + 1) * (K + 1) := by gcongr; linarith
        _ = ε := by field_simp
  rw [← h2]
  exact integral_congr_ae (.of_forall fun p => by ring)

end JackFunctions
