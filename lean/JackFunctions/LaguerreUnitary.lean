/-
"The Barnes--Gindikin Symbol at Fractional Rank", Corollary 12.4: the `L²` model of the pairing.

`PairingSpace r D s` is the space of symmetric functions with the pairing of the paper,
`⟨∑ a_λ P_λ, ∑ b_λ P_λ⟩ = ∑ a_λ b_λ π_λ(s)` (`pairForm_eq_sum`). It is an inner product space with a
seminorm. Its completion identifies the elements of seminorm `0` with `0`, so it is the Hilbert
completion of the pairing modulo its null space.

`laguerre_model`: if `r s > 0` and `s ∈ W_∞(r, d)`, then `P_λ ↦ H(λ, D)^{-1/2} L_λ` extends to
exactly one unitary map from this completion onto the `L²` space of the law of `(ω, ρ)`.
-/
import JackFunctions.LaguerreModel
import Mathlib.Analysis.InnerProductSpace.Completion

namespace JackFunctions

open Finset MvPolynomial GindikinRank MeasureTheory ProbabilityTheory UniformSpace

variable {D r s : ℝ} {μ : YoungDiagram}

/-! ### The pairing -/

/-- The pairing of the paper on symmetric functions: `⟨P_λ, P_μ⟩ = δ_{λμ} π_λ(s)`. -/
noncomputable def pairForm (hD : 0 < D) (r s : ℝ) : SymF →ₗ[ℝ] SymF →ₗ[ℝ] ℝ :=
  (jackBasis (one_div_pos.2 hD)).constr ℝ fun μ =>
    pivot r D μ s • (jackBasis (one_div_pos.2 hD)).coord μ

/-- `⟨∑ a_λ P_λ, ∑ b_λ P_λ⟩ = ∑ a_λ b_λ π_λ(s)`. -/
theorem pairForm_eq_sum (hD : 0 < D) (r s : ℝ) (f g : SymF) :
    pairForm hD r s f g = ((jackBasis (one_div_pos.2 hD)).repr f).sum fun μ x =>
      x * (jackBasis (one_div_pos.2 hD)).repr g μ * pivot r D μ s := by
  rw [pairForm, Module.Basis.constr_apply, Finsupp.sum, LinearMap.sum_apply, Finsupp.sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul,
    smul_eq_mul]
  ring

lemma pairForm_jackFun [DecidableEq YoungDiagram] (hD : 0 < D) (r s : ℝ) (l μ : YoungDiagram) :
    pairForm hD r s (jackFun (1 / D) l) (jackFun (1 / D) μ) =
      if l = μ then pivot r D l s else 0 := by
  have hα : 0 < 1 / D := one_div_pos.2 hD
  rw [pairForm, ← jackBasis_apply hα, ← jackBasis_apply hα, Module.Basis.constr_basis,
    LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul,
    Finsupp.single_apply]
  by_cases h : l = μ
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]

lemma pairForm_comm (hD : 0 < D) (r s : ℝ) (f g : SymF) :
    pairForm hD r s f g = pairForm hD r s g f := by
  classical
  have hα : 0 < 1 / D := one_div_pos.2 hD
  have h : pairForm hD r s = (pairForm hD r s).flip := ext_jackFun hα fun l =>
    ext_jackFun hα fun μ => by
      rw [LinearMap.flip_apply, pairForm_jackFun, pairForm_jackFun]
      by_cases h : l = μ
      · subst h; rfl
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  exact LinearMap.congr_fun (LinearMap.congr_fun h f) g

lemma pairForm_nonneg (hD : 0 < D) (hs : s ∈ locusInf r D) (f : SymF) :
    0 ≤ pairForm hD r s f f := by
  rw [pairForm_eq_sum]
  exact sum_nonneg fun μ _ => mul_nonneg (mul_self_nonneg _) (hs μ)

/-- The symmetric functions with the pairing at `s`, for `s ∈ W_∞(r, d)`. -/
@[nolint unusedArguments]
def PairingSpace (r D s : ℝ) (_ : 0 < D) (_ : s ∈ locusInf r D) : Type := SymF

variable {hD : 0 < D} {hs : s ∈ locusInf r D}

noncomputable instance : AddCommGroup (PairingSpace r D s hD hs) :=
  inferInstanceAs (AddCommGroup SymF)

noncomputable instance : Module ℝ (PairingSpace r D s hD hs) :=
  inferInstanceAs (Module ℝ SymF)

/-- The pairing is symmetric and positive semidefinite. -/
noncomputable instance pairingCore : PreInnerProductSpace.Core ℝ (PairingSpace r D s hD hs) where
  inner f g := pairForm hD r s f g
  conj_inner_symm f g := pairForm_comm hD r s g f
  re_inner_nonneg f := pairForm_nonneg hD hs f
  add_left f g h := LinearMap.map_add₂ (pairForm hD r s) f g h
  smul_left f g c := LinearMap.map_smul₂ (pairForm hD r s) c f g

noncomputable instance : SeminormedAddCommGroup (PairingSpace r D s hD hs) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)

noncomputable instance : InnerProductSpace ℝ (PairingSpace r D s hD hs) :=
  InnerProductSpace.ofCore (𝕜 := ℝ) pairingCore

/-- The Jack function `P_λ` as an element of the space with the pairing. -/
noncomputable def pairJack (hD : 0 < D) (hs : s ∈ locusInf r D) (l : YoungDiagram) :
    PairingSpace r D s hD hs := jackFun (1 / D) l

lemma inner_pairing (f g : PairingSpace r D s hD hs) :
    inner ℝ f g = pairForm hD r s f g := rfl

/-- The class in `L²` of a symmetric function. -/
noncomputable def coneLp (hD : 0 < D) (hrs : 0 < r * s) {M : Measure Thoma}
    (hM : IsMomentMeasure r D s M) : SymF →ₗ[ℝ] Lp ℝ 2 (coneLaw M (r * s)) :=
  haveI := hM.1
  { toFun := fun f => (memLp_coneEval hD hrs M f).toLp _
    map_add' := fun f g => by
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (.of_forall fun p => map_add _ _ _)
    map_smul' := fun c f => by
      rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (.of_forall fun p => map_smul _ _ _) }

lemma inner_coneLp (hD : 0 < D) (hrs : 0 < r * s) {M : Measure Thoma}
    (hM : IsMomentMeasure r D s M) (f : SymF) (ψ : Lp ℝ 2 (coneLaw M (r * s))) :
    inner ℝ (coneLp hD hrs hM f) ψ = ∫ p, coneEval D p f * ψ p ∂(coneLaw M (r * s)) := by
  have := hM.1
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_coneEval hD hrs M f).coeFn_toLp] with p hp
  change inner ℝ ((memLp_coneEval hD hrs M f).toLp _ p) (ψ p) = _
  rw [hp, real_inner_eq_re_inner, RCLike.inner_apply]
  simp [mul_comm]

/-- The linear map with `P_λ ↦ H(λ, D)^{-1/2} L_λ`. -/
noncomputable def lagMap (hD : 0 < D) (hrs : 0 < r * s) {M : Measure Thoma}
    (hM : IsMomentMeasure r D s M) : SymF →ₗ[ℝ] Lp ℝ 2 (coneLaw M (r * s)) :=
  (jackBasis (one_div_pos.2 hD)).constr ℝ fun μ =>
    (√(hookBO D μ))⁻¹ • coneLp hD hrs hM (lagFun D r s μ)

lemma lagMap_jackFun (hD : 0 < D) (hrs : 0 < r * s) {M : Measure Thoma}
    (hM : IsMomentMeasure r D s M) (μ : YoungDiagram) :
    lagMap hD hrs hM (jackFun (1 / D) μ) =
      (√(hookBO D μ))⁻¹ • coneLp hD hrs hM (lagFun D r s μ) := by
  rw [lagMap, ← jackBasis_apply (one_div_pos.2 hD), Module.Basis.constr_basis]

/-- The map is isometric. -/
lemma inner_lagMap (hD : 0 < D) (hrs : 0 < r * s) {M : Measure Thoma}
    (hM : IsMomentMeasure r D s M) (f g : SymF) :
    inner ℝ (lagMap hD hrs hM f) (lagMap hD hrs hM g) = pairForm hD r s f g := by
  classical
  have hα : 0 < 1 / D := one_div_pos.2 hD
  have := hM.1
  suffices h : ((innerₗ (Lp ℝ 2 (coneLaw M (r * s)))).compl₁₂ (lagMap hD hrs hM)
      (lagMap hD hrs hM)) = pairForm hD r s from LinearMap.congr_fun (LinearMap.congr_fun h f) g
  refine ext_jackFun hα fun l => ext_jackFun hα fun μ => ?_
  rw [LinearMap.compl₁₂_apply, innerₗ_apply_apply, lagMap_jackFun, lagMap_jackFun, inner_smul_left,
    inner_smul_right, inner_coneLp, pairForm_jackFun]
  have h1 : ∫ p, coneEval D p (lagFun D r s l) * coneLp hD hrs hM (lagFun D r s μ) p
      ∂(coneLaw M (r * s)) = if l = μ then hookBO D l * pivot r D l s else 0 := by
    rw [← integral_lagFun_mul hD hrs hM]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_coneEval hD hrs M (lagFun D r s μ)).coeFn_toLp] with p hp
    exact congrArg _ hp
  rw [h1]
  split_ifs with h
  · subst h
    have h2 := (hookBO_pos hD l).1
    have h3 := (Real.sqrt_pos.2 h2).ne'
    have h4 := Real.mul_self_sqrt h2.le
    simp only [conj_trivial]
    field_simp
    rw [sq, h4]
  · simp

/-- The image of the map is dense. -/
lemma lagMap_dense (hD : 0 < D) (hrs : 0 < r * s) {M : Measure Thoma}
    (hM : IsMomentMeasure r D s M) : (lagMap hD hrs hM).range.topologicalClosure = ⊤ := by
  have hα : 0 < 1 / D := one_div_pos.2 hD
  have := hM.1
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro ψ hψ
  have h1 : ∀ f, inner ℝ (lagMap hD hrs hM f) ψ = 0 := fun f =>
    (Submodule.mem_orthogonal _ _).1 hψ _ ⟨f, rfl⟩
  -- `ψ` is orthogonal to every `e^{-Δ} f`
  have h2 : ∀ f, inner ℝ (coneLp hD hrs hM (expLow D r s (-1) f)) ψ = 0 := fun f => by
    have h3 : ((innerₗ (Lp ℝ 2 (coneLaw M (r * s)))).flip ψ).comp
        ((coneLp hD hrs hM).comp (expLowOp hD r s (-1))) = 0 := ext_jackFun hα fun μ => by
      have h4 := h1 (jackFun (1 / D) μ)
      rw [lagMap_jackFun, inner_smul_left] at h4
      have h5 := (inv_pos.2 (Real.sqrt_pos.2 (hookBO_pos hD μ).1)).ne'
      have h6 := (mul_eq_zero.1 h4).resolve_left (by simpa using h5)
      rw [lagFun_eq hD] at h6
      exact h6
    have h4 := LinearMap.congr_fun h3 f
    exact h4
  have h3 : ψ =ᵐ[coneLaw M (r * s)] 0 :=
    eq_zero_of_forall_integral_coneEval hD (coneMeasure_coneLaw hrs M) (Lp.memLp ψ) fun f => by
      rw [← inner_coneLp hD hrs hM]
      have h4 : expLow D r s (-1) (expLow D r s 1 f) = f := by
        rw [expLow_expLow hD, neg_add_cancel, expLow_zero hD]
      rw [← h4]
      exact h2 _
  exact (Lp.eq_zero_iff_ae_eq_zero).2 h3

/-- **Corollary 12.4.** Let `r s > 0` and `s ∈ W_∞(r, d)`, and let `M` be the measure of Theorem
12.3. Then `P_λ ↦ H(λ, D)^{-1/2} L_λ` extends to a unitary map from the Hilbert completion of the
pairing at `s`, modulo its null space, onto the `L²` space of the law of `(ω, ρ)`. The extension is
unique. -/
theorem laguerre_model_of_isMomentMeasure (hD : 0 < D) (hrs : 0 < r * s) (hs : s ∈ locusInf r D)
    {M : Measure Thoma} (hM : IsMomentMeasure r D s M) :
    ∃! U : Completion (PairingSpace r D s hD hs) ≃ₗᵢ[ℝ] Lp ℝ 2 (coneLaw M (r * s)),
      ∀ l : YoungDiagram, U (pairJack hD hs l : Completion (PairingSpace r D s hD hs)) =
        (√(hookBO D l))⁻¹ • coneLp hD hrs hM (lagFun D r s l) := by
  have hα : 0 < 1 / D := one_div_pos.2 hD
  have := hM.1
  let T₀ : PairingSpace r D s hD hs →ₗ[ℝ] Lp ℝ 2 (coneLaw M (r * s)) := lagMap hD hrs hM
  have hT₀ : ∀ f, ‖T₀ f‖ = ‖f‖ := fun f => by
    have h1 : inner ℝ (T₀ f) (T₀ f) = inner ℝ f f := inner_lagMap hD hrs hM f f
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  let T : PairingSpace r D s hD hs →ₗᵢ[ℝ] Lp ℝ 2 (coneLaw M (r * s)) := ⟨T₀, hT₀⟩
  let E : PairingSpace r D s hD hs →L[ℝ] Completion (PairingSpace r D s hD hs) :=
    Completion.toComplL
  have hE : DenseRange E := Completion.denseRange_coe
  have hE' : IsUniformInducing E := Completion.isUniformInducing_coe _
  let V := T.toContinuousLinearMap.extend E
  have hV : ∀ f, V (E f) = T₀ f := fun f => T.toContinuousLinearMap.extend_eq hE hE' f
  have hVn : ∀ x, ‖V x‖ = ‖x‖ := fun x => by
    refine hE.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
    rw [hV, hT₀]
    exact (Completion.norm_coe f).symm
  let W : Completion (PairingSpace r D s hD hs) →ₗᵢ[ℝ] Lp ℝ 2 (coneLaw M (r * s)) :=
    ⟨V.toLinearMap, hVn⟩
  have hW : Function.Surjective W := by
    have h1 : IsClosed (Set.range W) := W.isometry.isClosedEmbedding.isClosed_range
    have h2 : ((lagMap hD hrs hM).range : Set (Lp ℝ 2 (coneLaw M (r * s)))) ⊆ Set.range W := by
      rintro _ ⟨f, rfl⟩
      exact ⟨E f, hV f⟩
    have h3 : closure ((lagMap hD hrs hM).range : Set (Lp ℝ 2 (coneLaw M (r * s)))) =
        Set.univ := by
      rw [← Submodule.topologicalClosure_coe, lagMap_dense, Submodule.top_coe]
    exact Set.range_eq_univ.1 (Set.eq_univ_of_univ_subset (h3 ▸ closure_minimal h2 h1))
  refine ⟨LinearIsometryEquiv.ofSurjective W hW, fun l => ?_, fun U hU => ?_⟩
  · exact (hV _).trans (lagMap_jackFun hD hrs hM l)
  · refine LinearIsometryEquiv.ext fun x => ?_
    refine hE.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
    have h1 : U.toLinearEquiv.toLinearMap.comp E.toLinearMap = T₀ :=
      ext_jackFun (M := Lp ℝ 2 (coneLaw M (r * s))) hα fun μ =>
        (hU μ).trans (lagMap_jackFun hD hrs hM μ).symm
    exact (LinearMap.congr_fun h1 f).trans (hV f).symm

/-- **Corollary 12.4** with the measure of Theorem 12.3, which exists and is unique. -/
theorem laguerre_model (hD : 0 < D) (hrs : 0 < r * s) (hs : s ∈ locusInf r D) :
    ∃! M : Measure Thoma, ∃ hM : IsMomentMeasure r D s M,
      ∃! U : Completion (PairingSpace r D s hD hs) ≃ₗᵢ[ℝ] Lp ℝ 2 (coneLaw M (r * s)),
        ∀ l : YoungDiagram, U (pairJack hD hs l : Completion (PairingSpace r D s hD hs)) =
          (√(hookBO D l))⁻¹ • coneLp hD hrs hM (lagFun D r s l) := by
  obtain ⟨M, hM, h⟩ := existsUnique_isMomentMeasure hD hrs hs
  exact ⟨M, ⟨hM, laguerre_model_of_isMomentMeasure hD hrs hs hM⟩, fun M' hM' => h M' hM'.1⟩

end JackFunctions
