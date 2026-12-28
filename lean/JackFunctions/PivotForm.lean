/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3, for Corollary 12.4: a form on `Λ`
for which the lowering operator `Δ` is adjoint to the multiplication by `p_1`.

`pivForm` is the form with `(P_λ, P_μ) = δ_{λμ} ⟨P_λ, P_λ⟩ ∏_{c ∈ λ} (r D - ξ_c) (s - ξ_c)`. The
factor is the numerator of the pivot. The main result is `pivForm_X_mul`: `(p_1 f, g) = (f, Δ g)`.
The operators `C = lap (1/D)` and `N` are symmetric for this form.
-/
import JackFunctions.Lowering
import JackFunctions.RelativeDimension

namespace JackFunctions

open Finset MvPolynomial GindikinRank

variable {α D r s : ℝ} {μ ν : YoungDiagram} {i : ℕ}

/-! ### The eigenvalues of the Laplace--Beltrami operator -/

/-- The eigenvalue of `lap α` on `P_μ`. -/
noncomputable def lapEig (α : ℝ) (μ : YoungDiagram) : ℝ := mCoeff μ (lap α (jackFun α μ))

lemma lap_jackFun' (hα : 0 < α) (μ : YoungDiagram) :
    lap α (jackFun α μ) = lapEig α μ • jackFun α μ := lap_jackFun hα μ

/-- One more cell in row `i` adds its content `y_i` to the eigenvalue. -/
lemma lapEig_addCell (hα : 0 < α) (h : Addable μ i) :
    lapEig α (addCell μ i) = lapEig α μ + yc α μ i := by
  have h1 := lap_iota_vec hα h.mem_range
  have h2 := jackEdge_pos_of_mem hα (addCell_mem_covers h)
  rw [iota_vec hα h, map_smul, lap_jackFun' hα, smul_smul, smul_smul] at h1
  have h3 := smul_jackFun_injective hα h1
  exact mul_left_cancel₀ h2.ne' (h3.trans (mul_comm _ _))

/-- `⟨p_1 P_μ, P_ν⟩ = 0` unless `ν` has one cell more than `μ`. -/
lemma zForm_X_mul_of_notMem (hα : 0 < α) (h : ν ∉ covers μ) :
    zForm α (X 0 * jackFun α μ) (jackFun α ν) = 0 := by
  rw [jack_pieri hα, map_sum, LinearMap.sum_apply]
  refine sum_eq_zero fun κ hκ => ?_
  have h1 : κ ≠ ν := fun h1 => h (by rw [← h1]; exact hκ)
  rw [map_smul, LinearMap.smul_apply, jackFun_orthogonal hα h1, smul_zero]

/-- `⟨P_μ, Δ P_ν⟩` in terms of `⟨P_μ, ∂P_ν/∂p_1⟩`. -/
lemma zForm_lowOp (hD : 0 < D) (r s : ℝ) (μ ν : YoungDiagram) :
    zForm (1 / D) (jackFun (1 / D) μ) (lowOp D r s (jackFun (1 / D) ν)) =
      (r * s + (r * D + s) * (lapEig (1 / D) ν - lapEig (1 / D) μ) +
        D * (lapEig (1 / D) ν - lapEig (1 / D) μ) ^ 2) *
          zForm (1 / D) (jackFun (1 / D) μ) (pderiv 0 (jackFun (1 / D) ν)) := by
  have hα : 0 < 1 / D := one_div_pos.2 hD
  set P := jackFun (1 / D) μ
  set Q := jackFun (1 / D) ν
  have hP : ∀ g, zForm (1 / D) P (lap (1 / D) g) =
      lapEig (1 / D) μ * zForm (1 / D) P g := fun g => by
    rw [← lap_symm, lap_jackFun' hα, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hU : zForm (1 / D) P (derU Q) =
      (lapEig (1 / D) ν - lapEig (1 / D) μ) * zForm (1 / D) P (pderiv 0 Q) := by
    have h := LinearMap.congr_fun (derU_eq hα) Q
    simp only [lapOp, LinearMap.sub_apply, Module.End.mul_apply, Derivation.coeFn_coe] at h
    rw [h, map_sub, hP, lap_jackFun' hα, Derivation.map_smul, map_smul, smul_eq_mul]
    ring
  have hW : zForm (1 / D) P (derU (lap (1 / D) Q) - lap (1 / D) (derU Q)) =
      (lapEig (1 / D) ν - lapEig (1 / D) μ) ^ 2 * zForm (1 / D) P (pderiv 0 Q) := by
    rw [map_sub, hP, lap_jackFun' hα, Derivation.map_smul, map_smul, smul_eq_mul, hU]
    ring
  have h : lowOp D r s Q = (r * s) • pderiv 0 Q + (r * D + s) • derU Q +
      D • (derU (lap (1 / D) Q) - lap (1 / D) (derU Q)) := rfl
  rw [h, map_add, map_add, map_smul, map_smul, map_smul, hU, hW]
  simp only [smul_eq_mul]; ring

/-! ### The form -/

/-- The numerator `∏_{c ∈ μ} (r D - ξ_c) (s - ξ_c)` of the pivot. -/
def rootProd (r D s : ℝ) (μ : YoungDiagram) : ℝ :=
  ∏ c ∈ μ.cells, (r * D - root D c) * (s - root D c)

lemma rootProd_addCell (r D s : ℝ) (h : Addable μ i) : rootProd r D s (addCell μ i) =
    (r * D - root D (i, μ.rowLen i)) * (s - root D (i, μ.rowLen i)) * rootProd r D s μ := by
  rw [rootProd, cells_addCell h, prod_insert (newCell_notMem μ i), rootProd]

/-- The Jack functions as a basis of `Λ`. -/
noncomputable def jackBasis (hα : 0 < α) : Module.Basis YoungDiagram ℝ SymF :=
  Module.Basis.mk (linearIndependent_jackFun hα) (span_jackFun hα).ge

@[simp] lemma jackBasis_apply (hα : 0 < α) (μ : YoungDiagram) :
    jackBasis hα μ = jackFun α μ := Module.Basis.mk_apply _ _ μ

/-- Two linear maps that agree on the Jack functions are equal. -/
lemma ext_jackFun (hα : 0 < α) {M : Type*} [AddCommMonoid M] [Module ℝ M] {S T : SymF →ₗ[ℝ] M}
    (h : ∀ μ, S (jackFun α μ) = T (jackFun α μ)) : S = T :=
  (jackBasis hα).ext fun μ => by rw [jackBasis_apply, h]

/-- The operator that multiplies `P_μ` by `rootProd r D s μ`. -/
noncomputable def rootOp (hD : 0 < D) (r s : ℝ) : SymF →ₗ[ℝ] SymF :=
  (jackBasis (one_div_pos.2 hD)).constr ℝ fun μ => rootProd r D s μ • jackFun (1 / D) μ

lemma rootOp_jackFun (hD : 0 < D) (r s : ℝ) (μ : YoungDiagram) :
    rootOp hD r s (jackFun (1 / D) μ) = rootProd r D s μ • jackFun (1 / D) μ := by
  rw [← jackBasis_apply (one_div_pos.2 hD), rootOp, Module.Basis.constr_basis, jackBasis_apply]

/-- The form with `(P_λ, P_μ) = δ_{λμ} ⟨P_λ, P_λ⟩ ∏_{c ∈ λ} (r D - ξ_c) (s - ξ_c)`. -/
noncomputable def pivForm (hD : 0 < D) (r s : ℝ) : SymF →ₗ[ℝ] SymF →ₗ[ℝ] ℝ :=
  (zForm (1 / D)).comp (rootOp hD r s)

lemma pivForm_jackFun_left (hD : 0 < D) (r s : ℝ) (μ : YoungDiagram) (g : SymF) :
    pivForm hD r s (jackFun (1 / D) μ) g =
      rootProd r D s μ * zForm (1 / D) (jackFun (1 / D) μ) g := by
  rw [pivForm, LinearMap.comp_apply, rootOp_jackFun, map_smul, LinearMap.smul_apply, smul_eq_mul]

lemma pivForm_comm (hD : 0 < D) (r s : ℝ) (f g : SymF) :
    pivForm hD r s f g = pivForm hD r s g f := by
  have hα : 0 < 1 / D := one_div_pos.2 hD
  suffices h : pivForm hD r s = (pivForm hD r s).flip from LinearMap.congr_fun₂ h f g
  refine ext_jackFun hα fun μ => ext_jackFun hα fun ν => ?_
  rw [LinearMap.flip_apply, pivForm_jackFun_left, pivForm_jackFun_left]
  by_cases h : μ = ν
  · subst h; rfl
  · rw [jackFun_orthogonal hα h, jackFun_orthogonal hα (Ne.symm h), mul_zero, mul_zero]

lemma pivForm_jackFun_right (hD : 0 < D) (r s : ℝ) (ν : YoungDiagram) (f : SymF) :
    pivForm hD r s f (jackFun (1 / D) ν) =
      rootProd r D s ν * zForm (1 / D) f (jackFun (1 / D) ν) := by
  rw [pivForm_comm, pivForm_jackFun_left, zForm_comm]

/-- **Multiplication by `p_1` is adjoint to `Δ`.** -/
theorem pivForm_X_mul (hD : 0 < D) (r s : ℝ) (f g : SymF) :
    pivForm hD r s (X 0 * f) g = pivForm hD r s f (lowOp D r s g) := by
  classical
  have hα : 0 < 1 / D := one_div_pos.2 hD
  suffices h : (pivForm hD r s).comp (mulOp (X 0)) = (pivForm hD r s).compl₂ (lowOp D r s) from
    LinearMap.congr_fun₂ h f g
  refine ext_jackFun hα fun μ => ext_jackFun hα fun ν => ?_
  rw [LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.mulLeft_apply,
    pivForm_jackFun_right, pivForm_jackFun_left, zForm_lowOp hD]
  have h1 := zForm_X_mul (1 / D) 0 (jackFun (1 / D) μ) (jackFun (1 / D) ν)
  rw [map_smul, smul_eq_mul, Nat.cast_zero, zero_add, mul_one] at h1
  by_cases h : ν ∈ covers μ
  · obtain ⟨i, hi, rfl⟩ := exists_of_mem_covers h
    rw [rootProd_addCell r D s hi, lapEig_addCell hα hi, h1, root, yc]
    field_simp
    ring
  · rw [zForm_X_mul_of_notMem hα h] at h1 ⊢
    rw [(mul_eq_zero.1 h1.symm).resolve_left hα.ne', mul_zero, mul_zero, mul_zero]

/-- The Laplace--Beltrami operator is symmetric. -/
lemma pivForm_lap (hD : 0 < D) (r s : ℝ) (f g : SymF) :
    pivForm hD r s (lap (1 / D) f) g = pivForm hD r s f (lap (1 / D) g) := by
  have hα : 0 < 1 / D := one_div_pos.2 hD
  suffices h : (pivForm hD r s).comp (lap (1 / D)) = (pivForm hD r s).compl₂ (lap (1 / D)) from
    LinearMap.congr_fun₂ h f g
  refine ext_jackFun hα fun μ => LinearMap.ext fun g => ?_
  rw [LinearMap.comp_apply, LinearMap.compl₂_apply, lap_jackFun' hα, map_smul,
    LinearMap.smul_apply, pivForm_jackFun_left, pivForm_jackFun_left, ← lap_symm,
    lap_jackFun' hα, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- The degree operator is symmetric. -/
lemma pivForm_derN (hD : 0 < D) (r s : ℝ) (f g : SymF) :
    pivForm hD r s (derN f) g = pivForm hD r s f (derN g) := by
  have hα : 0 < 1 / D := one_div_pos.2 hD
  suffices h : (pivForm hD r s).comp (derOp derN) = (pivForm hD r s).compl₂ (derOp derN) from
    LinearMap.congr_fun₂ h f g
  refine ext_jackFun hα fun μ => ext_jackFun hα fun ν => ?_
  show pivForm hD r s (derN (jackFun (1 / D) μ)) (jackFun (1 / D) ν) =
    pivForm hD r s (jackFun (1 / D) μ) (derN (jackFun (1 / D) ν))
  rw [derN_of_mem (jackFun_mem hα μ), derN_of_mem (jackFun_mem hα ν), map_smul, map_smul,
    LinearMap.smul_apply, pivForm_jackFun_left]
  by_cases h : μ = ν
  · rw [h]
  · rw [jackFun_orthogonal hα h, mul_zero, smul_zero, smul_zero]

lemma pivForm_one (hD : 0 < D) (r s : ℝ) (f : SymF) :
    pivForm hD r s 1 f = constantCoeff f := by
  have hα : 0 < 1 / D := one_div_pos.2 hD
  rw [← jackFun_bot hα, pivForm_jackFun_left, jackFun_bot hα, rootProd, YoungDiagram.cells_bot,
    prod_empty, one_mul, constantCoeff_eq]
  have h := zForm_monomial (1 / D) 0 1 f
  simpa [zNorm] using h

end JackFunctions
