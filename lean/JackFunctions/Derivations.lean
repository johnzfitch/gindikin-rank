/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3, for Corollary 12.4: derivations of
`Λ` and their commutators with the Laplace--Beltrami operator.

The derivations are `N p_k = k p_k` (the degree), `V p_k = k p_{k+1}`, `V₂ p_k = k p_{k+2}` and
`U p_k = k p_{k-1}` with `U p_1 = 0`. With `C = lap α`, `[C, p_1] = α V` (`lap_mulOp_zero`),
`[C, p_2] = 2 α V₂ + p_1² + (α - 1) p_2` (`lap_mulOp_one`) and `U = [∂/∂p_1, C]` (`derU_eq`).
-/
import JackFunctions.Harmonicity
import Mathlib.RingTheory.Derivation.Lie

namespace JackFunctions

open Finset MvPolynomial GindikinRank

variable {α : ℝ}

/-! ### The derivations -/

/-- The derivation `N` with `N p_k = k p_k`. -/
noncomputable def derN : Derivation ℝ SymF SymF := mkDerivation ℝ fun k => ((k : ℝ) + 1) • X k

/-- The derivation `V` with `V p_k = k p_{k+1}`. -/
noncomputable def derV : Derivation ℝ SymF SymF :=
  mkDerivation ℝ fun k => ((k : ℝ) + 1) • X (k + 1)

/-- The derivation with `p_k ↦ k p_{k+2}`. -/
noncomputable def derV2 : Derivation ℝ SymF SymF :=
  mkDerivation ℝ fun k => ((k : ℝ) + 1) • X (k + 2)

/-- The derivation `U` with `U p_k = k p_{k-1}` for `k ≥ 2` and `U p_1 = 0`. -/
noncomputable def derU : Derivation ℝ SymF SymF :=
  mkDerivation ℝ fun k => if k = 0 then 0 else ((k : ℝ) + 1) • X (k - 1)

@[simp] lemma derN_X (k : ℕ) : derN (X k) = ((k : ℝ) + 1) • X k := mkDerivation_X _ _ _
@[simp] lemma derV_X (k : ℕ) : derV (X k) = ((k : ℝ) + 1) • X (k + 1) := mkDerivation_X _ _ _
@[simp] lemma derV2_X (k : ℕ) : derV2 (X k) = ((k : ℝ) + 1) • X (k + 2) := mkDerivation_X _ _ _
@[simp] lemma derU_X_zero : derU (X 0) = 0 := by simp [derU]
@[simp] lemma derU_X_succ (k : ℕ) : derU (X (k + 1)) = ((k : ℝ) + 2) • X k := by
  rw [derU, mkDerivation_X, ite_eq_right k.succ_ne_zero, Nat.add_sub_cancel]
  push_cast; congr 1; ring

/-- Two derivations whose commutator agrees with a derivation on the power sums. -/
lemma comm_of_X (d₁ d₂ d₃ : Derivation ℝ SymF SymF)
    (h : ∀ k, d₁ (d₂ (X k)) - d₂ (d₁ (X k)) = d₃ (X k)) (f : SymF) :
    d₁ (d₂ f) - d₂ (d₁ f) = d₃ f := by
  have h1 : ⁅d₁, d₂⁆ = d₃ := derivation_ext fun k => by rw [Derivation.commutator_apply]; exact h k
  rw [← h1, Derivation.commutator_apply]

lemma derU_derV (f : SymF) : derU (derV f) - derV (derU f) = (2 : ℝ) • derN f := by
  refine comm_of_X derU derV ((2 : ℝ) • derN) (fun k => ?_) f
  rcases k with _ | k
  · simp
  · simp only [derV_X, derU_X_succ, Derivation.map_smul, smul_smul, ← sub_smul,
      Derivation.smul_apply, derN_X]
    push_cast; congr 1; ring

lemma derU_derV2 (f : SymF) : derU (derV2 f) - derV2 (derU f) = (3 : ℝ) • derV f := by
  refine comm_of_X derU derV2 ((3 : ℝ) • derV) (fun k => ?_) f
  rcases k with _ | k
  · simp only [derV2_X, derU_X_succ, derU_X_zero, Derivation.map_smul, map_zero, sub_zero,
      smul_smul, Derivation.smul_apply, derV_X]
    push_cast; congr 1; ring
  · simp only [derV2_X, derU_X_succ, Derivation.map_smul, smul_smul,
      show k + 1 + 2 = (k + 2) + 1 from rfl, ← sub_smul, Derivation.smul_apply, derV_X]
    push_cast; congr 1; ring

lemma pderiv_derV (f : SymF) : pderiv 0 (derV f) - derV (pderiv 0 f) = 0 := by
  refine comm_of_X (pderiv 0) derV 0 (fun k => ?_) f
  rcases k with _ | k
  · simp
  · simp

lemma derN_derU (f : SymF) : derN (derU f) - derU (derN f) = -derU f := by
  refine comm_of_X derN derU (-derU) (fun k => ?_) f
  rcases k with _ | k
  · simp
  · simp only [derU_X_succ, Derivation.map_smul, derN_X, smul_smul, ← sub_smul,
      Derivation.neg_apply, ← neg_smul]
    push_cast; congr 1; ring

lemma derN_pderiv (f : SymF) : derN (pderiv 0 f) - pderiv 0 (derN f) = -pderiv 0 f := by
  refine comm_of_X derN (pderiv 0) (-pderiv 0) (fun k => ?_) f
  rcases k with _ | k
  · simp
  · simp

lemma pderiv_derU (k : ℕ) (f : SymF) :
    pderiv k (derU f) - derU (pderiv k f) = ((k : ℝ) + 2) • pderiv (k + 1) f := by
  refine comm_of_X (pderiv k) derU (((k : ℝ) + 2) • pderiv (k + 1)) (fun j => ?_) f
  rcases j with _ | j
  · by_cases h : k = 0
    · subst h; simp
    · simp [pderiv_X_of_ne (Ne.symm h)]
  · by_cases h : j = k
    · subst h
      rw [derU_X_succ, Derivation.map_smul, pderiv_X_self, pderiv_X_of_ne (Nat.succ_ne_self j),
        map_zero, Derivation.smul_apply, pderiv_X_self, sub_zero]
    · rw [derU_X_succ, Derivation.map_smul, pderiv_X_of_ne h, Derivation.smul_apply,
        pderiv_X_of_ne (fun h1 => h (Nat.succ_injective h1))]
      by_cases h1 : j + 1 = k
      · subst h1; simp
      · simp [pderiv_X_of_ne h1]

/-- `U` is adjoint to `V`. -/
lemma zForm_derV (α : ℝ) (f g : SymF) : zForm α (derV f) g = zForm α f (derU g) := by
  induction f using MvPolynomial.induction_on generalizing g with
  | C a =>
    rw [show derV (C a) = 0 from derV.map_algebraMap a, map_zero, LinearMap.zero_apply,
      ← mul_one (C a), ← smul_eq_C_mul, map_smul, LinearMap.smul_apply]
    have h : ∀ g : SymF, zForm α 1 g = g.coeff 0 := fun g => by
      have := zForm_monomial α 0 1 g
      simpa [zNorm] using this
    have h1 : ∀ p : SymF, constantCoeff (derU p) = 0 := fun p => by
      induction p using MvPolynomial.induction_on with
      | C a => rw [show derU (C a) = 0 from derU.map_algebraMap a, map_zero]
      | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
      | mul_X p k hp =>
        have h2 : constantCoeff (derU (X k)) = 0 := by
          rcases k with _ | k
          · simp
          · rw [derU_X_succ, smul_eq_C_mul, map_mul, constantCoeff_X, mul_zero]
        rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, h2, hp,
          mul_zero, mul_zero, add_zero]
    rw [h, ← constantCoeff_eq, h1, smul_zero]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X p k hp =>
    have h1 := pderiv_derU k g
    rw [Derivation.leibniz, derV_X, smul_eq_mul, smul_eq_mul, mul_comm p (_ • _), smul_mul_assoc,
      mul_comm p, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, zForm_X_mul,
      zForm_X_mul, zForm_X_mul, hp, derU.map_smul, sub_eq_iff_eq_add.1 h1]
    simp only [map_add, map_smul, smul_eq_mul]
    push_cast; ring

/-! ### The operators -/

/-- Multiplication by `f`. -/
noncomputable abbrev mulOp (f : SymF) : Module.End ℝ SymF := LinearMap.mulLeft ℝ f

/-- A derivation as a linear operator. -/
noncomputable abbrev derOp (d : Derivation ℝ SymF SymF) : Module.End ℝ SymF := (d : SymF →ₗ[ℝ] SymF)

/-- The Laplace--Beltrami operator, as an element of the algebra of linear operators. -/
noncomputable abbrev lapOp (α : ℝ) : Module.End ℝ SymF := lap α

/-- The commutator of a derivation with a multiplication. -/
lemma derOp_mulOp (d : Derivation ℝ SymF SymF) (f : SymF) :
    derOp d * mulOp f - mulOp f * derOp d = mulOp (d f) := LinearMap.ext fun g => by
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
    Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
  ring

lemma iota_X_pow_mul_lUp (α : ℝ) (d : Derivation ℝ SymF SymF) (j : ℕ)
    (h : ∀ k, d (X k) = ((k : ℝ) + 1) • X (k + 1 + j)) (f : SymF) :
    iota (Polynomial.X ^ j * lUp α f) = α • d f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [show lUp α (C a) = 0 from (lUp α).map_algebraMap a, show d (C a) = 0 from
      d.map_algebraMap a, mul_zero, map_zero, smul_zero]
  | add p q hp hq => rw [map_add, map_add, mul_add, map_add, hp, hq, smul_add]
  | mul_X p k hp =>
    have h1 : iota (Polynomial.X ^ j * lUp α (X k)) = α • d (X k) := by
      rw [lUp, mkDerivation_X, mul_comm, Polynomial.monomial_mul_X_pow, iota_monomial, h,
        smul_smul, smul_eq_C_mul, mul_comm]
    rw [Derivation.leibniz, Derivation.leibniz, mul_add, map_add, mul_smul_comm, mul_smul_comm,
      map_smul, map_smul, hp, h1, smul_add, smul_comm α p, smul_comm α (X k : SymF)]

/-- `[C, p_1] = α V`. -/
lemma lap_mulOp_zero (hα : α ≠ 0) :
    lapOp α * mulOp (X 0) - mulOp (X 0) * lapOp α = α • derOp derV := LinearMap.ext fun f => by
  have h1 := iota_X_pow_mul_lUp α derV 0 (fun k => derV_X k) f
  have h2 := lap_X_mul hα 0 f
  rw [Polynomial.monomial_zero_left, lax_C] at h2
  rw [pow_zero, one_mul] at h1 h2
  rw [h1] at h2
  simp only [lapOp, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
    LinearMap.smul_apply, Derivation.coeFn_coe, h2]
  push_cast; module

/-- `[C, p_2] = 2 α V₂ + p_1² + (α - 1) p_2`. -/
lemma lap_mulOp_one (hα : α ≠ 0) : lapOp α * mulOp (X 1) - mulOp (X 1) * lapOp α =
    (2 * α) • derOp derV2 + mulOp (X 0 * X 0) + (α - 1) • mulOp (X 1) := LinearMap.ext fun f => by
  have h1 := iota_X_pow_mul_lUp α derV2 1 (fun k => derV2_X k) f
  have h2 := lap_X_mul hα 1 f
  rw [lax_monomial, map_add, map_add, h1, iota_smul, iota_monomial] at h2
  simp only [lapOp, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
    LinearMap.add_apply, LinearMap.smul_apply, Derivation.coeFn_coe, h2, range_one, sum_singleton,
    Nat.sub_self, Nat.sub_zero, iota_monomial, mul_assoc]
  push_cast; module

/-- `U = [∂/∂p_1, C]`. -/
lemma derU_eq (hα : 0 < α) :
    derOp derU = derOp (pderiv 0) * lapOp α - lapOp α * derOp (pderiv 0) := by
  refine LinearMap.ext fun g => ?_
  refine sub_eq_zero.1 (zForm_self_eq_zero hα ?_)
  set u := derOp derU g - (derOp (pderiv 0) * lapOp α - lapOp α * derOp (pderiv 0)) g
  suffices h : ∀ f, zForm α f u = 0 from h u
  intro f
  have h1 := LinearMap.congr_fun (lap_mulOp_zero hα.ne') f
  have h2 := congrArg (fun F => zForm α F g) h1
  have h3 := zForm_derV α f g
  have h4 := zForm_X_mul α 0 f (lap α g)
  have h5 := zForm_X_mul α 0 (lap α f) g
  have h6 := lap_symm α (X 0 * f) g
  have h7 := lap_symm α f (pderiv 0 g)
  simp only [lapOp, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply, map_sub,
    LinearMap.smul_apply, Derivation.coeFn_coe, map_smul, smul_eq_mul, Nat.cast_zero, zero_add,
    mul_one] at h2 h4 h5
  simp only [u, lapOp, LinearMap.sub_apply, Module.End.mul_apply, Derivation.coeFn_coe, map_sub]
  refine mul_left_cancel₀ hα.ne' ?_
  linear_combination -h2 - α * h3 + h6 + h4 - h5 - α * h7

/-- `N` is multiplication by `n` on `Λ_n`. -/
lemma derN_of_mem {n : ℕ} {f : SymF} (hf : f ∈ symDeg n) : derN f = (n : ℝ) • f := by
  have h1 : ∀ a : ℕ →₀ ℕ, derN (monomial a 1) =
      ((Finsupp.weight (fun k : ℕ => k + 1) a : ℕ) : ℝ) • monomial a 1 := fun a => by
    induction a using Finsupp.induction_linear with
    | zero => simp [show (monomial 0 1 : SymF) = 1 from rfl]
    | add a b ha hb =>
      rw [← one_mul (1 : ℝ), ← monomial_mul_monomial, Derivation.leibniz, ha, hb, map_add]
      simp only [smul_eq_mul]
      push_cast
      rw [add_smul, mul_smul_comm, mul_smul_comm, mul_comm (monomial b 1) (monomial a 1)]
      abel
    | single k n =>
      rw [← X_pow_eq_monomial, Derivation.leibniz_pow, derN_X, Finsupp.weight_single]
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel, smul_eq_mul, mul_smul_comm, ← pow_succ, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_smul, smul_eq_mul]
        push_cast; rfl
  rw [f.as_sum, map_sum, smul_sum]
  refine sum_congr rfl fun a ha => ?_
  have h2 : (monomial a (f.coeff a) : SymF) = f.coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h2, Derivation.map_smul, h1, hf (mem_support_iff.1 ha), smul_comm]

end JackFunctions
