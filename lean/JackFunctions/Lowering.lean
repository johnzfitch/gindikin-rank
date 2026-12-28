/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3, for Corollary 12.4: the lowering
operator of the Laguerre symmetric functions.

`lowOp D r s` is the operator `Δ` on `Λ` with
`Δ = r s ∂/∂p_1 + (r D + s) U + D [U, C]`. Here `C = lap (1/D)` is the Laplace--Beltrami operator
and `U` is the derivation with `U p_k = k p_{k-1}`, `U p_1 = 0`. The file proves
`[Δ, p_1] = 2 N + r s` and `[Δ, p_2] = 4 V + 2 (r D + s + 1 - D) p_1`, where `N` is the degree and
`V` is the derivation with `V p_k = k p_{k+1}`, and that `Δ` lowers the degree by one.
-/
import JackFunctions.Derivations
import Mathlib.Tactic.NoncommRing

namespace JackFunctions

open Finset MvPolynomial GindikinRank

variable {α D r s : ℝ}

/-! ### Identities for commutators -/

lemma comm_comm_ring {R : Type*} [Ring R] (U C A : R) :
    (U * C - C * U) * A - A * (U * C - C * U) =
      U * (C * A - A * C) - (C * A - A * C) * U + (U * A - A * U) * C - C * (U * A - A * U) := by
  noncomm_ring

lemma comm_low_ring {R : Type*} [Ring R] [Algebra ℝ R] (a b c : ℝ) (P U W A : R) :
    (a • P + b • U + c • W) * A - A * (a • P + b • U + c • W) =
      a • (P * A - A * P) + b • (U * A - A * U) + c • (W * A - A * W) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; module

/-- The same for operators on `Λ`. -/
lemma comm_comm (U C A : Module.End ℝ SymF) : (U * C - C * U) * A - A * (U * C - C * U) =
    U * (C * A - A * C) - (C * A - A * C) * U + (U * A - A * U) * C - C * (U * A - A * U) :=
  comm_comm_ring U C A

lemma comm_low (a b c : ℝ) (P U W A : Module.End ℝ SymF) :
    (a • P + b • U + c • W) * A - A * (a • P + b • U + c • W) =
      a • (P * A - A * P) + b • (U * A - A * U) + c • (W * A - A * W) :=
  comm_low_ring a b c P U W A

lemma comm_three (a b : ℝ) (U V S B : Module.End ℝ SymF) :
    U * (a • V + S + b • B) - (a • V + S + b • B) * U =
      a • (U * V - V * U) + (U * S - S * U) + b • (U * B - B * U) := by
  have h := comm_low_ring a 1 b V S B U
  rw [one_smul, one_smul] at h
  rw [← neg_sub, h]; module

/-! ### The lowering operator -/

/-- The lowering operator `Δ = r s ∂/∂p_1 + (r D + s) U + D [U, C]` with `C = lap (1/D)`. -/
noncomputable def lowOp (D r s : ℝ) : Module.End ℝ SymF :=
  (r * s) • derOp (pderiv 0) + (r * D + s) • derOp derU +
    D • (derOp derU * lapOp (1 / D) - lapOp (1 / D) * derOp derU)

/-- `C` preserves the degree. -/
lemma lap_mul_derN (hα : 0 < α) : lapOp α * derOp derN = derOp derN * lapOp α := by
  refine LinearMap.ext_on (span_jackFun hα) ?_
  rintro _ ⟨μ, rfl⟩
  have h1 := derN_of_mem (jackFun_mem hα μ)
  show lap α (derN (jackFun α μ)) = derN (lap α (jackFun α μ))
  rw [h1, map_smul, lap_jackFun hα, Derivation.map_smul, h1, smul_comm]

/-- `[Δ, p_1] = 2 N + r s`. -/
theorem lowOp_comm_zero (hD : 0 < D) (r s : ℝ) :
    lowOp D r s * mulOp (X 0) - mulOp (X 0) * lowOp D r s =
      (2 : ℝ) • derOp derN + (r * s) • 1 := by
  have h1 : derOp (pderiv 0) * mulOp (X 0) - mulOp (X 0) * derOp (pderiv 0) = 1 := by
    rw [derOp_mulOp, pderiv_X_self]; exact LinearMap.ext fun f => one_mul f
  have h2 : derOp derU * mulOp (X 0) - mulOp (X 0) * derOp derU = 0 := by
    rw [derOp_mulOp, derU_X_zero]; exact LinearMap.ext fun f => zero_mul f
  have h3 := lap_mulOp_zero (one_div_pos.2 hD).ne'
  have h4 : derOp derU * derOp derV - derOp derV * derOp derU = (2 : ℝ) • derOp derN :=
    LinearMap.ext derU_derV
  have h5 : derOp derU * ((1 / D) • derOp derV) - ((1 / D) • derOp derV) * derOp derU =
      (1 / D) • ((2 : ℝ) • derOp derN) := by
    rw [← h4, mul_smul_comm, smul_mul_assoc]; module
  rw [lowOp, comm_low, comm_comm, h1, h2, h3, h5, zero_mul, mul_zero, add_zero, sub_zero,
    smul_zero, add_zero, smul_smul, mul_one_div_cancel hD.ne', one_smul, add_comm]

/-- `[Δ, p_2] = 4 V + 2 (r D + s + 1 - D) p_1`. -/
theorem lowOp_comm_one (hD : 0 < D) (r s : ℝ) :
    lowOp D r s * mulOp (X 1) - mulOp (X 1) * lowOp D r s =
      (4 : ℝ) • derOp derV + (2 * (r * D + s + 1 - D)) • mulOp (X 0) := by
  have h1 : derOp (pderiv 0) * mulOp (X 1) - mulOp (X 1) * derOp (pderiv 0) = 0 := by
    rw [derOp_mulOp, pderiv_X_of_ne (by simp)]; exact LinearMap.ext fun f => zero_mul f
  have h2 : derOp derU * mulOp (X 1) - mulOp (X 1) * derOp derU = (2 : ℝ) • mulOp (X 0) := by
    have h := derU_X_succ 0
    rw [Nat.cast_zero, zero_add, zero_add] at h
    rw [derOp_mulOp, h]
    exact LinearMap.ext fun f => by simp
  have h3 := lap_mulOp_one (one_div_pos.2 hD).ne'
  have h3' := lap_mulOp_zero (one_div_pos.2 hD).ne'
  have h4 : derOp derU * derOp derV2 - derOp derV2 * derOp derU = (3 : ℝ) • derOp derV :=
    LinearMap.ext derU_derV2
  have h7 : derOp derU * mulOp (X 0 * X 0) - mulOp (X 0 * X 0) * derOp derU = 0 := by
    rw [derOp_mulOp, Derivation.leibniz, derU_X_zero, smul_zero, add_zero]
    exact LinearMap.ext fun f => zero_mul f
  have h9 : ((2 : ℝ) • mulOp (X 0)) * lapOp (1 / D) - lapOp (1 / D) * ((2 : ℝ) • mulOp (X 0)) =
      (-2 : ℝ) • (lapOp (1 / D) * mulOp (X 0) - mulOp (X 0) * lapOp (1 / D)) := by
    rw [smul_mul_assoc, mul_smul_comm]; module
  rw [lowOp, comm_low, comm_comm, h1, h2, h3, comm_three, h4, h7, h2, add_sub_assoc, h9, h3']
  match_scalars <;> field_simp <;> ring

/-- `[Δ, N] = Δ`: the operator `Δ` lowers the degree by one. -/
theorem lowOp_comm_derN (hD : 0 < D) (r s : ℝ) :
    lowOp D r s * derOp derN - derOp derN * lowOp D r s = lowOp D r s := by
  have h1 : derOp (pderiv 0) * derOp derN - derOp derN * derOp (pderiv 0) = derOp (pderiv 0) :=
    LinearMap.ext fun f => by
      have h := derN_pderiv f
      show pderiv 0 (derN f) - derN (pderiv 0 f) = pderiv 0 f
      rw [← neg_sub, h, neg_neg]
  have h2 : derOp derU * derOp derN - derOp derN * derOp derU = derOp derU :=
    LinearMap.ext fun f => by
      have h := derN_derU f
      show derU (derN f) - derN (derU f) = derU f
      rw [← neg_sub, h, neg_neg]
  have h3 := lap_mul_derN (one_div_pos.2 hD)
  rw [lowOp, comm_low, comm_comm, h1, h2, h3, sub_self, mul_zero, zero_mul, sub_zero, zero_add]

/-- The coefficients of `N f`. -/
lemma coeff_derN (f : SymF) (a : ℕ →₀ ℕ) : (derN f).coeff a =
    ((Finsupp.weight (fun k : ℕ => k + 1) a : ℕ) : ℝ) * f.coeff a := by
  have h2 : ∀ b : ℕ →₀ ℕ, derN (monomial b (f.coeff b)) =
      monomial b (((Finsupp.weight (fun k : ℕ => k + 1) b : ℕ) : ℝ) * f.coeff b) := fun b => by
    rw [derN_of_mem (isWeightedHomogeneous_monomial _ b _ rfl), smul_monomial, smul_eq_mul]
  conv_lhs => rw [f.as_sum, map_sum]
  simp only [h2, coeff_sum, coeff_monomial]
  rw [sum_ite_eq']
  split_ifs with h3
  · rfl
  · rw [notMem_support_iff.1 h3, mul_zero]

/-- The degree is not negative. -/
lemma derN_eq_neg {f : SymF} {c : ℝ} (hc : 0 < c) (h : derN f = -c • f) : f = 0 := by
  refine MvPolynomial.ext _ _ fun a => ?_
  have h2 := coeff_derN f a
  rw [h, coeff_smul, smul_eq_mul] at h2
  have h3 : (0 : ℝ) ≤ (Finsupp.weight (fun k : ℕ => k + 1) a : ℕ) := Nat.cast_nonneg _
  have h4 : ((Finsupp.weight (fun k : ℕ => k + 1) a : ℕ) + c) * f.coeff a = 0 := by
    linear_combination -h2
  rw [(mul_eq_zero.1 h4).resolve_left (by linarith)]
  rfl

/-- `f` has degree `n` if `N f = n f`. -/
lemma mem_symDeg_of_derN {f : SymF} {n : ℕ} (h : derN f = (n : ℝ) • f) : f ∈ symDeg n := by
  intro a ha
  have h2 := coeff_derN f a
  rw [h, coeff_smul, smul_eq_mul] at h2
  exact_mod_cast (mul_right_cancel₀ ha h2).symm

/-- `Δ^m f = 0` for `f` of degree `n < m`. -/
lemma lowOp_pow_eq_zero (hD : 0 < D) (r s : ℝ) {n m : ℕ} {f : SymF} (hf : f ∈ symDeg n)
    (h : n < m) : (lowOp D r s ^ m) f = 0 := by
  have h1 : ∀ m : ℕ, derN ((lowOp D r s ^ m) f) = ((n : ℝ) - m) • (lowOp D r s ^ m) f := fun m => by
    induction m with
    | zero => simpa using derN_of_mem hf
    | succ m ih =>
      have h2 := LinearMap.congr_fun (lowOp_comm_derN hD r s) ((lowOp D r s ^ m) f)
      simp only [LinearMap.sub_apply, Module.End.mul_apply, Derivation.coeFn_coe, ih,
        map_smul] at h2
      rw [pow_succ', Module.End.mul_apply, ← sub_eq_iff_eq_add'.2 (sub_eq_iff_eq_add.1 h2)]
      push_cast; module
  refine derN_eq_neg (c := (m : ℝ) - n) (sub_pos.2 (by exact_mod_cast h)) ?_
  rw [h1, neg_sub]

/-- `Δ` is locally nilpotent. -/
lemma exists_lowOp_pow_eq_zero (hD : 0 < D) (r s : ℝ) (f : SymF) :
    ∃ n, ∀ m, n ≤ m → (lowOp D r s ^ m) f = 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial a c => exact ⟨_, fun m hm => lowOp_pow_eq_zero hD r s
      (isWeightedHomogeneous_monomial _ a c rfl) (Nat.lt_of_succ_le hm)⟩
  | add p q hp hq =>
    obtain ⟨n, hn⟩ := hp
    obtain ⟨n', hn'⟩ := hq
    exact ⟨max n n', fun m hm => by rw [map_add, hn m ((le_max_left _ _).trans hm),
      hn' m ((le_max_right _ _).trans hm), add_zero]⟩

end JackFunctions
