/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3, for the measure at `s = j D`: the
operator `Δ` in `n` variables.

At `s = n D` the operator `Δ` acts on symmetric polynomials in `n` variables as
`∑_i (x_i ∂_i² + (r - n + 1) D ∂_i) + 2 D ∑_{i<k} (x_i ∂_i - x_k ∂_k) / (x_i - x_k)`
(`toVars_lowOp`). The quotients are polynomials.
-/
import JackFunctions.Lowering
import JackFunctions.PivotForm
import JackFunctions.TorusLink

namespace JackFunctions

open Finset MvPolynomial GindikinRank

variable {α D r : ℝ} {n : ℕ}

/-- A derivation in `n` variables and a derivation of `Λ` that agree on the power sums. -/
lemma der_toVars (d : Derivation ℝ (MvPolynomial (Fin n) ℝ) (MvPolynomial (Fin n) ℝ))
    (δ : Derivation ℝ SymF SymF) (h : ∀ k, d (toVars n (X k)) = toVars n (δ (X k))) (f : SymF) :
    d (toVars n f) = toVars n (δ f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have h1 : (C c : SymF) = algebraMap ℝ SymF c := rfl
    rw [h1, AlgHom.commutes, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f k hf =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hf, h]
    simp only [smul_eq_mul, map_add, map_mul]

lemma der_sum_apply {ι : Type*} (S : Finset ι)
    (d : ι → Derivation ℝ (MvPolynomial (Fin n) ℝ) (MvPolynomial (Fin n) ℝ))
    (F : MvPolynomial (Fin n) ℝ) : (∑ i ∈ S, d i) F = ∑ i ∈ S, d i F := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℝ)
    (A := MvPolynomial (Fin n) ℝ) (M := MvPolynomial (Fin n) ℝ)) d S) F
  rw [Finset.sum_apply] at h
  exact h

/-- `∑_i ∂_i`. -/
noncomputable def sumD (n : ℕ) : Derivation ℝ (MvPolynomial (Fin n) ℝ) (MvPolynomial (Fin n) ℝ) :=
  ∑ o, pderiv o

lemma sumD_apply (F : MvPolynomial (Fin n) ℝ) : sumD n F = ∑ o, pderiv o F := by
  rw [sumD, der_sum_apply]

/-- `∑_i x_i ∂_i`. -/
noncomputable def sumE (n : ℕ) : Derivation ℝ (MvPolynomial (Fin n) ℝ) (MvPolynomial (Fin n) ℝ) :=
  ∑ o, (X o : MvPolynomial (Fin n) ℝ) • pderiv o

lemma sumE_apply (F : MvPolynomial (Fin n) ℝ) : sumE n F = ∑ o, eul o F := by
  rw [sumE, der_sum_apply]; rfl

lemma sumE_toVars (f : SymF) : sumE n (toVars n f) = toVars n (derN f) := by
  refine der_toVars _ _ (fun k => ?_) f
  rw [sumE_apply, derN_X, map_smul, toVars_X, psum, smul_sum, ← psum]
  refine sum_congr rfl fun o _ => ?_
  rw [eul, pderiv_psum, smul_eq_C_mul]; ring

lemma sumD_toVars (f : SymF) :
    sumD n (toVars n f) = toVars n (derU f) + (n : ℝ) • toVars n (pderiv 0 f) := by
  have h := der_toVars (sumD n) (derU + (n : ℝ) • pderiv 0) (fun k => ?_) f
  · rw [h, Derivation.add_apply, Derivation.smul_apply, map_add, map_smul]
  · rw [Derivation.add_apply, Derivation.smul_apply, sumD_apply, toVars_X]
    simp only [pderiv_psum]
    rcases k with _ | k
    · rw [derU_X_zero, pderiv_X_self, zero_add, map_smul, map_one]
      simp [smul_eq_C_mul]
    · rw [derU_X_succ, pderiv_X_of_ne (Nat.succ_ne_zero k), smul_zero, add_zero, map_smul,
        toVars_X, psum, smul_sum]
      refine sum_congr rfl fun o _ => ?_
      rw [smul_eq_C_mul]; push_cast; congr 2; ring

/-- The Laplace--Beltrami operator in `n` variables. -/
lemma toVars_lap (hα : 0 < α) (f : SymF) :
    (2 * α) • toVars n (lap α f) =
      α ^ 2 • csOp (1 / α) (toVars n f) - ((n + α - 1) * α) • sumE n (toVars n f) := by
  have h : (2 * α) • (toVars n).toLinearMap.comp (lap α) =
      (∑ o, (cher α o).comp (cher α o)).comp (toVars n).toLinearMap -
        ((n + α - 1) * α) • (toVars n).toLinearMap.comp derN.toLinearMap := by
    refine ext_jackFun hα fun μ => ?_
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.sum_apply, AlgHom.toLinearMap_apply]
    change _ = _ - ((n + α - 1) * α) • toVars n (derN (jackFun α μ))
    rw [sum_cher_cher hα.ne' (isSymmetric_toVars n _), csOp_toVars_jackFun hα, eigB_sq hα,
      derN_of_mem (jackFun_mem hα μ), map_smul]
    generalize hm : mCoeff μ (lap α (jackFun α μ)) = e
    rw [lap_jackFun hα, hm, map_smul]
    module
  have h1 := LinearMap.congr_fun h f
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.sum_apply, AlgHom.toLinearMap_apply] at h1
  rw [sum_cher_cher hα.ne' (isSymmetric_toVars n _)] at h1
  rw [h1, sumE_toVars]; rfl

/-! ### The quotients -/

lemma exists_quot (o j : Fin n) (G : MvPolynomial (Fin n) ℝ) :
    ∃ q, (X o - X j) * q = G - rename (Equiv.swap o j) G := by
  induction G using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp⟩
  | add F G hF hG =>
    obtain ⟨p, hp⟩ := hF
    obtain ⟨q, hq⟩ := hG
    exact ⟨p + q, by rw [mul_add, hp, hq, map_add]; ring⟩
  | mul_X F k hF =>
    obtain ⟨p, hp⟩ := hF
    have h1 : ∃ e, (X o - X j) * e = (X k - X (Equiv.swap o j k) : MvPolynomial (Fin n) ℝ) := by
      by_cases h2 : k = o
      · subst h2; exact ⟨1, by rw [Equiv.swap_apply_left, mul_one]⟩
      · by_cases h3 : k = j
        · subst h3; exact ⟨-1, by rw [Equiv.swap_apply_right]; ring⟩
        · exact ⟨0, by rw [Equiv.swap_apply_of_ne_of_ne h2 h3]; ring⟩
    obtain ⟨e, he⟩ := h1
    refine ⟨p * X k + rename (Equiv.swap o j) F * e, ?_⟩
    rw [map_mul, rename_X]
    linear_combination X k * hp + rename (Equiv.swap o j) F * he

/-- `(x_i ∂_i F - x_k ∂_k F) / (x_i - x_k)`. -/
noncomputable def quot (F : MvPolynomial (Fin n) ℝ) (x : Fin n × Fin n) : MvPolynomial (Fin n) ℝ :=
  (exists_quot x.1 x.2 (eul x.1 F)).choose

lemma quot_spec {F : MvPolynomial (Fin n) ℝ} (hF : F.IsSymmetric) (x : Fin n × Fin n) :
    (X x.1 - X x.2) * quot F x = eul x.1 F - eul x.2 F := by
  rw [quot, (exists_quot x.1 x.2 (eul x.1 F)).choose_spec, rename_eul hF, Equiv.swap_apply_left]

lemma pairOp_eq {F : MvPolynomial (Fin n) ℝ} (hF : F.IsSymmetric) {x : Fin n × Fin n}
    (hx : x.1 ≠ x.2) : pairOp F x = (X x.1 + X x.2) * quot F x := by
  refine mul_left_cancel₀ (X_sub_X_ne_zero hx) ?_
  have h1 := exch_spec hx (eul x.1 F)
  have h2 := exch_spec hx.symm (eul x.2 F)
  rw [rename_eul hF, Equiv.swap_apply_left] at h1 h2
  rw [pairOp]
  linear_combination h1 - h2 - (X x.1 + X x.2) * quot_spec hF x

lemma pderiv_comm' (o j : Fin n) (F : MvPolynomial (Fin n) ℝ) :
    pderiv o (pderiv j F) = pderiv j (pderiv o F) := by
  have h : ⁅(pderiv o : Derivation ℝ (MvPolynomial (Fin n) ℝ) _), pderiv j⁆ = 0 :=
    derivation_ext fun k => by
      rw [Derivation.commutator_apply]
      classical simp only [pderiv_X, Pi.single_apply]
      split_ifs <;> simp
  have h1 := DFunLike.congr_fun h F
  rw [Derivation.commutator_apply] at h1
  exact sub_eq_zero.1 h1

lemma sumD_pderiv (o : Fin n) (F : MvPolynomial (Fin n) ℝ) :
    sumD n (pderiv o F) = pderiv o (sumD n F) := by
  rw [sumD_apply, sumD_apply, map_sum]
  exact sum_congr rfl fun j _ => pderiv_comm' j o F

lemma sumD_X (o : Fin n) : sumD n (X o) = 1 := by
  rw [sumD_apply, sum_eq_single_of_mem o (mem_univ _) fun j _ hj => pderiv_X_of_ne hj.symm,
    pderiv_X_self]

lemma sumD_eul (o : Fin n) (F : MvPolynomial (Fin n) ℝ) :
    sumD n (eul o F) = pderiv o F + eul o (sumD n F) := by
  rw [eul, Derivation.leibniz, sumD_X, sumD_pderiv, eul, smul_eq_mul, smul_eq_mul]
  ring

/-- The commutator with a pair term. -/
lemma sumD_pairOp {F : MvPolynomial (Fin n) ℝ} (hF : F.IsSymmetric)
    (hF' : (sumD n F).IsSymmetric) {x : Fin n × Fin n} (hx : x.1 ≠ x.2) :
    sumD n (pairOp F x) = pairOp (sumD n F) x + 4 * quot F x - (pderiv x.1 F + pderiv x.2 F) := by
  refine mul_left_cancel₀ (X_sub_X_ne_zero hx) ?_
  have h1 := quot_spec hF x
  have h2 := quot_spec hF' x
  have h3 := congrArg (sumD n) h1
  rw [Derivation.leibniz, map_sub, map_sub, sumD_X, sumD_X, sub_self, smul_zero, add_zero,
    sumD_eul, sumD_eul, smul_eq_mul] at h3
  rw [pairOp_eq hF hx, pairOp_eq hF' hx, Derivation.leibniz, map_add, sumD_X, sumD_X, smul_eq_mul,
    smul_eq_mul]
  simp only [eul] at h1 h2 h3
  linear_combination (X x.1 + X x.2) * h3 - (X x.1 + X x.2) * h2 - 2 * h1

lemma sum_pairs_add (f : Fin n → MvPolynomial (Fin n) ℝ) :
    ∑ x ∈ pairs n, (f x.1 + f x.2) = ((n : ℝ) - 1) • ∑ o, f o := by
  rw [← sum_erase_eq_sum_pairs (fun o _ => f o), smul_sum]
  refine sum_congr rfl fun o _ => ?_
  rw [sum_const, card_erase_of_mem (mem_univ o), card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub (by have := o.2; omega), Nat.cast_one]

/-- The commutator of `∑_i ∂_i` with the Calogero--Sutherland operator. -/
lemma sumD_csOp {F : MvPolynomial (Fin n) ℝ} (hF : F.IsSymmetric)
    (hF' : (sumD n F).IsSymmetric) : sumD n (csOp D F) - csOp D (sumD n F) =
      (2 : ℝ) • ∑ o, X o * pderiv o (pderiv o F) + sumD n F +
        (4 * D) • ∑ x ∈ pairs n, quot F x - (D * (n - 1)) • sumD n F := by
  have h1 : ∀ o, sumD n (eul o (eul o F)) =
      eul o (eul o (sumD n F)) + ((2 : ℝ) • (X o * pderiv o (pderiv o F)) + pderiv o F) :=
    fun o => by
      have h2 : pderiv o (eul o F) = pderiv o F + X o * pderiv o (pderiv o F) := by
        rw [eul, pderiv_mul, pderiv_X_self, one_mul]
      have h3 : eul o (pderiv o F + eul o (sumD n F)) =
          X o * pderiv o (pderiv o F) + eul o (eul o (sumD n F)) := by
        rw [eul, map_add, mul_add]; rfl
      rw [sumD_eul, sumD_eul, h2, h3, two_smul]; ring
  have e4 : ∀ y : MvPolynomial (Fin n) ℝ, (4 : ℝ) • y = 4 * y := fun y => by
    rw [smul_eq_C_mul, map_ofNat]
  have h2 : sumD n (∑ x ∈ pairs n, pairOp F x) = ∑ x ∈ pairs n, pairOp (sumD n F) x +
      (4 : ℝ) • ∑ x ∈ pairs n, quot F x - ((n : ℝ) - 1) • sumD n F := by
    rw [map_sum, sum_congr rfl fun x hx => sumD_pairOp hF hF' (mem_filter.1 hx).2.ne,
      sum_sub_distrib, sum_add_distrib, sum_pairs_add fun o => pderiv o F, ← sumD_apply,
      ← mul_sum, e4]
  rw [csOp, csOp, map_add, map_sum, sum_congr rfl fun o _ => h1 o, sum_add_distrib,
    sum_add_distrib, ← smul_sum, ← sumD_apply, Derivation.map_smul, h2]
  module

/-- **The operator `Δ` in `n` variables**, at `s = n D`. -/
theorem toVars_lowOp (hD : 0 < D) (r : ℝ) (n : ℕ) (f : SymF) :
    toVars n (lowOp D r (n * D) f) = ∑ o, X o * pderiv o (pderiv o (toVars n f)) +
      ((r - n + 1) * D) • ∑ o, pderiv o (toVars n f) +
        (2 * D) • ∑ x ∈ pairs n, quot (toVars n f) x := by
  have hα : 0 < 1 / D := one_div_pos.2 hD
  set F := toVars n f with hF0
  have hF : F.IsSymmetric := isSymmetric_toVars n f
  have hF1 : sumD n F = toVars n (derU f + (n : ℝ) • pderiv 0 f) := by
    rw [sumD_toVars, map_add, map_smul]
  have hF' : (sumD n F).IsSymmetric := by rw [hF1]; exact isSymmetric_toVars n _
  have hL : ∀ g, toVars n (lap (1 / D) g) = (1 / (2 * D)) • csOp D (toVars n g) -
      ((n + 1 / D - 1) / 2) • sumE n (toVars n g) := fun g => by
    have h1 := toVars_lap (n := n) hα g
    rw [one_div_one_div] at h1
    have h2 : toVars n (lap (1 / D) g) =
        (D / 2) • ((2 * (1 / D)) • toVars n (lap (1 / D) g)) := by
      rw [smul_smul]
      have : D / 2 * (2 * (1 / D)) = 1 := by field_simp
      rw [this, one_smul]
    rw [h2, h1, smul_sub, smul_smul, smul_smul]
    congr 2 <;> field_simp
  -- `[∑ ∂_i, ∑ x_i ∂_i] = ∑ ∂_i`
  have hE : sumD n (sumE n F) = sumE n (sumD n F) + sumD n F := by
    rw [sumE_apply, sumE_apply, map_sum, sum_congr rfl fun o _ => sumD_eul o F, sum_add_distrib,
      ← sumD_apply, add_comm]
  have hU : ∀ g, toVars n (derU g) = sumD n (toVars n g) - (n : ℝ) • toVars n (pderiv 0 g) :=
    fun g => by rw [sumD_toVars]; abel
  have h1 : toVars n (derU (lap (1 / D) f)) = sumD n (toVars n (lap (1 / D) f)) -
      (n : ℝ) • toVars n (pderiv 0 (lap (1 / D) f)) := hU _
  have h2 : toVars n (lap (1 / D) (derU f)) =
      ((1 / (2 * D)) • csOp D (sumD n F) - ((n + 1 / D - 1) / 2) • sumE n (sumD n F)) -
        (n : ℝ) • toVars n (lap (1 / D) (pderiv 0 f)) := by
    have h3 := hL (derU f + (n : ℝ) • pderiv 0 f)
    rw [← hF1, map_add, map_smul, map_add, map_smul] at h3
    rw [← h3]; abel
  have h3 : toVars n (derU f) = toVars n (pderiv 0 (lap (1 / D) f)) -
      toVars n (lap (1 / D) (pderiv 0 f)) := by
    rw [← map_sub]
    exact congrArg (toVars n) (LinearMap.congr_fun (derU_eq hα) f)
  have h4 : toVars n (lowOp D r (n * D) f) = (r * (n * D)) • toVars n (pderiv 0 f) +
      (r * D + n * D) • toVars n (derU f) +
        D • (toVars n (derU (lap (1 / D) f)) - toVars n (lap (1 / D) (derU f))) := by
    simp only [← map_sub, ← map_smul (toVars n), ← map_add (toVars n)]
    rfl
  have h5 := sumD_csOp (D := D) hF hF'
  have h6 := hU f
  rw [← hF0] at h6
  rw [hL, ← hF0, map_sub, Derivation.map_smul, Derivation.map_smul, hE] at h1
  rw [← sumD_apply]
  have h7 : sumD n (csOp D F) = csOp D (sumD n F) + ((2 : ℝ) • ∑ o, X o * pderiv o (pderiv o F) +
      sumD n F + (4 * D) • ∑ x ∈ pairs n, quot F x - (D * (n - 1)) • sumD n F) := by
    rw [← h5]; abel
  have h8 : toVars n (pderiv 0 (lap (1 / D) f)) = toVars n (derU f) +
      toVars n (lap (1 / D) (pderiv 0 f)) := by rw [h3]; abel
  rw [h4, h1, h2, h8, h7, h6]
  match_scalars <;> field_simp <;> ring

end JackFunctions
