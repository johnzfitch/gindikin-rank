/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3: the Lax operator on `Λ[w]`.

The paper cites Kerov and Borodin and Olshanski for the harmonicity theorem. The library proves it
with one operator, the Lax operator of Nazarov and Sklyanin (*Integrable hierarchy of the quantum
Benjamin--Ono equation*, SIGMA 9 (2013)), on `Λ[w]`:
`L (w^k f) = ∑_{l ≥ 1} w^{k+l} p_l^⊥ f + ∑_{l=1}^k w^{k-l} p_l f + (α - 1) k w^k f`,
with `p_l^⊥ = α l ∂/∂p_l`. This file proves the algebraic facts that are used later: `L` is
symmetric, `[L, p_j] = α j w^j`, `L w = w (L + α - 1) + ι` with `ι (w^k f) = p_{k+1} f`, and there
is a second symmetric operator that commutes with `L` (`lapW`). Its restriction to `Λ`, `lap`, is
the Laplace--Beltrami operator of Jack's theory.
-/
import JackFunctions.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

namespace JackFunctions

open Finset MvPolynomial

variable {α : ℝ}

/-! ### Band operators -/

/-- `f ↦ ∑_{l ≥ 1} w^l p_l^⊥ f`, with `p_l^⊥ = α l ∂/∂p_l`. It is a derivation, so the sum needs no
bound. -/
noncomputable def lUp (α : ℝ) : Derivation ℝ SymF (Polynomial SymF) :=
  mkDerivation ℝ fun k => Polynomial.monomial (k + 1) (C (α * (k + 1)))

lemma coeff_lUp_zero (α : ℝ) (f : SymF) : (lUp α f).coeff 0 = 0 := by
  have h : (Polynomial.lcoeff SymF 0).compDer (lUp α) = 0 := derivation_ext fun i => by
    simp [lUp, Polynomial.coeff_monomial]
  exact DFunLike.congr_fun h f

lemma coeff_lUp_succ (α : ℝ) (l : ℕ) (f : SymF) :
    (lUp α f).coeff (l + 1) = (α * (l + 1)) • pderiv l f := by
  have h : (Polynomial.lcoeff SymF (l + 1)).compDer (lUp α) = (α * (l + 1)) • pderiv l :=
    derivation_ext fun i => by
      by_cases hi : i = l
      · subst hi; simp [lUp, smul_eq_C_mul]
      · simp [lUp, Polynomial.coeff_monomial, hi, pderiv_X_of_ne hi]
  exact DFunLike.congr_fun h f

/-- The operator
`w^k f ↦ u_k ∑_{l ≥ 1} w^{k+l} p_l^⊥ f + ∑_{l < k} u_l w^l p_{k-l} f + w^k T_k f`. -/
noncomputable def band (α : ℝ) (T : ℕ → SymF →ₗ[ℝ] SymF) (u : ℕ → ℝ) :
    Polynomial SymF →ₗ[ℝ] Polynomial SymF :=
  Polynomial.lsum fun k =>
    u k • (LinearMap.mulLeft ℝ (Polynomial.X ^ k)).comp (lUp α : SymF →ₗ[ℝ] Polynomial SymF) +
    ∑ l ∈ range k, u l • ((Polynomial.monomial l).restrictScalars ℝ).comp
      (LinearMap.mulLeft ℝ (X (k - l - 1))) +
    ((Polynomial.monomial k).restrictScalars ℝ).comp (T k)

lemma band_monomial (T : ℕ → SymF →ₗ[ℝ] SymF) (u : ℕ → ℝ) (k : ℕ) (f : SymF) :
    band α T u (Polynomial.monomial k f) = u k • (Polynomial.X ^ k * lUp α f) +
      ∑ l ∈ range k, u l • Polynomial.monomial l (X (k - l - 1) * f) +
      Polynomial.monomial k (T k f) := by
  rw [band, Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp)]
  simp [LinearMap.sum_apply]

lemma coeff_band_lt (T : ℕ → SymF →ₗ[ℝ] SymF) (u : ℕ → ℝ) (k d : ℕ) (f : SymF) :
    (band α T u (Polynomial.monomial (k + d + 1) f)).coeff k = u k • (X d * f) := by
  rw [band_monomial, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_smul,
    Polynomial.coeff_X_pow_mul', ite_eq_right (by omega), Polynomial.finsetSum_coeff,
    sum_eq_single_of_mem k (mem_range.2 (by omega)) fun l _ hl => by
      rw [Polynomial.coeff_smul, Polynomial.coeff_monomial, ite_eq_right hl, smul_zero],
    Polynomial.coeff_smul, Polynomial.coeff_monomial_same, Polynomial.coeff_monomial,
    ite_eq_right (by omega), show k + d + 1 - k - 1 = d by omega]
  simp

lemma coeff_band_gt (T : ℕ → SymF →ₗ[ℝ] SymF) (u : ℕ → ℝ) (k d : ℕ) (f : SymF) :
    (band α T u (Polynomial.monomial k f)).coeff (k + d + 1) =
      u k • (α * (d + 1)) • pderiv d f := by
  rw [band_monomial, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_smul,
    Polynomial.coeff_X_pow_mul', ite_eq_left (by omega), Polynomial.finsetSum_coeff,
    sum_eq_zero fun l hl => by
      have := mem_range.1 hl
      rw [Polynomial.coeff_smul, Polynomial.coeff_monomial, ite_eq_right (by omega), smul_zero],
    Polynomial.coeff_monomial, ite_eq_right (by omega), show k + d + 1 - k = d + 1 by omega,
    coeff_lUp_succ, add_zero, add_zero]

lemma coeff_band_self (T : ℕ → SymF →ₗ[ℝ] SymF) (u : ℕ → ℝ) (k : ℕ) (f : SymF) :
    (band α T u (Polynomial.monomial k f)).coeff k = T k f := by
  rw [band_monomial, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_smul,
    Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_lUp_zero,
    Polynomial.finsetSum_coeff, sum_eq_zero fun l hl => by
      have := mem_range.1 hl
      rw [Polynomial.coeff_smul, Polynomial.coeff_monomial, ite_eq_right (by omega), smul_zero],
    Polynomial.coeff_monomial_same, smul_zero, add_zero, zero_add]

/-- A band operator is symmetric if its diagonal entries are symmetric. -/
theorem band_symm {T : ℕ → SymF →ₗ[ℝ] SymF} (u : ℕ → ℝ)
    (hT : ∀ k f g, zForm α (T k f) g = zForm α f (T k g)) (F G : Polynomial SymF) :
    wForm α (band α T u F) G = wForm α F (band α T u G) := by
  refine wForm_symm_of_monomial (fun i f j g => ?_) F G
  rw [wForm_comm, wForm_monomial, wForm_monomial, zForm_comm]
  rcases lt_trichotomy i j with h | rfl | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h1 := zForm_X_mul α d g f
    simp only [coeff_band_lt, coeff_band_gt, map_smul, LinearMap.smul_apply] at h1 ⊢
    rw [zForm_comm _ f, h1, zForm_comm _ g]
  · rw [coeff_band_self, coeff_band_self, hT]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [coeff_band_lt, coeff_band_gt, map_smul, map_smul, LinearMap.smul_apply, zForm_X_mul]

/-! ### The Lax operator -/

/-- The Lax operator `L` of Nazarov and Sklyanin on `Λ[w]`, see `lax_monomial`. -/
noncomputable def lax (α : ℝ) : Polynomial SymF →ₗ[ℝ] Polynomial SymF :=
  band α (fun k => ((α - 1) * k) • LinearMap.id) fun _ => 1

/-- `L (w^k f) = ∑_{l ≥ 1} w^{k+l} p_l^⊥ f + ∑_{l < k} w^l p_{k-l} f + (α - 1) k w^k f`. -/
theorem lax_monomial (α : ℝ) (k : ℕ) (f : SymF) : lax α (Polynomial.monomial k f) =
    Polynomial.X ^ k * lUp α f + ∑ l ∈ range k, Polynomial.monomial l (X (k - l - 1) * f) +
      ((α - 1) * k) • Polynomial.monomial k f := by
  rw [lax, band_monomial]
  simp

lemma lax_C (α : ℝ) (f : SymF) : lax α (Polynomial.C f) = lUp α f := by
  rw [← Polynomial.monomial_zero_left, lax_monomial]; simp

/-- `L` is symmetric. -/
theorem lax_symm (α : ℝ) (F G : Polynomial SymF) :
    wForm α (lax α F) G = wForm α F (lax α G) :=
  band_symm _ (fun k f g => by simp) F G

lemma rsmul_eq (r : ℝ) (F : Polynomial SymF) : r • F = Polynomial.C (C r) * F := by
  rw [← Polynomial.smul_eq_C_mul, ← MvPolynomial.algebraMap_eq, algebraMap_smul]

lemma monomial_eq (k : ℕ) (f : SymF) :
    Polynomial.monomial k f = Polynomial.C f * Polynomial.X ^ k :=
  Polynomial.C_mul_X_pow_eq_monomial.symm

/-- `[L, p_{j+1}] = α (j + 1) w^{j+1}`. -/
theorem lax_X_mul (α : ℝ) (j : ℕ) (F : Polynomial SymF) :
    lax α (Polynomial.C (X j) * F) = Polynomial.C (X j) * lax α F +
      (α * (j + 1)) • (Polynomial.X ^ (j + 1) * F) := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => simp only [mul_add, map_add, hF, hG, smul_add]; abel
  | monomial k f =>
    rw [Polynomial.C_mul_monomial, lax_monomial, lax_monomial, Derivation.leibniz]
    simp only [lUp, mkDerivation_X, mul_add, mul_sum, Polynomial.smul_eq_C_mul, rsmul_eq,
      monomial_eq, map_mul]
    rw [sum_congr rfl fun l _ => show (Polynomial.C (X (k - l - 1)) *
      (Polynomial.C (X j) * Polynomial.C f) * Polynomial.X ^ l : Polynomial SymF) =
        Polynomial.C (X j) * (Polynomial.C (X (k - l - 1)) * Polynomial.C f * Polynomial.X ^ l) by
      ring]
    ring

/-- `ι (w^k f) = p_{k+1} f`. -/
noncomputable def iota : Polynomial SymF →ₗ[SymF] SymF :=
  Polynomial.lsum fun k => LinearMap.mulLeft SymF (X k)

@[simp] lemma iota_monomial (k : ℕ) (f : SymF) : iota (Polynomial.monomial k f) = X k * f := by
  rw [iota, Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp)]
  rfl

@[simp] lemma iota_C (f : SymF) : iota (Polynomial.C f) = X 0 * f := iota_monomial 0 f

@[simp] lemma iota_smul (r : ℝ) (F : Polynomial SymF) : iota (r • F) = r • iota F :=
  LinearMap.map_smul_of_tower iota r F

/-- `L (w F) = w (L + α - 1) F + ι F`. -/
theorem lax_w_mul (α : ℝ) (F : Polynomial SymF) : lax α (Polynomial.X * F) =
    Polynomial.X * lax α F + (α - 1) • (Polynomial.X * F) + Polynomial.C (iota F) := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => simp only [mul_add, map_add, hF, hG, smul_add]; abel
  | monomial k f =>
    rw [Polynomial.X_mul_monomial, lax_monomial, lax_monomial, sum_range_succ', iota_monomial]
    simp only [mul_add, mul_sum, rsmul_eq, monomial_eq, map_mul]
    rw [sum_congr rfl fun l _ => show (Polynomial.C (X (k + 1 - (l + 1) - 1)) * Polynomial.C f *
      Polynomial.X ^ (l + 1) : Polynomial SymF) = Polynomial.X *
        (Polynomial.C (X (k - l - 1)) * Polynomial.C f * Polynomial.X ^ l) by
      rw [Nat.add_sub_add_right]; ring]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, tsub_zero, Nat.add_sub_cancel]
    ring

lemma exists_eq_C_add (F : Polynomial SymF) :
    ∃ (g : SymF) (G : Polynomial SymF), F = Polynomial.C g + Polynomial.X * G :=
  ⟨F.coeff 0, F.divX, by rw [add_comm, mul_comm, Polynomial.divX_mul_X_add]⟩

lemma coeff_zero_lax_C (α : ℝ) (g : SymF) : (lax α (Polynomial.C g)).coeff 0 = 0 := by
  rw [lax_C, coeff_lUp_zero]

/-- `[w^0] L (w F) = ι F`. -/
lemma coeff_zero_lax_w_mul (α : ℝ) (F : Polynomial SymF) :
    (lax α (Polynomial.X * F)).coeff 0 = iota F := by
  rw [lax_w_mul]; simp

/-! ### Polynomials in `L` -/

lemma lax_aeval_symm (α : ℝ) (q : Polynomial ℝ) (F G : Polynomial SymF) :
    wForm α (Polynomial.aeval (lax α) q F) G = wForm α F (Polynomial.aeval (lax α) q G) := by
  induction q using Polynomial.induction_on' generalizing F G with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    simp only [Module.End.mul_apply, Module.algebraMap_end_apply, map_smul, LinearMap.smul_apply]
    congr 1
    induction n generalizing F G with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, ih, lax_symm, ← Module.End.mul_apply, ← pow_succ',
        pow_succ]

/-- The operator `f ↦ [w^0] q(L) (w^0 f)` on `Λ`. -/
noncomputable def ham (α : ℝ) (q : Polynomial ℝ) : SymF →ₗ[ℝ] SymF :=
  ((Polynomial.lcoeff SymF 0).restrictScalars ℝ).comp ((Polynomial.aeval (lax α) q).comp
    (Polynomial.CAlgHom (R := ℝ) (A := SymF)).toLinearMap)

lemma ham_apply (α : ℝ) (q : Polynomial ℝ) (f : SymF) :
    ham α q f = (Polynomial.aeval (lax α) q (Polynomial.C f)).coeff 0 := rfl

/-- The operators `[w^0] q(L) w^0` are symmetric. -/
theorem ham_symm (α : ℝ) (q : Polynomial ℝ) (f g : SymF) :
    zForm α (ham α q f) g = zForm α f (ham α q g) := by
  rw [ham_apply, ham_apply, ← wForm_C, ← lax_aeval_symm, wForm_comm, wForm_C, zForm_comm]

/-! ### The second operator -/

/-- The Laplace--Beltrami operator on `Λ`: `2α` times it is
`[w^0] L³ w^0 - (α - 1) [w^0] L² w^0`. -/
noncomputable def lap (α : ℝ) : SymF →ₗ[ℝ] SymF :=
  ham α (Polynomial.C (1 / (2 * α)) * (Polynomial.X ^ 3 - Polynomial.C (α - 1) * Polynomial.X ^ 2))

lemma lap_apply (α : ℝ) (f : SymF) : lap α f = (1 / (2 * α)) •
    ((lax α (lax α (lax α (Polynomial.C f)))).coeff 0 -
      (α - 1) • (lax α (lax α (Polynomial.C f))).coeff 0) := by
  rw [lap, ham_apply]
  simp only [pow_succ, pow_zero, one_mul, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
    Module.End.mul_apply, LinearMap.sub_apply, Module.algebraMap_end_apply, Polynomial.coeff_smul,
    Polynomial.coeff_sub]
  module

/-- The operator on `Λ[w]` that commutes with `L`. -/
noncomputable def lapW (α : ℝ) : Polynomial SymF →ₗ[ℝ] Polynomial SymF :=
  band α (fun k => lap α + ((α - 1) * (k * (k - 1) / 2)) • LinearMap.id) fun k => k

lemma lapW_monomial (α : ℝ) (k : ℕ) (f : SymF) : lapW α (Polynomial.monomial k f) =
    (k : ℝ) • (Polynomial.X ^ k * lUp α f) +
      ∑ l ∈ range k, (l : ℝ) • Polynomial.monomial l (X (k - l - 1) * f) +
      (Polynomial.monomial k (lap α f) +
        ((α - 1) * (k * (k - 1) / 2)) • Polynomial.monomial k f) := by
  rw [lapW, band_monomial]
  simp

lemma lapW_C (α : ℝ) (f : SymF) : lapW α (Polynomial.C f) = Polynomial.C (lap α f) := by
  rw [← Polynomial.monomial_zero_left, lapW_monomial]; simp

lemma lapW_symm (α : ℝ) (F G : Polynomial SymF) :
    wForm α (lapW α F) G = wForm α F (lapW α G) :=
  band_symm _ (fun k f g => by simp [lap, ham_symm]) F G

/-- `lapW (w F) = w (lapW + L) F`. -/
lemma lapW_w_mul (α : ℝ) (F : Polynomial SymF) :
    lapW α (Polynomial.X * F) = Polynomial.X * (lapW α F + lax α F) := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => simp only [mul_add, map_add, hF, hG]; abel
  | monomial k f =>
    rw [Polynomial.X_mul_monomial, lapW_monomial, lapW_monomial, lax_monomial, sum_range_succ']
    simp only [mul_add, mul_sum, rsmul_eq, monomial_eq, map_mul]
    rw [sum_congr rfl fun l _ => show (Polynomial.C (C (((l + 1 : ℕ) : ℝ))) *
      (Polynomial.C (X (k + 1 - (l + 1) - 1)) * Polynomial.C f * Polynomial.X ^ (l + 1)) :
        Polynomial SymF) = Polynomial.X * (Polynomial.C (C (l : ℝ)) *
          (Polynomial.C (X (k - l - 1)) * Polynomial.C f * Polynomial.X ^ l)) + Polynomial.X *
            (Polynomial.C (X (k - l - 1)) * Polynomial.C f * Polynomial.X ^ l) by
      rw [Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one, map_add, map_add, map_one, map_one]
      ring, sum_add_distrib]
    have h1 : (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2) = k * (k - 1) / 2 + k := by
      push_cast; ring
    rw [h1]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, Nat.cast_zero, map_zero]
    ring

lemma sum_mul_reflect (k : ℕ) : (∑ l ∈ range k, (l : ℝ) • (X l * X (k - l - 1) : SymF)) =
    (((k : ℝ) - 1) / 2) • ∑ l ∈ range k, (X l * X (k - l - 1) : SymF) := by
  have h1 : (∑ l ∈ range k, (l : ℝ) • (X l * X (k - l - 1) : SymF)) =
      ∑ l ∈ range k, ((k : ℝ) - 1 - l) • (X l * X (k - l - 1) : SymF) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun l hl => ?_
    have h2 := mem_range.1 hl
    rw [show k - (k - 1 - l) - 1 = l by omega, show k - l - 1 = k - 1 - l by omega, mul_comm,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have h3 : (2 : ℝ) • (∑ l ∈ range k, (l : ℝ) • (X l * X (k - l - 1) : SymF)) =
      ((k : ℝ) - 1) • ∑ l ∈ range k, (X l * X (k - l - 1) : SymF) := by
    rw [two_smul]
    nth_rw 2 [h1]
    rw [← sum_add_distrib, smul_sum]
    exact sum_congr rfl fun l _ => by module
  rw [div_eq_inv_mul, mul_smul, ← h3, smul_smul]
  norm_num

/-- The commutator of `lap` with `p_{k+1}`. -/
lemma lap_X_mul (hα : α ≠ 0) (k : ℕ) (f : SymF) : lap α (X k * f) = X k * lap α f +
    (((k : ℝ) + 1) / 2) • (iota (Polynomial.X ^ k * lUp α f) +
      iota (lax α (Polynomial.monomial k f))) := by
  set g : Polynomial SymF := Polynomial.C f with hg
  set P : Polynomial SymF := Polynomial.C (X k) with hP
  set γ : ℝ := α * (k + 1) with hγ
  have e0 : Polynomial.C (X k * f) = P * g := map_mul _ _ _
  have e1 : ∀ G, lax α (P * G) = P * lax α G + γ • (Polynomial.X ^ (k + 1) * G) :=
    fun G => lax_X_mul α k G
  have e2 : ∀ G : Polynomial SymF, (Polynomial.X ^ (k + 1) * G).coeff 0 = 0 := fun G => by
    rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero]
  have e3 : ∀ G : Polynomial SymF, (lax α (Polynomial.X ^ (k + 1) * G)).coeff 0 =
      iota (Polynomial.X ^ k * G) := fun G => by
    rw [pow_succ', mul_assoc, coeff_zero_lax_w_mul]
  have e4 : (lax α (lax α (Polynomial.X ^ (k + 1) * g))).coeff 0 =
      iota (lax α (Polynomial.monomial k f)) + (α - 1) • (X k * f) := by
    rw [pow_succ', mul_assoc, show Polynomial.X ^ k * g = Polynomial.monomial k f by
      rw [monomial_eq, mul_comm], lax_w_mul, map_add, map_add, map_smul, Polynomial.coeff_add,
      Polynomial.coeff_add, Polynomial.coeff_smul, coeff_zero_lax_w_mul, coeff_zero_lax_w_mul,
      coeff_zero_lax_C, iota_monomial, add_zero]
  have e5 : iota (Polynomial.X ^ k * g) = X k * f := by
    rw [show Polynomial.X ^ k * g = Polynomial.monomial k f by rw [monomial_eq, mul_comm],
      iota_monomial]
  have h2 : (lax α (lax α (P * g))).coeff 0 =
      X k * (lax α (lax α g)).coeff 0 + γ • (X k * f) := by
    rw [e1, map_add, map_smul, e1, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_smul, Polynomial.coeff_smul, e2, e3, e5, hP, Polynomial.coeff_C_mul,
      smul_zero, add_zero]
  have h3 : (lax α (lax α (lax α (P * g)))).coeff 0 =
      X k * (lax α (lax α (lax α g))).coeff 0 + γ • (iota (Polynomial.X ^ k * lUp α f) +
        iota (lax α (Polynomial.monomial k f)) + (α - 1) • (X k * f)) := by
    rw [e1, map_add, map_smul, e1, map_add, map_add, map_smul, map_smul, e1]
    simp only [Polynomial.coeff_add, Polynomial.coeff_smul, e2, e3, e4, smul_zero, add_zero]
    rw [hP, Polynomial.coeff_C_mul, hg, lax_C]
    module
  rw [lap_apply, lap_apply, e0, h2, h3, ← hg, hγ, mul_smul_comm, mul_sub, mul_smul_comm]
  match_scalars <;> field_simp
  ring

/-- `lap (ι F) = ι ((lapW + L) F)`. -/
theorem lap_iota (hα : α ≠ 0) (F : Polynomial SymF) :
    lap α (iota F) = iota (lapW α F + lax α F) := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => simp only [map_add, hF, hG]; abel
  | monomial k f =>
    have h1 : ∀ u : ℕ → ℝ, iota (∑ l ∈ range k, u l • Polynomial.monomial l (X (k - l - 1) * f)) =
        (∑ l ∈ range k, u l • (X l * X (k - l - 1) : SymF)) * f := fun u => by
      rw [map_sum, sum_mul]
      exact sum_congr rfl fun l _ => by rw [iota_smul, iota_monomial, smul_mul_assoc, mul_assoc]
    have h2 := h1 fun _ => 1
    simp only [one_smul] at h2
    rw [iota_monomial, lap_X_mul hα, lax_monomial, lapW_monomial]
    simp only [map_add, iota_smul, iota_monomial, h1 fun l => (l : ℝ), h2, sum_mul_reflect,
      smul_mul_assoc]
    module

/-- `lapW` commutes with `L`. -/
theorem lapW_lax (hα : 0 < α) (F : Polynomial SymF) :
    lapW α (lax α F) = lax α (lapW α F) := by
  -- the statement on `w F` follows from the statement on `F`
  have h1 : ∀ F, lapW α (lax α F) = lax α (lapW α F) → lapW α (lax α (Polynomial.X * F)) =
      lax α (lapW α (Polynomial.X * F)) := fun F hF => by
    rw [lax_w_mul, lapW_w_mul, lax_w_mul, map_add, map_add, map_smul, lapW_w_mul, lapW_w_mul,
      lapW_C, lap_iota hα.ne', hF]
    simp only [mul_add, smul_add, map_add]
  -- on `w^0 f` it follows by taking adjoints
  have h2 : ∀ f : SymF, lapW α (lax α (Polynomial.C f)) = lax α (lapW α (Polynomial.C f)) := by
    refine fun f => sub_eq_zero.1 (wForm_self_eq_zero hα ?_)
    set G := lapW α (lax α (Polynomial.C f)) - lax α (lapW α (Polynomial.C f))
    have h3 : (lax α (lapW α G)).coeff 0 = (lapW α (lax α G)).coeff 0 := by
      obtain ⟨g, H, hG⟩ := exists_eq_C_add G
      have h4 : ∀ K, (lapW α K).coeff 0 = lap α (K.coeff 0) := fun K => by
        obtain ⟨k, H, rfl⟩ := exists_eq_C_add K
        rw [map_add, lapW_C, lapW_w_mul]; simp
      rw [h4, hG, map_add, map_add, map_add, lapW_C, lapW_w_mul, Polynomial.coeff_add,
        Polynomial.coeff_add, coeff_zero_lax_C, coeff_zero_lax_C, coeff_zero_lax_w_mul,
        coeff_zero_lax_w_mul, zero_add, zero_add, lap_iota hα.ne']
    rw [map_sub, ← lapW_symm, ← lax_symm, ← lax_symm, ← lapW_symm, wForm_comm, wForm_C, wForm_comm,
      wForm_C, h3, sub_self]
  induction F using Polynomial.induction_on' with
  | add F G hF hG => simp only [map_add, hF, hG]
  | monomial k f =>
    induction k with
    | zero => exact h2 f
    | succ k ih => rw [← Polynomial.X_mul_monomial]; exact h1 _ ih

/-- `lapW` commutes with the polynomials in `L`. -/
lemma lapW_aeval (hα : 0 < α) (q : Polynomial ℝ) (F : Polynomial SymF) :
    lapW α (Polynomial.aeval (lax α) q F) = Polynomial.aeval (lax α) q (lapW α F) := by
  have h1 : Commute (lapW α) (lax α) := LinearMap.ext fun F => lapW_lax hα F
  have h2 : Commute (lapW α) (Polynomial.aeval (lax α) q) := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add_right hq
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      exact Commute.mul_right (Algebra.commutes a (lapW α)).symm (h1.pow_right n)
  exact LinearMap.congr_fun h2 F

end JackFunctions
