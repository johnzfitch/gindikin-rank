/-
"The Barnes--Gindikin Symbol at Fractional Rank", Proposition 6.4: a root of the `b`-function from
the form of a polynomial near a point.

If `f` is a function `t` without zeros times a nondegenerate quadratic form `q` in `2e` of the
coordinates, then `-e` is a root of `b_f`. For the proof let `I_n` be the ideal of the polynomials
`p` with `p(∂) q^n = 0`, where `p` is written in the coordinates of `q` and `t` and the other
coordinates are coefficients. The functions `p f^{-e-n}`, `p ∈ I_n`, form a module over the
differential operators. It contains `f^{-e+1}` but not `f^{-e}`.
-/
import GindikinRank.BernsteinRoots
import Mathlib.Algebra.CharP.Algebra

namespace GindikinRank

open Polynomial (C X)
open scoped Polynomial

/-! ### Derivations of the coefficients -/

section Local

variable {κ A : Type*} [CommRing A] [Algebra ℂ A]

/-- A derivation of the coefficients, applied to polynomials. -/
noncomputable def coeffDer (d : Derivation ℂ A A) :
    Derivation ℂ (MvPolynomial κ A) (MvPolynomial κ A) :=
  Derivation.mk'
    { toFun := AddMonoidAlgebra.map (d : A →+ A)
      map_add' := fun p q => by
        ext a; simp [AddMonoidAlgebra.coeff_map]
      map_smul' := fun c p => by
        ext a; simp [AddMonoidAlgebra.coeff_map] }
    fun p q => by
      classical
      refine MvPolynomial.ext _ _ fun a => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, MvPolynomial.coeff_mul, AddMonoidAlgebra.coeff_map,
        Finsupp.mapRange_apply, AddMonoidHom.coe_ofClass, map_sum, Derivation.leibniz,
        Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_equiv (Equiv.prodComm _ _) (fun x => by simp [add_comm]) fun x _ => rfl

lemma coeff_coeffDer (d : Derivation ℂ A A) (p : MvPolynomial κ A) (a : κ →₀ ℕ) :
    (coeffDer d p).coeff a = d (p.coeff a) := rfl

lemma coeffDer_C (d : Derivation ℂ A A) (c : A) :
    coeffDer d (MvPolynomial.C c : MvPolynomial κ A) = MvPolynomial.C (d c) := by
  classical
  refine MvPolynomial.ext _ _ fun a => ?_
  rw [coeff_coeffDer, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

lemma coeffDer_map (d : Derivation ℂ A A) (q : MvPolynomial κ ℂ) :
    coeffDer d (MvPolynomial.map (algebraMap ℂ A) q) = 0 := by
  refine MvPolynomial.ext _ _ fun a => ?_
  rw [coeff_coeffDer, MvPolynomial.coeff_map, Derivation.map_algebraMap]
  rfl

lemma coeffDer_X (d : Derivation ℂ A A) (k : κ) :
    coeffDer d (MvPolynomial.X k : MvPolynomial κ A) = 0 := by
  rw [← MvPolynomial.map_X (algebraMap ℂ A), coeffDer_map]

/-- `⟨d p, q⟩ = d ⟨p, q⟩` if `q` has coefficients in `ℂ`. -/
lemma apolar_coeffDer (d : Derivation ℂ A A) (q : MvPolynomial κ ℂ) (p : MvPolynomial κ A) :
    apolar (MvPolynomial.map (algebraMap ℂ A) q) (coeffDer d p) =
      d (apolar (MvPolynomial.map (algebraMap ℂ A) q) p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial a c =>
    have h1 : coeffDer d (MvPolynomial.monomial a c) = MvPolynomial.monomial a (d c) := by
      refine MvPolynomial.ext _ _ fun b => ?_
      rw [coeff_coeffDer, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      split_ifs <;> simp
    rw [h1, apolar_monomial, apolar_monomial, MvPolynomial.coeff_map]
    have h2 : (expFactorial a : A) * algebraMap ℂ A (q.coeff a) =
        algebraMap ℂ A (expFactorial a * q.coeff a) := by rw [map_mul, map_natCast]
    rw [h2, mul_comm c, ← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def, mul_comm]

end Local

/-! ### Quadratic forms that are their own dual -/

/-- A quadratic form `q` with the derivatives `∂_k q = ε_k x_{k*}`, for an involution `k ↦ k*` and
signs `ε`. -/
structure IsDualQuadric {κ : Type*} [Fintype κ] (q : MvPolynomial κ ℂ) (τ : κ → κ) (ε : κ → ℤ) :
    Prop where
  pderiv_eq : ∀ k, MvPolynomial.pderiv k q = ε k • MvPolynomial.X (τ k)
  invol : ∀ k, τ (τ k) = k
  sign : ∀ k, ε k * ε (τ k) = 1
  euler : ∑ k, MvPolynomial.X k * MvPolynomial.pderiv k q = 2 * q

namespace IsDualQuadric

variable {κ A : Type*} [Fintype κ] [CommRing A] [Algebra ℂ A] {q : MvPolynomial κ ℂ} {τ : κ → κ}
  {ε : κ → ℤ} (hq : IsDualQuadric q τ ε)

local notation "ιA" => MvPolynomial.map (algebraMap ℂ A)

include hq

/-- `⟨p ∂_k q, q^{n+1}⟩ = (n + 1) ⟨p, x_k q^n⟩`. -/
lemma apolar_mul_pderiv (p : MvPolynomial κ A) (k : κ) (n : ℕ) :
    apolar (ιA q ^ (n + 1)) (p * MvPolynomial.pderiv k (ιA q)) =
      (n + 1 : ℕ) * apolar (MvPolynomial.X k * ιA q ^ n) p := by
  have h1 : ∀ k, MvPolynomial.pderiv k (ιA q) = ((ε k : ℤ) : MvPolynomial κ A) *
      MvPolynomial.X (τ k) := fun k => by
    rw [MvPolynomial.pderiv_map, hq.pderiv_eq, zsmul_eq_mul, map_mul, map_intCast,
      MvPolynomial.map_X]
  have h2 : p * MvPolynomial.pderiv k (ιA q) = (ε k : A) • (MvPolynomial.X (τ k) * p) := by
    rw [h1, MvPolynomial.smul_eq_C_mul, map_intCast]; ring
  have h3 : MvPolynomial.pderiv (τ k) (ιA q ^ (n + 1)) =
      MvPolynomial.C ((n + 1 : ℕ) * (ε (τ k)) : A) * (MvPolynomial.X k * ιA q ^ n) := by
    rw [MvPolynomial.pderiv_pow, Nat.add_sub_cancel, h1, hq.invol, map_mul, map_natCast,
      map_intCast]
    ring
  have h4 : (ε k : A) * ε (τ k) = 1 := by rw [← Int.cast_mul, hq.sign, Int.cast_one]
  rw [h2, map_smul, apolar_X_mul, h3, apolar_C_mul, smul_eq_mul]
  linear_combination ((n + 1 : ℕ) : A) * apolar (MvPolynomial.X k * ιA q ^ n) p * h4

/-- `⟨p q, q^{n+1}⟩ = (n + 1)(n + e) ⟨p, q^n⟩` in `2e` variables. -/
lemma apolar_mul_self {e : ℕ} (he : Fintype.card κ = 2 * e) (p : MvPolynomial κ A) (n : ℕ) :
    apolar (ιA q ^ (n + 1)) (p * ιA q) = ((n + 1) * (n + e) : ℕ) * apolar (ιA q ^ n) p := by
  have hE : ∑ k, MvPolynomial.X k * MvPolynomial.pderiv k (ιA q) = 2 * ιA q := by
    have := congrArg ιA hq.euler
    rw [map_sum, map_mul, map_ofNat] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by
      rw [MvPolynomial.pderiv_map, map_mul, MvPolynomial.map_X]
  have h1 : ∑ k, MvPolynomial.X k * p * MvPolynomial.pderiv k (ιA q) = (2 : A) • (p * ιA q) := by
    rw [MvPolynomial.smul_eq_C_mul, map_ofNat, mul_left_comm, ← hE, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∀ k, apolar (ιA q ^ (n + 1)) (MvPolynomial.X k * p * MvPolynomial.pderiv k (ιA q)) =
      (n + 1 : ℕ) * apolar (MvPolynomial.pderiv k (MvPolynomial.X k * ιA q ^ n)) p := fun k => by
    rw [hq.apolar_mul_pderiv, apolar_X_mul]
  have h3 : ∑ k, MvPolynomial.pderiv k (MvPolynomial.X k * ιA q ^ n) =
      MvPolynomial.C ((2 * e + 2 * n : ℕ) : A) * ιA q ^ n := by
    have h4 : ∀ k, MvPolynomial.pderiv k (MvPolynomial.X k * ιA q ^ n) = ιA q ^ n +
        (n : MvPolynomial κ A) * ιA q ^ (n - 1) *
          (MvPolynomial.X k * MvPolynomial.pderiv k (ιA q)) := fun k => by
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_pow]; ring
    have h5 : (n : MvPolynomial κ A) * ιA q ^ (n - 1) * ιA q = n * ιA q ^ n := by
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel]; ring
    simp only [h4]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hE, Finset.sum_const, Finset.card_univ, he,
      nsmul_eq_mul, map_natCast]
    push_cast
    linear_combination 2 * h5
  have h6 : ∀ s : Finset κ, ∑ k ∈ s, apolar (MvPolynomial.pderiv k (MvPolynomial.X k *
      ιA q ^ n)) p = apolar (∑ k ∈ s, MvPolynomial.pderiv k (MvPolynomial.X k * ιA q ^ n)) p :=
    fun s => by
      classical
      induction s using Finset.induction_on with
      | empty =>
        have := apolar_C_mul (0 : A) 0 p
        simp only [map_zero, zero_mul] at this
        simp [this]
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, apolar_add, ih]
  have h7 : (2 : A) * apolar (ιA q ^ (n + 1)) (p * ιA q) =
      2 * (((n + 1) * (n + e) : ℕ) * apolar (ιA q ^ n) p) := by
    rw [← smul_eq_mul, ← map_smul, ← h1, map_sum]
    simp only [h2]
    rw [← Finset.mul_sum, h6, h3, apolar_C_mul]
    push_cast; ring
  have h8 : IsUnit (2 : A) := by
    have := (IsUnit.mk0 (2 : ℂ) two_ne_zero).map (algebraMap ℂ A)
    rwa [map_ofNat] at this
  exact h8.mul_left_cancel h7

end IsDualQuadric

variable {κ A : Type*} [Fintype κ] [CommRing A] [Algebra ℂ A] {q : MvPolynomial κ ℂ} {τ : κ → κ}
  {ε : κ → ℤ}

local notation "ιA" => MvPolynomial.map (algebraMap ℂ A)

/-- Let the polynomial `f` become `t q`, with a quadratic form `q` in `2e` variables over `ℂ` that
is its own dual, under a substitution `ψ` of polynomials in these variables with coefficients in a
domain `A`. Let `t ∂_i` correspond under `ψ` to a derivation of the coefficients plus a combination
of the partial derivatives. Then `-e` is a root of every element of the Bernstein ideal of `f`. -/
theorem IsDualQuadric.eval_neg (hq : IsDualQuadric q τ ε) [IsDomain A] {ι : Type*}
    {f : MvPolynomial ι ℂ} (ψ : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial κ A) {t : A} (ht : t ≠ 0)
    (hψ : ψ f = MvPolynomial.C t * MvPolynomial.map (algebraMap ℂ A) q) {e : ℕ}
    (he : Fintype.card κ = 2 * e) (he0 : 0 < e)
    (hδ : ∀ i, ∃ (d : Derivation ℂ A A) (c : κ → MvPolynomial κ A), ∀ k,
      MvPolynomial.C t * ψ (MvPolynomial.pderiv i (MvPolynomial.X k)) =
        coeffDer d (ψ (MvPolynomial.X k)) +
          ∑ l, c l * MvPolynomial.pderiv l (ψ (MvPolynomial.X k)))
    {b : ℂ[X]} (hb : b ∈ bernsteinIdeal f) : b.eval (-(e : ℂ)) = 0 := by
  have := FaithfulSMul.algebraMap_injective ℂ A
  have : CharZero A := charZero_of_injective_algebraMap this
  have key := fun (p : MvPolynomial κ A) n => hq.apolar_mul_self he p n
  have q0 : MvPolynomial.constantCoeff (ιA q) = 0 := by
    have h1 := congrArg (MvPolynomial.constantCoeff (R := ℂ)) hq.euler
    rw [map_sum, map_mul, map_ofNat] at h1
    have h2 : MvPolynomial.constantCoeff q = 0 := by simpa using h1
    rw [MvPolynomial.constantCoeff_map, h2, map_zero]
  refine eval_eq_zero_of_ideals (fun n =>
    { carrier := {p | ∀ r, apolar (ιA q ^ n) (r * ψ p) = 0}
      add_mem' := fun ha hb r => by rw [map_add, mul_add, map_add, ha r, hb r, add_zero]
      zero_mem' := fun r => by rw [map_zero, mul_zero, map_zero]
      smul_mem' := fun p' p hp r => by
        rw [smul_eq_mul, map_mul ψ, ← mul_assoc]; exact hp _ })
    (fun n p hp r => ?_) (fun n i p hp r => ?_) (fun r => ?_) (fun n h => ?_) hb
  · rw [map_mul ψ, hψ, ← mul_assoc, ← mul_assoc, key, mul_right_comm, hp, mul_zero]
  · obtain ⟨d, c, h1⟩ := hδ i
    -- the correspondence for all polynomials
    have h2 : ∀ p, MvPolynomial.C t * ψ (MvPolynomial.pderiv i p) =
        coeffDer d (ψ p) + ∑ l, c l * MvPolynomial.pderiv l (ψ p) := fun p => by
      induction p using MvPolynomial.induction_on with
      | C a =>
        have h3 : ψ (MvPolynomial.C a) = MvPolynomial.C (algebraMap ℂ A a) := by
          rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
        rw [h3, MvPolynomial.pderiv_C, coeffDer_C]
        simp
      | add p p' hp hp' =>
        simp only [map_add, mul_add, hp, hp', Finset.sum_add_distrib]
        ring
      | mul_X p k hp =>
        have h3 : ∀ l, c l * MvPolynomial.pderiv l (ψ (p * MvPolynomial.X k)) =
            ψ (MvPolynomial.X k) * (c l * MvPolynomial.pderiv l (ψ p)) +
              ψ p * (c l * MvPolynomial.pderiv l (ψ (MvPolynomial.X k))) := fun l => by
          rw [map_mul, MvPolynomial.pderiv_mul]; ring
        simp only [h3]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, MvPolynomial.pderiv_mul,
          map_add, map_mul, map_mul, map_mul ψ p, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        linear_combination ψ (MvPolynomial.X k) * hp + ψ p * h1 k
    set P := ψ p with hP
    set Q := ιA q with hQ
    -- the two kinds of derivations
    have hc : ∀ r, apolar (Q ^ (n + 1)) (r * (MvPolynomial.C t * Q * coeffDer d P)) = 0 :=
      fun r => by
        have h3 : r * (MvPolynomial.C t * Q * coeffDer d P) = t • (r * coeffDer d P * Q) := by
          rw [MvPolynomial.smul_eq_C_mul]; ring
        have h4 := apolar_coeffDer d (q ^ n) (r * P)
        rw [map_pow, ← hQ, hp, map_zero, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
          mul_comm P, hp, add_zero] at h4
        rw [h3, map_smul, key, h4, mul_zero, smul_zero]
    have hq' : ∀ l r, apolar (Q ^ (n + 1)) (r * (MvPolynomial.C t * Q * MvPolynomial.pderiv l P -
        MvPolynomial.C ((e + n : ℕ) : A) * (P * (MvPolynomial.C t * MvPolynomial.pderiv l Q)))) =
          0 := fun l r => by
      have h3 : r * (MvPolynomial.C t * Q * MvPolynomial.pderiv l P -
          MvPolynomial.C ((e + n : ℕ) : A) * (P * (MvPolynomial.C t * MvPolynomial.pderiv l Q))) =
          t • (r * MvPolynomial.pderiv l P * Q) -
            (t * (e + n : ℕ)) • (r * P * MvPolynomial.pderiv l Q) := by
        rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul]; ring
      have h4 := apolar_pderiv l (Q ^ n) (r * P)
      rw [MvPolynomial.pderiv_mul, map_add, hp, zero_add] at h4
      rw [h3, map_sub, map_smul, map_smul, key, hq.apolar_mul_pderiv, ← h4, smul_eq_mul,
        smul_eq_mul]
      push_cast; ring
    have hP0 : ∀ r, apolar (Q ^ (n + 1)) (r * (P * Q)) = 0 := fun r => by
      rw [← mul_assoc, key, hp, mul_zero]
    -- the claim holds after multiplication with `t`
    have h5 : MvPolynomial.C t * (r * ψ (f * MvPolynomial.pderiv i p +
        MvPolynomial.C (-(e : ℂ) - n) * (p * MvPolynomial.pderiv i f))) =
        r * (MvPolynomial.C t * Q * coeffDer d P) -
          r * MvPolynomial.C (((e + n : ℕ) : A) * d t) * (P * Q) +
          ∑ l, r * c l * (MvPolynomial.C t * Q * MvPolynomial.pderiv l P -
            MvPolynomial.C ((e + n : ℕ) : A) *
              (P * (MvPolynomial.C t * MvPolynomial.pderiv l Q))) := by
      have h6 : ψ (MvPolynomial.C (-(e : ℂ) - n)) = -MvPolynomial.C ((e + n : ℕ) : A) := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, map_sub, map_neg, map_natCast,
          map_natCast, map_natCast]
        push_cast; ring
      have h7 := h2 f
      rw [hψ, Derivation.leibniz, coeffDer_map, smul_zero, zero_add, smul_eq_mul, coeffDer_C] at h7
      have h8 : ∀ l, c l * MvPolynomial.pderiv l (MvPolynomial.C t * Q) =
          c l * (MvPolynomial.C t * MvPolynomial.pderiv l Q) := fun l => by
        rw [MvPolynomial.pderiv_C_mul]
      simp only [h8] at h7
      have h9 : ∑ l, r * c l * (MvPolynomial.C t * Q * MvPolynomial.pderiv l P -
            MvPolynomial.C ((e + n : ℕ) : A) *
              (P * (MvPolynomial.C t * MvPolynomial.pderiv l Q))) =
          r * (MvPolynomial.C t * Q) * ∑ l, c l * MvPolynomial.pderiv l P -
            r * MvPolynomial.C ((e + n : ℕ) : A) * P *
              ∑ l, c l * (MvPolynomial.C t * MvPolynomial.pderiv l Q) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [h9, map_add, map_mul, map_mul, map_mul, h6, hψ, ← hP, map_mul MvPolynomial.C]
      linear_combination r * (MvPolynomial.C t * Q) * h2 p -
        r * MvPolynomial.C ((e + n : ℕ) : A) * P * h7
    have h6 : t * apolar (Q ^ (n + 1)) (r * ψ (f * MvPolynomial.pderiv i p +
        MvPolynomial.C (-(e : ℂ) - n) * (p * MvPolynomial.pderiv i f))) = 0 := by
      rw [← smul_eq_mul, ← map_smul, MvPolynomial.smul_eq_C_mul, h5, map_add, map_sub, hc, hP0,
        map_sum, Finset.sum_eq_zero fun l _ => hq' l _, sub_zero, add_zero]
    exact (mul_eq_zero.1 h6).resolve_left ht
  · rw [pow_zero, apolar_one, ← MvPolynomial.constantCoeff_eq, map_mul, hψ, map_mul, q0, mul_zero,
      mul_zero]
  · have h1 : ∀ n, apolar (ιA q ^ n) (ιA q ^ n) ≠ 0 := fun n => by
      induction n with
      | zero => simp [apolar_one]
      | succ n ih =>
        nth_rw 2 [pow_succ]
        rw [key]
        exact mul_ne_zero (Nat.cast_ne_zero.2 (by positivity)) ih
    have h2 := h 1
    rw [map_pow, hψ, one_mul, mul_pow, ← map_pow MvPolynomial.C, ← MvPolynomial.smul_eq_C_mul,
      map_smul, smul_eq_mul] at h2
    exact mul_ne_zero (pow_ne_zero n ht) (h1 n) h2

end GindikinRank
