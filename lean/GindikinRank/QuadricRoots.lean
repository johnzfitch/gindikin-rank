/-
"The Barnes--Gindikin Symbol at Fractional Rank", eq. (26): the `b`-function of a nondegenerate
quadratic form `q` in `m` variables is `(σ + 1)(σ + m/2)`, for every `m ≠ 2`. The determinant of the
simple Euclidean Jordan algebra of rank `2` and multiplicity `d` is such a form in `d + 2`
variables, so its `b`-function is `(σ + 1)(σ + 1 + d/2)`, as eq. (26) says for `N = 2`. The paper
cites eq. (26).

The file extends `LocalQuadric.lean` to quadratic forms with complex coefficients and to an odd
number of variables. The proof is the same: the functions `p q^{-m/2-n}` with `p(∂) q^n = 0` form a
module over the differential operators that contains `q^{-m/2+1}` but not `q^{-m/2}`. As there, this
gives the root `-m/2` also for a polynomial that is `t q` near a point, with a function `t` without
zeros. `eval_neg_of_local` is this statement for the substitution that is used for the cubic forms
of rank `3`.
-/
import GindikinRank.LocalQuadric
import GindikinRank.ShiftQuotient

namespace GindikinRank

open Polynomial (C X)
open scoped Polynomial

/-- A quadratic form `q` with the derivatives `∂_k q = w_k x_{k*}` for an involution `k ↦ k*`, where
`w_k = w_{k*}` and `w_k² = c` for all `k`. After a linear change of the variables every
nondegenerate quadratic form over `ℂ` is of this kind. -/
structure IsWeightedQuadric {κ : Type*} [Fintype κ] (q : MvPolynomial κ ℂ) (τ : κ → κ)
    (w : κ → ℂ) (c : ℂ) : Prop where
  pderiv_eq : ∀ k, MvPolynomial.pderiv k q = MvPolynomial.C (w k) * MvPolynomial.X (τ k)
  invol : ∀ k, τ (τ k) = k
  symm : ∀ k, w (τ k) = w k
  sq : ∀ k, w k ^ 2 = c
  euler : ∑ k, MvPolynomial.X k * MvPolynomial.pderiv k q = 2 * q

namespace IsWeightedQuadric

variable {κ A : Type*} [Fintype κ] [CommRing A] [Algebra ℂ A] {q : MvPolynomial κ ℂ} {τ : κ → κ}
  {w : κ → ℂ} {c : ℂ} (hq : IsWeightedQuadric q τ w c)

local notation "ιA" => MvPolynomial.map (algebraMap ℂ A)

include hq

lemma pderiv_map (k : κ) : MvPolynomial.pderiv k (ιA q) =
    MvPolynomial.C (algebraMap ℂ A (w k)) * MvPolynomial.X (τ k) := by
  rw [MvPolynomial.pderiv_map, hq.pderiv_eq, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]

/-- `⟨p ∂_k q, q^{n+1}⟩ = c (n + 1) ⟨p, x_k q^n⟩`. -/
lemma apolar_mul_pderiv (p : MvPolynomial κ A) (k : κ) (n : ℕ) :
    apolar (ιA q ^ (n + 1)) (p * MvPolynomial.pderiv k (ιA q)) =
      algebraMap ℂ A (c * (n + 1)) * apolar (MvPolynomial.X k * ιA q ^ n) p := by
  have h2 : p * MvPolynomial.pderiv k (ιA q) =
      algebraMap ℂ A (w k) • (MvPolynomial.X (τ k) * p) := by
    rw [hq.pderiv_map, MvPolynomial.smul_eq_C_mul]; ring
  have h3 : MvPolynomial.pderiv (τ k) (ιA q ^ (n + 1)) =
      MvPolynomial.C (algebraMap ℂ A ((n + 1) * w k)) * (MvPolynomial.X k * ιA q ^ n) := by
    rw [MvPolynomial.pderiv_pow, Nat.add_sub_cancel, hq.pderiv_map, hq.invol, hq.symm, map_mul,
      map_mul, map_add, map_one, map_natCast]
    simp only [map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
    ring
  rw [h2, map_smul, apolar_X_mul, h3, apolar_C_mul, smul_eq_mul, ← hq.sq k]
  simp only [map_mul, map_pow]
  ring

/-- `⟨p q, q^{n+1}⟩ = c (n + 1)(n + m/2) ⟨p, q^n⟩` in `m` variables. -/
lemma apolar_mul_self (p : MvPolynomial κ A) (n : ℕ) :
    apolar (ιA q ^ (n + 1)) (p * ιA q) =
      algebraMap ℂ A (c * (n + 1) * (n + Fintype.card κ / 2)) * apolar (ιA q ^ n) p := by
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
      algebraMap ℂ A (c * (n + 1)) *
        apolar (MvPolynomial.pderiv k (MvPolynomial.X k * ιA q ^ n)) p := fun k => by
    rw [hq.apolar_mul_pderiv, apolar_X_mul]
  have h3 : ∑ k, MvPolynomial.pderiv k (MvPolynomial.X k * ιA q ^ n) =
      MvPolynomial.C ((Fintype.card κ + 2 * n : ℕ) : A) * ιA q ^ n := by
    have h4 : ∀ k, MvPolynomial.pderiv k (MvPolynomial.X k * ιA q ^ n) = ιA q ^ n +
        (n : MvPolynomial κ A) * ιA q ^ (n - 1) *
          (MvPolynomial.X k * MvPolynomial.pderiv k (ιA q)) := fun k => by
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_pow]; ring
    have h5 : (n : MvPolynomial κ A) * ιA q ^ (n - 1) * ιA q = n * ιA q ^ n := by
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel]; ring
    simp only [h4]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hE, Finset.sum_const, Finset.card_univ,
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
  have h9 : (2 : A) * algebraMap ℂ A (c * (n + 1) * (n + Fintype.card κ / 2)) =
      algebraMap ℂ A (c * (n + 1)) * ((Fintype.card κ + 2 * n : ℕ) : A) := by
    rw [← map_ofNat (algebraMap ℂ A) 2, ← map_natCast (algebraMap ℂ A), ← map_mul, ← map_mul]
    congr 1
    push_cast; ring
  have h7 : (2 : A) * apolar (ιA q ^ (n + 1)) (p * ιA q) =
      2 * (algebraMap ℂ A (c * (n + 1) * (n + Fintype.card κ / 2)) * apolar (ιA q ^ n) p) := by
    rw [← smul_eq_mul, ← map_smul, ← h1, map_sum]
    simp only [h2]
    rw [← Finset.mul_sum, h6, h3, apolar_C_mul, ← mul_assoc, ← mul_assoc, h9]
  have h8 : IsUnit (2 : A) := by
    have := (IsUnit.mk0 (2 : ℂ) two_ne_zero).map (algebraMap ℂ A)
    rwa [map_ofNat] at this
  exact h8.mul_left_cancel h7

omit [CommRing A] [Algebra ℂ A] in
lemma coeff_zero : MvPolynomial.constantCoeff q = 0 := by
  have h1 := congrArg (MvPolynomial.constantCoeff (R := ℂ)) hq.euler
  rw [map_sum, map_mul, map_ofNat] at h1
  simpa using h1

/-- Let the polynomial `f` become `t q`, with a quadratic form `q` in `m` variables as above, under
a substitution `ψ` of polynomials in these variables with coefficients in a domain `A`. Let
`t ∂_i` correspond under `ψ` to a derivation of the coefficients plus a combination of the partial
derivatives. Then `-m/2` is a root of every element of the Bernstein ideal of `f`. -/
theorem eval_neg [IsDomain A] (hc : c ≠ 0) [Nonempty κ] {ι : Type*}
    {f : MvPolynomial ι ℂ} (ψ : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial κ A) {t : A} (ht : t ≠ 0)
    (hψ : ψ f = MvPolynomial.C t * MvPolynomial.map (algebraMap ℂ A) q)
    (hδ : ∀ i, ∃ (d : Derivation ℂ A A) (c : κ → MvPolynomial κ A), ∀ k,
      MvPolynomial.C t * ψ (MvPolynomial.pderiv i (MvPolynomial.X k)) =
        coeffDer d (ψ (MvPolynomial.X k)) +
          ∑ l, c l * MvPolynomial.pderiv l (ψ (MvPolynomial.X k)))
    {b : ℂ[X]} (hb : b ∈ bernsteinIdeal f) : b.eval (-(Fintype.card κ / 2 : ℂ)) = 0 := by
  have hinj := FaithfulSMul.algebraMap_injective ℂ A
  have key := fun (p : MvPolynomial κ A) n => hq.apolar_mul_self p n
  have q0 : MvPolynomial.constantCoeff (ιA q) = 0 := by
    rw [MvPolynomial.constantCoeff_map, hq.coeff_zero, map_zero]
  set e : ℂ := Fintype.card κ / 2 with he
  have hen : ∀ n : ℕ, (n : ℂ) + e ≠ 0 := fun n => by
    have h1 : (n : ℂ) + e = ((2 * n + Fintype.card κ : ℕ) : ℂ) / 2 := by
      rw [he]; push_cast; ring
    rw [h1]
    refine div_ne_zero (Nat.cast_ne_zero.2 ?_) two_ne_zero
    have := Fintype.card_pos (α := κ); omega
  refine eval_eq_zero_of_ideals (fun n =>
    { carrier := {p | ∀ r, apolar (ιA q ^ n) (r * ψ p) = 0}
      add_mem' := fun ha hb r => by rw [map_add, mul_add, map_add, ha r, hb r, add_zero]
      zero_mem' := fun r => by rw [map_zero, mul_zero, map_zero]
      smul_mem' := fun p' p hp r => by
        rw [smul_eq_mul, map_mul ψ, ← mul_assoc]; exact hp _ })
    (fun n p hp r => ?_) (fun n i p hp r => ?_) (fun r => ?_) (fun n h => ?_) hb
  · rw [map_mul ψ, hψ, ← mul_assoc, ← mul_assoc, key, mul_right_comm r, hp, mul_zero]
  · obtain ⟨d, c', h1⟩ := hδ i
    -- the correspondence for all polynomials
    have h2 : ∀ p, MvPolynomial.C t * ψ (MvPolynomial.pderiv i p) =
        coeffDer d (ψ p) + ∑ l, c' l * MvPolynomial.pderiv l (ψ p) := fun p => by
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
        have h3 : ∀ l, c' l * MvPolynomial.pderiv l (ψ (p * MvPolynomial.X k)) =
            ψ (MvPolynomial.X k) * (c' l * MvPolynomial.pderiv l (ψ p)) +
              ψ p * (c' l * MvPolynomial.pderiv l (ψ (MvPolynomial.X k))) := fun l => by
          rw [map_mul, MvPolynomial.pderiv_mul]; ring
        simp only [h3]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, MvPolynomial.pderiv_mul,
          map_add, map_mul, map_mul, map_mul ψ p, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        linear_combination ψ (MvPolynomial.X k) * hp + ψ p * h1 k
    set P := ψ p with hP
    set Q := ιA q with hQ
    set s : A := algebraMap ℂ A (n + e) with hs
    -- the two kinds of derivations
    have hc' : ∀ r, apolar (Q ^ (n + 1)) (r * (MvPolynomial.C t * Q * coeffDer d P)) = 0 :=
      fun r => by
        have h3 : r * (MvPolynomial.C t * Q * coeffDer d P) = t • (r * coeffDer d P * Q) := by
          rw [MvPolynomial.smul_eq_C_mul]; ring
        have h4 := apolar_coeffDer d (q ^ n) (r * P)
        rw [map_pow, ← hQ, hp, map_zero, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
          mul_comm P, hp, add_zero] at h4
        rw [h3, map_smul, key, h4, mul_zero, smul_zero]
    have hq' : ∀ l r, apolar (Q ^ (n + 1)) (r * (MvPolynomial.C t * Q * MvPolynomial.pderiv l P -
        MvPolynomial.C s * (P * (MvPolynomial.C t * MvPolynomial.pderiv l Q)))) = 0 := fun l r => by
      have h3 : r * (MvPolynomial.C t * Q * MvPolynomial.pderiv l P -
          MvPolynomial.C s * (P * (MvPolynomial.C t * MvPolynomial.pderiv l Q))) =
          t • (r * MvPolynomial.pderiv l P * Q) -
            (t * s) • (r * P * MvPolynomial.pderiv l Q) := by
        rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul]; ring
      have h4 := apolar_pderiv l (Q ^ n) (r * P)
      rw [MvPolynomial.pderiv_mul, map_add, hp, zero_add] at h4
      rw [h3, map_sub, map_smul, map_smul, key, hq.apolar_mul_pderiv, ← h4, smul_eq_mul,
        smul_eq_mul, hs, map_mul (algebraMap ℂ A) (c * (n + 1))]
      ring
    have hP0 : ∀ r, apolar (Q ^ (n + 1)) (r * (P * Q)) = 0 := fun r => by
      rw [← mul_assoc, key, hp, mul_zero]
    -- the claim holds after multiplication with `t`
    have h5 : MvPolynomial.C t * (r * ψ (f * MvPolynomial.pderiv i p +
        MvPolynomial.C (-e - n) * (p * MvPolynomial.pderiv i f))) =
        r * (MvPolynomial.C t * Q * coeffDer d P) -
          r * MvPolynomial.C (s * d t) * (P * Q) +
          ∑ l, r * c' l * (MvPolynomial.C t * Q * MvPolynomial.pderiv l P -
            MvPolynomial.C s * (P * (MvPolynomial.C t * MvPolynomial.pderiv l Q))) := by
      have h6 : ψ (MvPolynomial.C (-e - n)) = -MvPolynomial.C s := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, hs, ← map_neg]
        rw [IsScalarTower.algebraMap_apply ℂ A (MvPolynomial κ A), MvPolynomial.algebraMap_eq,
          ← map_neg]
        congr 2; ring
      have h7 := h2 f
      rw [hψ, Derivation.leibniz, coeffDer_map, smul_zero, zero_add, smul_eq_mul, coeffDer_C] at h7
      have h8 : ∀ l, c' l * MvPolynomial.pderiv l (MvPolynomial.C t * Q) =
          c' l * (MvPolynomial.C t * MvPolynomial.pderiv l Q) := fun l => by
        rw [MvPolynomial.pderiv_C_mul]
      simp only [h8] at h7
      have h9 : ∑ l, r * c' l * (MvPolynomial.C t * Q * MvPolynomial.pderiv l P -
            MvPolynomial.C s * (P * (MvPolynomial.C t * MvPolynomial.pderiv l Q))) =
          r * (MvPolynomial.C t * Q) * ∑ l, c' l * MvPolynomial.pderiv l P -
            r * MvPolynomial.C s * P *
              ∑ l, c' l * (MvPolynomial.C t * MvPolynomial.pderiv l Q) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [h9, map_add, map_mul, map_mul, map_mul, h6, hψ, ← hP, map_mul MvPolynomial.C]
      linear_combination r * (MvPolynomial.C t * Q) * h2 p - r * MvPolynomial.C s * P * h7
    have h6 : t * apolar (Q ^ (n + 1)) (r * ψ (f * MvPolynomial.pderiv i p +
        MvPolynomial.C (-e - n) * (p * MvPolynomial.pderiv i f))) = 0 := by
      rw [← smul_eq_mul, ← map_smul, MvPolynomial.smul_eq_C_mul, h5, map_add, map_sub, hc', hP0,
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
        refine mul_ne_zero ((map_ne_zero_iff _ hinj).2 (mul_ne_zero (mul_ne_zero hc ?_) (hen n))) ih
        exact_mod_cast n.succ_ne_zero
    have h2 := h 1
    rw [map_pow, hψ, one_mul, mul_pow, ← map_pow MvPolynomial.C, ← MvPolynomial.smul_eq_C_mul,
      map_smul, smul_eq_mul] at h2
    exact mul_ne_zero (pow_ne_zero n ht) (h1 n) h2

end IsWeightedQuadric

/-! ### A substitution for cubic forms -/

section LocalForm

variable {κ V : Type*} [Fintype κ] [Finite V]

/-- The substitution `x₀ = t`, `x_v = t z_v` for the variables of one kind, and `x_k = y_k + g_k`
for the others, where `g_k` is a polynomial in `t` and the `z_v`. -/
noncomputable def localSub (g : κ → MvPolynomial (Option V) ℂ) :
    Option V ⊕ κ → MvPolynomial κ (MvPolynomial (Option V) ℂ) :=
  Sum.elim (fun o => MvPolynomial.C (o.elim (MvPolynomial.X none) fun v =>
    MvPolynomial.X none * MvPolynomial.X (some v))) fun k => MvPolynomial.X k + MvPolynomial.C (g k)

/-- If the polynomial `f` becomes `t q(y)` under this substitution, with a quadratic form `q` in `m`
variables, then `-m/2` is a root of every element of the Bernstein ideal of `f`. -/
theorem eval_neg_of_local {q : MvPolynomial κ ℂ} {τ : κ → κ} {w : κ → ℂ} {c : ℂ}
    (hq : IsWeightedQuadric q τ w c) (hc : c ≠ 0) [Nonempty κ] {ι : Type*} {f : MvPolynomial ι ℂ}
    (E : ι → Option V ⊕ κ) (hE : Function.Injective E) (g : κ → MvPolynomial (Option V) ℂ)
    (hf : MvPolynomial.aeval (fun i => localSub g (E i)) f =
      MvPolynomial.C (MvPolynomial.X none) *
        MvPolynomial.map (algebraMap ℂ (MvPolynomial (Option V) ℂ)) q)
    {b : ℂ[X]} (hb : b ∈ bernsteinIdeal f) : b.eval (-(Fintype.card κ / 2 : ℂ)) = 0 := by
  classical
  refine hq.eval_neg hc _ (MvPolynomial.X_ne_zero none) hf (fun i => ?_) hb
  set T : MvPolynomial (Option V) ℂ := MvPolynomial.X none with hT
  have h0 : ∀ k, MvPolynomial.C T * MvPolynomial.aeval (fun i => localSub g (E i))
      (MvPolynomial.pderiv i (MvPolynomial.X k : MvPolynomial ι ℂ)) =
      if E i = E k then MvPolynomial.C T else 0 := fun k => by
    rw [MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases h : k = i
    · simp [h]
    · have h' : E i ≠ E k := fun h1 => h (hE h1).symm
      simp [h, h']
  simp only [h0, MvPolynomial.aeval_X]
  suffices H : ∀ j : Option V ⊕ κ, ∃ (d : Derivation ℂ (MvPolynomial (Option V) ℂ)
      (MvPolynomial (Option V) ℂ)) (c : κ → MvPolynomial κ (MvPolynomial (Option V) ℂ)),
      ∀ j', (if j = j' then MvPolynomial.C T else 0) = coeffDer d (localSub g j') +
        ∑ l, c l * MvPolynomial.pderiv l (localSub g j') by
    obtain ⟨d, c, h⟩ := H (E i)
    exact ⟨d, c, fun k => h (E k)⟩
  -- the derivations of the coefficients
  have hd : ∀ d : Derivation ℂ (MvPolynomial (Option V) ℂ) (MvPolynomial (Option V) ℂ),
      ∀ j', coeffDer d (localSub g j') + ∑ l, (-MvPolynomial.C (d (g l))) *
        MvPolynomial.pderiv l (localSub g j') = Sum.elim (fun o => MvPolynomial.C (d (o.elim T
          fun v => T * MvPolynomial.X (some v)))) (fun _ => 0) j' := fun d j' => by
    rcases j' with o | k
    · simp [localSub, coeffDer_C, ← hT]
    · simp [localSub, coeffDer_C, coeffDer_X, MvPolynomial.pderiv_X, Pi.single_apply]
  have hd' : ∀ (d : Derivation ℂ (MvPolynomial (Option V) ℂ) (MvPolynomial (Option V) ℂ)) j,
      (∀ j', (if j = j' then MvPolynomial.C T else 0) = Sum.elim (fun o => MvPolynomial.C (d (o.elim
        T fun v => T * MvPolynomial.X (some v)))) (fun _ => 0) j') →
      ∃ (d : Derivation ℂ (MvPolynomial (Option V) ℂ) (MvPolynomial (Option V) ℂ))
        (c : κ → MvPolynomial κ (MvPolynomial (Option V) ℂ)),
        ∀ j', (if j = j' then MvPolynomial.C T else 0) = coeffDer d (localSub g j') +
          ∑ l, c l * MvPolynomial.pderiv l (localSub g j') := fun d j h =>
    ⟨d, fun l => -MvPolynomial.C (d (g l)), fun j' => (h j').trans (hd d j').symm⟩
  rintro (o | k)
  · rcases o with _ | v
    · have := Fintype.ofFinite V
      refine hd' (T • MvPolynomial.pderiv none - ∑ v : V,
        (MvPolynomial.X (some v) : MvPolynomial (Option V) ℂ) • MvPolynomial.pderiv (some v)) _
        fun j' => ?_
      rcases j' with o | k
      · have e1 : ∀ d : V → Derivation ℂ (MvPolynomial (Option V) ℂ) (MvPolynomial (Option V) ℂ),
            ∀ u, (∑ v, d v) u = ∑ v, d v u := fun d u => derivation_sum_apply _ _ _
        rcases o with _ | v
        · simp [hT, e1, MvPolynomial.pderiv_X]
        · simp only [hT, reduceCtorEq, Sum.inl.injEq, ite_false, Sum.elim_inl, Option.elim_some,
            Derivation.sub_apply, Derivation.smul_apply, e1, Derivation.leibniz,
            MvPolynomial.pderiv_X, Pi.single_apply, Option.some.injEq, smul_eq_mul]
          rw [Finset.sum_eq_single v (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
          simp
          try ring
      · simp
    · refine hd' (MvPolynomial.pderiv (some v)) _ fun j' => ?_
      rcases j' with o | k
      · rcases o with _ | v'
        · simp [hT, MvPolynomial.pderiv_X]
        · by_cases h : v = v'
          · subst h
            simp [hT, MvPolynomial.pderiv_X, Derivation.leibniz]
          · simp [hT, MvPolynomial.pderiv_X, Derivation.leibniz, h]
      · simp
  · refine ⟨0, fun l => if l = k then MvPolynomial.C T else 0, fun j' => ?_⟩
    have e2 : ∀ p : MvPolynomial κ (MvPolynomial (Option V) ℂ), coeffDer 0 p = 0 := fun p => by
      refine MvPolynomial.ext _ _ fun a => ?_
      rw [coeff_coeffDer]; simp
    rw [e2, zero_add]
    rcases j' with o | k'
    · simp [localSub]
    · simp [localSub, MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]

end LocalForm

/-! ### The `b`-function of a quadratic form -/

/-- `(σ + 1)(σ + m/2)` is in the Bernstein ideal of the quadratic form `q` in `m` variables, with
the operator `(2c)⁻¹ ∑ w_k ∂_{k*} ∂_k`, the Laplace operator of the dual form. -/
theorem IsWeightedQuadric.mem_bernsteinIdeal {κ : Type*} [Fintype κ] {q : MvPolynomial κ ℂ}
    {τ : κ → κ} {w : κ → ℂ} {c : ℂ} (hq : IsWeightedQuadric q τ w c) (hc : c ≠ 0) (h0 : q ≠ 0) :
    (X + 1) * (X + C (Fintype.card κ / 2 : ℂ)) ∈ bernsteinIdeal q := by
  have hF : toFrac q ≠ 0 := by
    rw [toFrac, ne_eq, FaithfulSMul.algebraMap_eq_zero_iff]
    exact fun h => h0 (MvPolynomial.map_injective C Polynomial.C_injective (by rw [h, map_zero]))
  set s : FracS κ := algebraMap ℂ[X] (FracS κ) X with hs
  set γ : ℂ → FracS κ := fun a => algebraMap ℂ[X] (FracS κ) (C a) with hγ
  set x : κ → FracS κ := fun k => toFrac (MvPolynomial.X k) with hx
  have toFrac_mul : ∀ p r : MvPolynomial κ ℂ, toFrac (p * r) = toFrac p * toFrac r := fun p r => by
    simp [toFrac]
  have toFrac_C : ∀ a : ℂ, toFrac (MvPolynomial.C a : MvPolynomial κ ℂ) = γ a := fun a => by
    rw [toFrac, MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have dF : ∀ i (p : MvPolynomial κ ℂ), dFrac i (toFrac p) = toFrac (MvPolynomial.pderiv i p) :=
    fun i p => by rw [toFrac, dFrac_algebraMap, MvPolynomial.pderiv_map, toFrac]
  have hγ' : ∀ a, algebraMap ℂ[X] (FracS κ) (C a) = γ a := fun _ => rfl
  have h2γ : (2 : FracS κ) = γ 2 :=
    (map_ofNat ((algebraMap ℂ[X] (FracS κ)).comp (C : ℂ →+* ℂ[X])) 2).symm
  have hd : ∀ k, dFrac k (toFrac q) = γ (w k) * x (τ k) := fun k => by
    rw [dF, hq.pderiv_eq, toFrac_mul, toFrac_C]
  have hn : ∀ i u, nabla q i u = dFrac i u +
      s * (dFrac i (toFrac q) / toFrac q) * u := fun i u => rfl
  have ds : ∀ i (a : ℂ[X]), dFrac i (algebraMap ℂ[X] (FracS κ) a) = 0 := fun i a =>
    Derivation.map_algebraMap _ _
  have dx : ∀ k, dFrac k (x k) = 1 := fun k => by
    rw [hx, dF, MvPolynomial.pderiv_X_self]; simp [toFrac]
  have h1 : ∀ k, nabla q k (toFrac q) = algebraMap ℂ[X] (FracS κ) ((1 + X) * C (w k)) * x (τ k) :=
    fun k => by
      rw [hn, hd, map_mul, map_add, map_one, ← hs, hγ']
      field_simp
  have h2 : ∀ k, γ (w k) * nabla q (τ k) (nabla q k (toFrac q)) =
      (1 + s) * γ c * (1 + s / toFrac q * (x k * dFrac k (toFrac q))) := fun k => by
    have e1 : γ (w k) ^ 2 = γ c := by rw [hγ, ← map_pow, ← map_pow, hq.sq]
    rw [h1, hn, Derivation.leibniz, ds, dx, hd, hd, hq.invol, hq.symm, smul_eq_mul, smul_eq_mul,
      map_mul, map_add, map_one, ← hs, ← e1]
    ring
  have hE : ∑ k, x k * dFrac k (toFrac q) = 2 * toFrac q := by
    have h3 := congrArg toFrac hq.euler
    rw [toFrac_mul] at h3
    have h4 : toFrac (2 : MvPolynomial κ ℂ) = 2 := by rw [toFrac, map_ofNat, map_ofNat]
    rw [h4] at h3
    have h5 : toFrac (∑ k, MvPolynomial.X k * MvPolynomial.pderiv k q) =
        ∑ k, toFrac (MvPolynomial.X k * MvPolynomial.pderiv k q) := by simp only [toFrac, map_sum]
    rw [← h3, h5]
    exact Finset.sum_congr rfl fun i _ => by rw [dF, toFrac_mul]
  refine ⟨C ((2 * c)⁻¹ : ℂ) • ∑ k, C (w k) • (nabla q (τ k) * nabla q k),
    Subalgebra.smul_mem _ (sum_mem fun k _ => Subalgebra.smul_mem _
      (mul_mem (Algebra.subset_adjoin (.inr ⟨_, rfl⟩))
        (Algebra.subset_adjoin (.inr ⟨_, rfl⟩))) _) _, ?_⟩
  have h6 : (∑ k, C (w k) • (nabla q (τ k) * nabla q k)) (toFrac q) =
      ∑ k, (1 + s) * γ c * (1 + s / toFrac q * (x k * dFrac k (toFrac q))) := by
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.smul_apply, Module.End.mul_apply, Algebra.smul_def, ← h2]
  rw [LinearMap.smul_apply, h6, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hE,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Algebra.smul_def, map_mul, map_add, map_add,
    map_one, ← hs]
  have h8 : γ (2 * c)⁻¹ * γ c * 2 = 1 := by
    rw [h2γ, hγ, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      show (2 * c)⁻¹ * c * 2 = (1 : ℂ) by field_simp, map_one, map_one]
  have h9 : γ (Fintype.card κ / 2 : ℂ) * 2 = Fintype.card κ := by
    rw [h2γ, hγ, ← map_mul, ← map_mul, div_mul_cancel₀ _ (two_ne_zero)]
    simp
  change γ (2 * c)⁻¹ * _ = _ * (s + γ (Fintype.card κ / 2 : ℂ))
  have h10 : s / toFrac q * (2 * toFrac q) = 2 * s := by field_simp
  rw [h10]
  linear_combination ((1 + s) * (s + γ (Fintype.card κ / 2 : ℂ))) * h8 -
    γ (2 * c)⁻¹ * γ c * (1 + s) * h9

/-- The `b`-function of a nondegenerate quadratic form in `m ≠ 2` variables is
`(σ + 1)(σ + m/2)`. For `m = 2` it is `(σ + 1)²`, which this proof does not give, because it finds
the roots without their multiplicities. -/
theorem IsWeightedQuadric.bFunction_eq {κ : Type*} [Fintype κ] [Nonempty κ] {q : MvPolynomial κ ℂ}
    {τ : κ → κ} {w : κ → ℂ} {c : ℂ} (hq : IsWeightedQuadric q τ w c) (hc : c ≠ 0)
    (hm : Fintype.card κ ≠ 2) : bernsteinIdeal q =
      Ideal.span {(X + 1) * (X + C (Fintype.card κ / 2 : ℂ))} ∧
      bFunction q = (X + 1) * (X + C (Fintype.card κ / 2 : ℂ)) := by
  have h0 : q ≠ 0 := fun h => by
    obtain ⟨k⟩ := ‹Nonempty κ›
    have h1 := hq.pderiv_eq k
    have h2 : w k ≠ 0 := fun h2 => hc (by rw [← hq.sq k, h2]; simp)
    rw [h, map_zero, eq_comm, mul_eq_zero, MvPolynomial.C_eq_zero] at h1
    exact h1.elim h2 (MvPolynomial.X_ne_zero _)
  have hu : ¬ IsUnit q := fun h => by
    have := (h.map (MvPolynomial.constantCoeff (R := ℂ))).ne_zero
    exact this hq.coeff_zero
  have hroot : ∀ p ∈ bernsteinIdeal q, p.eval (-(Fintype.card κ / 2 : ℂ)) = 0 := fun p hp => by
    classical
    refine hq.eval_neg (A := ℂ) hc (AlgHom.id ℂ _) (t := 1) one_ne_zero
      (by simp [MvPolynomial.map_id]) (fun i => ?_) hp
    refine ⟨0, Pi.single i 1, fun k => ?_⟩
    have e2 : coeffDer (0 : Derivation ℂ ℂ ℂ) (MvPolynomial.X k : MvPolynomial κ ℂ) = 0 :=
      coeffDer_X _ _
    rw [AlgHom.id_apply, AlgHom.id_apply, e2, Finset.sum_eq_single i]
    · simp
    · intro l _ hl; simp [hl]
    · simp
  set a : ℂ := Fintype.card κ / 2 with ha
  have h1a : (1 : ℂ) ≠ a := fun h => hm (by
    have h2 : (Fintype.card κ : ℂ) = 2 := by rw [ha] at h; linear_combination -2 * h
    exact_mod_cast h2)
  have e1 : (X + 1 : ℂ[X]) = X + C 1 := by simp
  have h : bernsteinIdeal q = Ideal.span {(X + 1) * (X + C a)} := by
    refine le_antisymm (fun p hp => ?_)
      ((Ideal.span_singleton_le_iff_mem _).2 (hq.mem_bernsteinIdeal hc h0))
    rw [Ideal.mem_span_singleton, e1]
    have hd : ∀ a : ℂ, p.eval (-a) = 0 → X + C a ∣ p := fun a h => by
      have := Polynomial.dvd_iff_isRoot.2 h
      rwa [map_neg, sub_neg_eq_add] at this
    refine IsCoprime.mul_dvd ?_ (hd 1 (eval_neg_one h0 hu hp)) (hd a (hroot p hp))
    have := Polynomial.isCoprime_X_sub_C_of_isUnit_sub (a := -1) (b := -a)
      (IsUnit.mk0 _ (by rw [neg_sub_neg]; exact sub_ne_zero.2 h1a.symm))
    simpa using this
  refine ⟨h, ?_⟩
  have hmon : ((X + 1) * (X + C a) : ℂ[X]).Monic := by
    rw [e1]; exact (Polynomial.monic_X_add_C 1).mul (Polynomial.monic_X_add_C a)
  rw [bFunction, monicGenerator, h]
  refine Eq.trans ?_ hmon.normalize_eq_self
  refine (normalize_eq_normalize_iff_associated.2 ?_)
  exact Ideal.span_singleton_eq_span_singleton.1 (Ideal.span_singleton_generator _)

/-! ### Jordan algebras of rank `2` -/

/-- The determinant `λ² - |v|²` of the simple Euclidean Jordan algebra `ℝ ⊕ ℝ^{d+1}` of rank `2` and
multiplicity `d`, in the coordinates `x₀ = λ`, `x_{i+1} = v_i`. -/
noncomputable def spinDet (d : ℕ) : MvPolynomial (Fin (d + 2)) ℂ :=
  MvPolynomial.X 0 ^ 2 - ∑ i : Fin (d + 1), MvPolynomial.X i.succ ^ 2

lemma spinDet_isWeightedQuadric (d : ℕ) : IsWeightedQuadric (spinDet d) id
    (Fin.cons 2 fun _ => -2) 4 where
  pderiv_eq k := by
    have h1 : ∀ i j : Fin (d + 2), MvPolynomial.pderiv i (MvPolynomial.X j ^ 2 :
        MvPolynomial (Fin (d + 2)) ℂ) = if i = j then MvPolynomial.C 2 * MvPolynomial.X i else 0 :=
      fun i j => by
        rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_apply]
        by_cases h : i = j
        · subst h; simp [map_ofNat MvPolynomial.C]
        · simp [h, Ne.symm h]
    rw [spinDet, map_sub, map_sum]
    simp only [h1]
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [(Fin.succ_ne_zero _).symm]
    · simp [Fin.succ_inj]
  invol _ := rfl
  symm _ := rfl
  sq k := by refine Fin.cases ?_ (fun k => ?_) k <;> simp <;> norm_num
  euler := by
    have h1 : ∀ i j : Fin (d + 2), MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.X j ^ 2 :
        MvPolynomial (Fin (d + 2)) ℂ) = if i = j then 2 * MvPolynomial.X j ^ 2 else 0 :=
      fun i j => by
        rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_apply]
        by_cases h : i = j
        · subst h; simp; ring
        · simp [h, Ne.symm h]
    rw [spinDet]
    simp only [map_sub, map_sum, mul_sub, Finset.mul_sum, h1, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp

/-- Eq. (26) for the rank `N = 2` and every multiplicity `d ≥ 1`: the `b`-function of the
determinant of `ℝ ⊕ ℝ^{d+1}` is `(σ + 1)(σ + 1 + d/2)`. -/
theorem spinDet_bFunction {d : ℕ} (hd : 1 ≤ d) :
    bFunction (spinDet d) = (X + 1) * (X + C (1 + d / 2 : ℂ)) ∧
      bFunction (spinDet d) = detBPoly (d / 2) 2 := by
  have h1 := ((spinDet_isWeightedQuadric d).bFunction_eq (by norm_num)
    (by rw [Fintype.card_fin]; omega)).2
  rw [Fintype.card_fin, show ((d + 2 : ℕ) : ℂ) / 2 = 1 + d / 2 by push_cast; ring] at h1
  refine ⟨h1, ?_⟩
  rw [h1, detBPoly, Finset.prod_range_succ, Finset.prod_range_one]
  push_cast
  simp

end GindikinRank
