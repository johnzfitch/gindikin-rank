/-
"The Barnes--Gindikin Symbol at Fractional Rank", Proposition 6.4: two tools for the roots of the
`b`-function of a polynomial.

The first is the form `⟨p, q⟩ = ∑ a! p_a q_a` on polynomials, for which the multiplication by `x_i`
and `∂_i` are adjoint. The second is a criterion for a root `σ₀`. If `P f^{σ+1} = b(σ) f^σ`, then at
`σ = σ₀` every module over the differential operators that contains `f^{σ₀ + 1}` contains
`b(σ₀) f^{σ₀}`. So `b(σ₀) = 0` if one of these modules does not contain `f^{σ₀}`.
-/
import GindikinRank.Bernstein
import Mathlib.RingTheory.MvPolynomial.Basic

namespace GindikinRank

open Polynomial (C X)
open scoped Polynomial

/-! ### A bilinear form for which multiplication and differentiation are adjoint -/

section Pairing

variable {ι R : Type*} [CommRing R]

/-- The number `a! = ∏ a_i!` of an exponent. -/
def expFactorial (a : ι →₀ ℕ) : ℕ := a.prod fun _ n => n.factorial

lemma expFactorial_add_single (a : ι →₀ ℕ) (i : ι) :
    expFactorial (a + Finsupp.single i 1) = (a i + 1) * expFactorial a := by
  classical
  have h1 : ∀ b : ι →₀ ℕ, expFactorial b =
      (b i).factorial * (b.erase i).prod fun _ n => n.factorial := fun b => by
    exact (Finsupp.mul_prod_erase' b i (fun _ n => n.factorial) fun _ => rfl).symm
  rw [h1, h1 a, Finsupp.erase_add, Finsupp.erase_single, add_zero, Finsupp.add_apply,
    Finsupp.single_eq_same, Nat.factorial_succ, mul_assoc]

/-- The form `⟨p, q⟩ = ∑ a! p_a q_a` on polynomials, as a function of `p`. -/
noncomputable def apolar (q : MvPolynomial ι R) : MvPolynomial ι R →ₗ[R] R :=
  (MvPolynomial.basisMonomials ι R).constr R fun a => (expFactorial a : R) * q.coeff a

lemma apolar_monomial (q : MvPolynomial ι R) (a : ι →₀ ℕ) (c : R) :
    apolar q (MvPolynomial.monomial a c) = c * (expFactorial a * q.coeff a) := by
  have h1 : MvPolynomial.monomial a c = c • MvPolynomial.basisMonomials ι R a := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul, apolar, Module.Basis.constr_basis, smul_eq_mul]

lemma apolar_ext {L₁ L₂ : MvPolynomial ι R →ₗ[R] R}
    (h : ∀ a c, L₁ (MvPolynomial.monomial a c) = L₂ (MvPolynomial.monomial a c))
    (p : MvPolynomial ι R) : L₁ p = L₂ p :=
  LinearMap.congr_fun (MvPolynomial.linearMap_ext fun a => LinearMap.ext fun c => h a c) p

lemma apolar_C_mul (c : R) (q p : MvPolynomial ι R) :
    apolar (MvPolynomial.C c * q) p = c * apolar q p := by
  refine apolar_ext (L₁ := apolar (MvPolynomial.C c * q)) (L₂ := c • apolar q) (fun a d => ?_) p
  rw [LinearMap.smul_apply, apolar_monomial, apolar_monomial, MvPolynomial.coeff_C_mul,
    smul_eq_mul]
  ring

lemma apolar_add (q₁ q₂ p : MvPolynomial ι R) :
    apolar (q₁ + q₂) p = apolar q₁ p + apolar q₂ p := by
  refine apolar_ext (L₁ := apolar (q₁ + q₂)) (L₂ := apolar q₁ + apolar q₂) (fun a d => ?_) p
  rw [LinearMap.add_apply, apolar_monomial, apolar_monomial, apolar_monomial,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  ring

/-- `⟨x_i p, q⟩ = ⟨p, ∂_i q⟩`. -/
lemma apolar_X_mul (i : ι) (q p : MvPolynomial ι R) :
    apolar q (MvPolynomial.X i * p) = apolar (MvPolynomial.pderiv i q) p := by
  refine apolar_ext (L₁ := apolar q ∘ₗ LinearMap.mulLeft R (MvPolynomial.X i))
    (L₂ := apolar (MvPolynomial.pderiv i q)) (fun a d => ?_) p
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_comm, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, apolar_monomial, apolar_monomial,
    MvPolynomial.coeff_pderiv, expFactorial_add_single]
  push_cast; ring

/-- `⟨∂_i p, q⟩ = ⟨p, x_i q⟩`. -/
lemma apolar_pderiv (i : ι) (q p : MvPolynomial ι R) :
    apolar q (MvPolynomial.pderiv i p) = apolar (MvPolynomial.X i * q) p := by
  refine apolar_ext (L₁ := apolar q ∘ₗ (MvPolynomial.pderiv i).toLinearMap)
    (L₂ := apolar (MvPolynomial.X i * q)) (fun a d => ?_) p
  classical
  rw [LinearMap.comp_apply, Derivation.coeFn_coe, MvPolynomial.pderiv_monomial, apolar_monomial,
    apolar_monomial, mul_comm (MvPolynomial.X i), MvPolynomial.coeff_mul_X']
  by_cases h : a i = 0
  · rw [ite_eq_right (by simpa using h), h]; simp
  · rw [ite_eq_left (by simpa using h)]
    obtain ⟨b, rfl⟩ : ∃ b, a = b + Finsupp.single i 1 := ⟨a - Finsupp.single i 1, by
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Finsupp.single_eq_of_ne hj]⟩
    rw [add_tsub_cancel_right, expFactorial_add_single]
    simp; ring

lemma apolar_one (p : MvPolynomial ι R) : apolar 1 p = p.coeff 0 := by
  classical
  refine apolar_ext (L₁ := apolar 1) (L₂ := MvPolynomial.lcoeff R 0) (fun a d => ?_) p
  rw [apolar_monomial, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_one]
  by_cases h : a = 0
  · subst h; simp [expFactorial]
  · simp [h, Ne.symm h]

end Pairing

/-! ### Roots of the functions in the Bernstein ideal -/

section Roots

variable {ι : Type*} {f : MvPolynomial ι ℂ}

/-- A polynomial in the `x_i` and `σ`, as an element of the module of the `u f^σ`. -/
local notation "𝔞" => algebraMap (PolyS ι) (FracS ι)

lemma dFrac_algebraMap (i : ι) (p : PolyS ι) :
    dFrac i (𝔞 p) = 𝔞 (MvPolynomial.pderiv i p) := extD_algebraMap _ _

/-- A submodule of the `u f^{σ₀}`, `u = p/f^n`, that is stable under the operators and contains
`f^{σ₀ + 1}` but not `f^{σ₀}`, shows that `σ₀` is a root of every element of the Bernstein ideal.
The submodule is given by the ideals `I_n` of the numerators `p`. -/
theorem eval_eq_zero_of_ideals {σ₀ : ℂ} (I : ℕ → Ideal (MvPolynomial ι ℂ))
    (h1 : ∀ n, ∀ p ∈ I n, p * f ∈ I (n + 1))
    (h2 : ∀ n i, ∀ p ∈ I n, f * MvPolynomial.pderiv i p +
      MvPolynomial.C (σ₀ - n) * (p * MvPolynomial.pderiv i f) ∈ I (n + 1))
    (h3 : f ∈ I 0) (h4 : ∀ n, f ^ n ∉ I n) {b : ℂ[X]} (hb : b ∈ bernsteinIdeal f) :
    b.eval σ₀ = 0 := by
  have hf : f ≠ 0 := fun h => h4 1 (by rw [h, zero_pow one_ne_zero]; exact zero_mem _)
  have hinj : Function.Injective 𝔞 := IsFractionRing.injective _ _
  have hF : toFrac f ≠ 0 := by
    rw [toFrac, ne_eq, FaithfulSMul.algebraMap_eq_zero_iff]
    exact fun h => hf (MvPolynomial.map_injective C Polynomial.C_injective (by rw [h, map_zero]))
  set ev : PolyS ι →+* MvPolynomial ι ℂ := MvPolynomial.map (Polynomial.evalRingHom σ₀) with hev
  have evf : ev (MvPolynomial.map C f) = f := by
    rw [hev, MvPolynomial.map_map]
    have : (Polynomial.evalRingHom σ₀).comp C = RingHom.id ℂ := by ext; simp
    rw [this, MvPolynomial.map_id]
  have h1' : ∀ m n, ∀ p ∈ I n, p * f ^ m ∈ I (n + m) := fun m => by
    induction m with
    | zero => intro n p hp; simpa using hp
    | succ m ih =>
      intro n p hp
      rw [pow_succ, ← mul_assoc]
      exact h1 _ _ (ih n p hp)
  let W : FracS ι → Prop := fun u =>
    ∃ (n : ℕ) (p : PolyS ι), u * toFrac f ^ n = 𝔞 p ∧ ev p ∈ I n
  have key : ∀ P ∈ diffOps f, ∀ u, W u → W (P u) := by
    intro P hP
    induction hP using Algebra.adjoin_induction with
    | mem P hP =>
      rcases hP with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rintro u ⟨n, p, h5, h6⟩
        refine ⟨n, MvPolynomial.X i * p, ?_, ?_⟩
        · rw [LinearMap.mulLeft_apply, mul_assoc, h5, map_mul]
        · rw [map_mul]; exact Ideal.mul_mem_left _ _ h6
      · rintro u ⟨n, p, h5, h6⟩
        refine ⟨n + 1, MvPolynomial.map C f * MvPolynomial.pderiv i p +
          MvPolynomial.C (X - C (n : ℂ)) * (p * MvPolynomial.pderiv i (MvPolynomial.map C f)),
          ?_, ?_⟩
        · have h7 : dFrac i u * toFrac f ^ n + u * (n * toFrac f ^ (n - 1) * dFrac i (toFrac f)) =
              𝔞 (MvPolynomial.pderiv i p) := by
            rw [← dFrac_algebraMap, ← h5, Derivation.leibniz, Derivation.leibniz_pow,
              smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
            ring
          have h8 : u * (n * toFrac f ^ (n - 1) * dFrac i (toFrac f)) * toFrac f =
              n * 𝔞 p * dFrac i (toFrac f) := by
            rw [← h5]
            rcases n with _ | n
            · simp
            · rw [Nat.add_sub_cancel]; ring
          have h9 : 𝔞 (MvPolynomial.C (X - C (n : ℂ))) =
              algebraMap ℂ[X] (FracS ι) X - n := by
            rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, map_sub]
            simp
          rw [map_add, map_mul, map_mul, map_mul, h9, ← dFrac_algebraMap i (MvPolynomial.map C f),
            ← h7]
          change (dFrac i u + algebraMap ℂ[X] (FracS ι) X * (dFrac i (toFrac f) / toFrac f) * u) *
            toFrac f ^ (n + 1) = toFrac f * _ + _ * (_ * dFrac i (toFrac f))
          have h10 : algebraMap ℂ[X] (FracS ι) X * (dFrac i (toFrac f) / toFrac f) * u *
              toFrac f ^ (n + 1) = algebraMap ℂ[X] (FracS ι) X * dFrac i (toFrac f) * 𝔞 p := by
            rw [← h5]; field_simp; ring
          rw [add_mul, h10]
          linear_combination -h8
        · rw [map_add, map_mul, map_mul, map_mul, evf]
          have h7 : ∀ q, ev (MvPolynomial.pderiv i q) = MvPolynomial.pderiv i (ev q) := fun q => by
            rw [hev, MvPolynomial.pderiv_map]
          rw [h7, h7, evf]
          have h8 : ev (MvPolynomial.C (X - C (n : ℂ))) = MvPolynomial.C (σ₀ - n) := by
            rw [hev, MvPolynomial.map_C]; simp
          rw [h8]
          exact h2 n i _ h6
    | algebraMap r =>
      rintro u ⟨n, p, h5, h6⟩
      refine ⟨n, MvPolynomial.C r * p, ?_, ?_⟩
      · rw [Module.algebraMap_end_apply, Algebra.smul_def, mul_assoc, h5, map_mul,
          ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      · rw [map_mul]; exact Ideal.mul_mem_left _ _ h6
    | add P Q _ _ hP hQ =>
      intro u hu
      obtain ⟨n, p, h5, h6⟩ := hP u hu
      obtain ⟨m, q, h7, h8⟩ := hQ u hu
      refine ⟨n + m, p * MvPolynomial.map C f ^ m + q * MvPolynomial.map C f ^ n, ?_, ?_⟩
      · rw [LinearMap.add_apply, map_add, map_mul, map_mul, map_pow, map_pow, ← h5, ← h7]
        change _ = _ * _ * toFrac f ^ m + _ * _ * toFrac f ^ n
        ring
      · rw [map_add, map_mul, map_mul, map_pow, map_pow, evf]
        exact add_mem (h1' m n _ h6) (by rw [add_comm]; exact h1' n m _ h8)
    | mul P Q _ _ hP hQ =>
      intro u hu
      rw [Module.End.mul_apply]
      exact hP _ (hQ u hu)
  obtain ⟨P, hP, h5⟩ := hb
  obtain ⟨n, p, h6, h7⟩ := key P hP (toFrac f) ⟨0, MvPolynomial.map C f, by simp [toFrac],
    by rwa [evf]⟩
  have h8 : p = MvPolynomial.C b * MvPolynomial.map C f ^ n := by
    apply hinj
    rw [← h6, h5, map_mul, map_pow, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]
    rfl
  rw [h8, map_mul, map_pow, evf] at h7
  have h9 : ev (MvPolynomial.C b) = MvPolynomial.C (b.eval σ₀) := by
    rw [hev, MvPolynomial.map_C]; simp
  rw [h9] at h7
  by_contra h10
  refine h4 n ?_
  have h11 := Ideal.mul_mem_left _ (MvPolynomial.C (b.eval σ₀)⁻¹) h7
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ h10, map_one, one_mul] at h11

/-- For a polynomial `f` that is not a constant, `-1` is a root of every element of the Bernstein
ideal. -/
theorem eval_neg_one (hf : f ≠ 0) (hf' : ¬ IsUnit f) {b : ℂ[X]} (hb : b ∈ bernsteinIdeal f) :
    b.eval (-1) = 0 := by
  refine eval_eq_zero_of_ideals (fun n => Ideal.span {f ^ (n + 1)}) (fun n p hp => ?_)
    (fun n i p hp => ?_) (Ideal.mem_span_singleton.2 (by simp)) (fun n h => ?_) hb
  · rw [Ideal.mem_span_singleton] at hp ⊢
    obtain ⟨q, rfl⟩ := hp
    exact ⟨q, by ring⟩
  · rw [Ideal.mem_span_singleton] at hp ⊢
    obtain ⟨q, rfl⟩ := hp
    refine ⟨MvPolynomial.pderiv i q, ?_⟩
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, Nat.add_sub_cancel]
    simp only [map_sub, map_neg, map_one, map_natCast]
    push_cast
    ring
  · rw [Ideal.mem_span_singleton] at h
    obtain ⟨q, hq⟩ := h
    refine hf' (IsUnit.of_mul_eq_one q (mul_left_cancel₀ (pow_ne_zero n hf) ?_))
    rw [mul_one, ← mul_assoc, ← pow_succ, ← hq]

end Roots

end GindikinRank
