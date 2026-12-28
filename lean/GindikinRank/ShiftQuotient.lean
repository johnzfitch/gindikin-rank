/-
"The Barnes--Gindikin Symbol at Fractional Rank", Theorem 5.1 (the shift quotient terminates
exactly at integral rank), eq. (27), Proposition 6.1 (polynomial Bernstein quotients force
nonnegative integral rank) and clause (ii) of Corollary 12.1.

The shift quotient is `R_{r,h}(s) = h^r Γ(s/h + 1)/Γ(s/h + 1 - r)`. Two meromorphic functions are
equal if their values agree off a closed discrete set, that is, along `Filter.codiscrete ℂ`. In
Mathlib `Γ` has the value `0` at its poles, so identities between values are stated off the
poles. Zeros and poles are the points where the order `meromorphicOrderAt` is positive or
negative.
-/
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Meromorphic.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Algebra.Polynomial

namespace GindikinRank

open Finset Filter Topology Polynomial

variable {h : ℝ} {r s : ℂ}

/-- The shift quotient `R_{r,h}(s) = h^r Γ(s/h + 1)/Γ(s/h + 1 - r)`, eq. (19). -/
noncomputable def shiftQ (h : ℝ) (r s : ℂ) : ℂ :=
  (h : ℂ) ^ r * Complex.Gamma (s / h + 1) / Complex.Gamma (s / h + 1 - r)

/-- `f` is a rational function, as a meromorphic function on `ℂ`. -/
def IsRational (f : ℂ → ℂ) : Prop :=
  ∃ p q : ℂ[X], q ≠ 0 ∧ f =ᶠ[codiscrete ℂ] fun s => p.eval s / q.eval s

/-- `f` is a polynomial function, as a meromorphic function on `ℂ`. -/
def IsPolynomial (f : ℂ → ℂ) : Prop := ∃ p : ℂ[X], f =ᶠ[codiscrete ℂ] fun s => p.eval s

/-! ### The divisor of the shift quotient -/

/-- The entire function `1/Γ(s/h + 1 - r)`. -/
noncomputable def invG (h : ℝ) (r s : ℂ) : ℂ := (Complex.Gamma (s / h + 1 - r))⁻¹

lemma differentiable_invG (h : ℝ) (r : ℂ) : Differentiable ℂ (invG h r) :=
  Complex.differentiable_one_div_Gamma.comp (by fun_prop : Differentiable ℂ fun s : ℂ =>
    s / h + 1 - r)

lemma invG_eq_zero_iff (hh : 0 < h) : invG h r s = 0 ↔ ∃ m : ℕ, s = h * (r - 1 - m) := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [invG, inv_eq_zero, Complex.Gamma_eq_zero_iff]
  refine exists_congr fun m => ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have : s / h = r - 1 - m := by linear_combination h1
    rw [← this]; field_simp
  · rw [h1]; field_simp; ring

lemma shiftQ_eq (h : ℝ) (r s : ℂ) : shiftQ h r s = (h : ℂ) ^ r * (invG h r s / invG h 0 s) := by
  rw [shiftQ, invG, invG, sub_zero, div_inv_eq_mul]; ring

lemma eventually_invG_ne_zero (hh : 0 < h) (r z : ℂ) : ∀ᶠ s in 𝓝[≠] z, invG h r s ≠ 0 := by
  have h1 : AnalyticOnNhd ℂ (invG h r) Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.2 (differentiable_invG h r)
  by_contra h2
  have h3 := h1.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ z) (by simpa only [not_eventually, not_not] using h2) (Set.mem_univ (h * r : ℂ))
  obtain ⟨m, hm⟩ := (invG_eq_zero_iff hh).1 h3
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have h4 : (m : ℂ) + 1 = 0 := by linear_combination mul_left_cancel₀ hh' hm
  exact absurd h4 (by exact_mod_cast Nat.succ_ne_zero m)

lemma meromorphicAt_invG (h : ℝ) (r z : ℂ) : MeromorphicAt (invG h r) z :=
  ((differentiable_invG h r).analyticAt z).meromorphicAt

lemma order_invG_pos (hz : invG h r s = 0) : 0 < meromorphicOrderAt (invG h r) s := by
  refine (tendsto_zero_iff_meromorphicOrderAt_pos (meromorphicAt_invG h r s)).1 ?_
  rw [← hz]
  exact ((differentiable_invG h r).continuous.tendsto s).mono_left nhdsWithin_le_nhds

lemma order_invG_zero (hz : invG h r s ≠ 0) : meromorphicOrderAt (invG h r) s = 0 :=
  (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (meromorphicAt_invG h r s)).1
    ⟨_, hz, ((differentiable_invG h r).continuous.tendsto s).mono_left nhdsWithin_le_nhds⟩

lemma meromorphicAt_shiftQ (h : ℝ) (r z : ℂ) : MeromorphicAt (shiftQ h r) z := by
  have : shiftQ h r = fun s => (h : ℂ) ^ r * (invG h r s / invG h 0 s) :=
    funext fun s => shiftQ_eq h r s
  rw [this]
  exact (MeromorphicAt.const _ _).mul ((meromorphicAt_invG h r z).div (meromorphicAt_invG h 0 z))

/-- The order of the shift quotient plus the order of `1/Γ(s/h + 1)` is the order of
`1/Γ(s/h + 1 - r)`. -/
lemma order_shiftQ (hh : 0 < h) (r z : ℂ) :
    meromorphicOrderAt (shiftQ h r) z + meromorphicOrderAt (invG h 0) z =
      meromorphicOrderAt (invG h r) z := by
  have hh' : (h : ℂ) ^ r ≠ 0 := by
    rw [ne_eq, Complex.cpow_eq_zero_iff, not_and_or]
    exact .inl (by exact_mod_cast hh.ne')
  have h1 : meromorphicOrderAt (fun _ : ℂ => (h : ℂ) ^ r) z = 0 := by
    classical
    rw [meromorphicOrderAt_const, ite_eq_right hh']
  rw [← meromorphicOrderAt_mul (meromorphicAt_shiftQ h r z) (meromorphicAt_invG h 0 z),
    ← zero_add (meromorphicOrderAt (invG h r) z), ← h1,
    ← meromorphicOrderAt_mul (MeromorphicAt.const _ _) (meromorphicAt_invG h r z)]
  refine meromorphicOrderAt_congr ?_
  filter_upwards [eventually_invG_ne_zero hh 0 z] with s hs
  rw [Pi.mul_apply, Pi.mul_apply, shiftQ_eq]
  field_simp

/-- For `r ∉ ℤ` the points `-h(m + 1)`, `m ∈ ℕ`, are poles of the shift quotient. -/
theorem shiftQ_pole (hh : 0 < h) (hr : ∀ n : ℤ, r ≠ n) (m : ℕ) :
    meromorphicOrderAt (shiftQ h r) (-(h * (m + 1))) < 0 := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have h1 : 0 < meromorphicOrderAt (invG h 0) (-(h * (m + 1))) :=
    order_invG_pos ((invG_eq_zero_iff hh).2 ⟨m, by ring⟩)
  have h2 : meromorphicOrderAt (invG h r) (-(h * (m + 1))) = 0 := by
    refine order_invG_zero fun h3 => ?_
    obtain ⟨n, hn⟩ := (invG_eq_zero_iff hh).1 h3
    refine hr (n - m) ?_
    have : -((m : ℂ) + 1) = r - 1 - n := mul_left_cancel₀ hh' (by linear_combination hn)
    push_cast; linear_combination -this
  have h3 := order_shiftQ hh r (-(h * (m + 1)))
  rw [h2] at h3
  generalize meromorphicOrderAt (shiftQ h r) (-(h * (m + 1))) = a at *
  generalize meromorphicOrderAt (invG h 0) (-(h * (m + 1))) = b at *
  induction a with
  | top => simp at h3
  | coe a =>
    induction b with
    | top => simp at h3
    | coe b => norm_cast at *; omega

/-- For `r ∉ ℤ` the points `h(r - 1 - m)`, `m ∈ ℕ`, are zeros of the shift quotient. -/
theorem shiftQ_zero (hh : 0 < h) (hr : ∀ n : ℤ, r ≠ n) (m : ℕ) :
    0 < meromorphicOrderAt (shiftQ h r) (h * (r - 1 - m)) := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have h1 : 0 < meromorphicOrderAt (invG h r) (h * (r - 1 - m)) :=
    order_invG_pos ((invG_eq_zero_iff hh).2 ⟨m, rfl⟩)
  have h2 : meromorphicOrderAt (invG h 0) (h * (r - 1 - m)) = 0 := by
    refine order_invG_zero fun h3 => ?_
    obtain ⟨n, hn⟩ := (invG_eq_zero_iff hh).1 h3
    refine hr (m - n) ?_
    push_cast; linear_combination mul_left_cancel₀ hh' hn
  have h3 := order_shiftQ hh r (h * (r - 1 - m))
  rw [h2, add_zero] at h3
  rwa [h3]

lemma infinite_of_injective {S : Set ℂ} (f : ℕ → ℂ) (hf : Function.Injective f)
    (h : ∀ m, f m ∈ S) : S.Infinite :=
  (Set.infinite_range_of_injective hf).mono (Set.range_subset_iff.2 h)

/-- Theorem 5.1, last sentence: for `r ∉ ℤ` the shift quotient has infinitely many poles and
infinitely many zeros. -/
theorem shiftQ_infinite (hh : 0 < h) (hr : ∀ n : ℤ, r ≠ n) :
    {z | meromorphicOrderAt (shiftQ h r) z < 0}.Infinite ∧
      {z | 0 < meromorphicOrderAt (shiftQ h r) z}.Infinite := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  refine ⟨infinite_of_injective _ ?_ (shiftQ_pole hh hr),
    infinite_of_injective _ ?_ (shiftQ_zero hh hr)⟩
  · intro m n h1
    have : (m : ℂ) = n := by linear_combination mul_left_cancel₀ hh' (neg_injective h1)
    exact_mod_cast this
  · intro m n h1
    have : (m : ℂ) = n := by linear_combination -(mul_left_cancel₀ hh' h1)
    exact_mod_cast this

lemma analyticAt_eval (p : ℂ[X]) (z : ℂ) : AnalyticAt ℂ (fun s => p.eval s) z :=
  p.differentiable.analyticAt z

/-- A rational function has finitely many poles. -/
lemma IsRational.finite_poles {f : ℂ → ℂ} (hf : IsRational f) :
    {z | meromorphicOrderAt f z < 0}.Finite := by
  obtain ⟨p, q, hq, h1⟩ := hf
  refine (Polynomial.finite_setOfPred_isRoot hq).subset fun z hz => ?_
  by_contra h2
  rw [Set.mem_ofPred_eq, meromorphicOrderAt_congr (h1.filter_mono (nhdsNE_le_codiscrete z))] at hz
  have h3 : AnalyticAt ℂ (fun s => p.eval s / q.eval s) z :=
    (analyticAt_eval p z).div (analyticAt_eval q z) h2
  exact absurd hz (not_lt.2 h3.meromorphicOrderAt_nonneg)

/-! ### The integral ranks -/

lemma ne_pole {m : ℕ} (hh : 0 < h) (hs : ∀ m : ℕ, s ≠ -((m + 1) * h)) : s / h + 1 ≠ -m := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  intro h1
  refine hs m ?_
  have : s / h = -(m + 1) := by linear_combination h1
  rw [div_eq_iff hh'] at this
  rw [this]; ring

/-- Eq. (25), left: `R_{N,h}(s) = ∏_{j<N} (s - jh)` for `N ∈ ℕ`, off the poles `-h, -2h, ...` of
the numerator `Γ(s/h + 1)`. -/
theorem shiftQ_nat (hh : 0 < h) (N : ℕ) (hs : ∀ m : ℕ, s ≠ -((m + 1) * h)) :
    shiftQ h N s = ∏ j ∈ range N, (s - j * h) := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  induction N with
  | zero =>
    have h1 := Complex.Gamma_ne_zero fun m => ne_pole (m := m) hh hs
    rw [shiftQ, Nat.cast_zero, sub_zero, Complex.cpow_zero, one_mul, div_self h1, prod_range_zero]
  | succ N ih =>
    rw [prod_range_succ, ← ih, shiftQ, shiftQ, Complex.cpow_natCast, Complex.cpow_natCast]
    have h2 : s / h + 1 - (N : ℂ) = (s / h - N) + 1 := by ring
    have h3 : s / h + 1 - ((N + 1 : ℕ) : ℂ) = s / h - N := by push_cast; ring
    rw [h2, h3]
    rcases eq_or_ne (s / h - N) 0 with h4 | h4
    · have h5 : s - N * h = 0 := by
        have : s / h = N := sub_eq_zero.1 h4
        rw [div_eq_iff hh'] at this
        rw [this, sub_self]
      rw [h4, h5, Complex.Gamma_zero, div_zero, mul_zero]
    · rw [Complex.Gamma_add_one _ h4]
      have h5 : s - N * h = h * (s / h - N) := by field_simp
      rw [h5, pow_succ]
      generalize s / (h : ℂ) - N = x at *
      by_cases h6 : Complex.Gamma x = 0
      · rw [h6]; simp
      · field_simp

/-- Eq. (25), right: `R_{-N,h}(s) = 1/∏_{k=1}^N (s + kh)`, off the poles of the numerator. -/
theorem shiftQ_neg_nat (hh : 0 < h) (N : ℕ) (hs : ∀ m : ℕ, s ≠ -((m + 1) * h)) :
    shiftQ h (-N) s = 1 / ∏ k ∈ range N, (s + (k + 1) * h) := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have h1 : ∀ m : ℕ, s / h + 1 ≠ -m := fun m => ne_pole hh hs
  induction N with
  | zero => simpa using shiftQ_nat hh 0 hs
  | succ N ih =>
    have h5 : s + ((N : ℂ) + 1) * h ≠ 0 := fun h6 => hs N (by linear_combination h6)
    have h2 : s / h + 1 - -(N : ℂ) ≠ 0 := by
      intro h6; exact h1 N (by linear_combination h6)
    have h3 : s / h + 1 - -((N + 1 : ℕ) : ℂ) = (s / h + 1 - -(N : ℂ)) + 1 := by push_cast; ring
    have h4 : (h : ℂ) ^ (-((N + 1 : ℕ) : ℂ)) = (h : ℂ) ^ (-(N : ℂ)) * (h : ℂ)⁻¹ := by
      rw [Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_natCast, Complex.cpow_natCast, pow_succ,
        mul_inv]
    have h7 : s + ((N : ℂ) + 1) * h = h * (s / h + 1 - -(N : ℂ)) := by field_simp; ring
    rw [prod_range_succ, one_div, mul_inv, ← one_div, ← ih, shiftQ, shiftQ, h3, h4,
      Complex.Gamma_add_one _ h2, h7]
    field_simp

/-- The set of points used above is codiscrete. -/
lemma eventually_ne_pole (hh : 0 < h) :
    ∀ᶠ s : ℂ in codiscrete ℂ, ∀ m : ℕ, s ≠ -((m + 1) * h) := by
  refine eventually_codiscrete_iff_forall_eventually_nhdsNE.2 fun z => ?_
  filter_upwards [eventually_invG_ne_zero hh 0 z] with s hs m hm
  exact hs ((invG_eq_zero_iff hh).2 ⟨m, by rw [hm]; ring⟩)

/-- The polynomial `∏_{j<N} (X - jh)`. -/
noncomputable def shiftPoly (h : ℝ) (N : ℕ) : ℂ[X] := ∏ j ∈ range N, (X - C ((j : ℂ) * h))

lemma shiftPoly_eval (h : ℝ) (N : ℕ) (s : ℂ) :
    (shiftPoly h N).eval s = ∏ j ∈ range N, (s - j * h) := by
  rw [shiftPoly, eval_prod]; simp

lemma shiftPoly_natDegree (h : ℝ) (N : ℕ) : (shiftPoly h N).natDegree = N := by
  rw [shiftPoly, natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]

/-- Eq. (25), left, as an identity of meromorphic functions. -/
theorem shiftQ_nat_eq (hh : 0 < h) (N : ℕ) :
    shiftQ h N =ᶠ[codiscrete ℂ] fun s => (shiftPoly h N).eval s := by
  filter_upwards [eventually_ne_pole hh] with s hs
  rw [shiftQ_nat hh N hs, shiftPoly_eval]

/-- Eq. (25), right, as an identity of meromorphic functions. -/
theorem shiftQ_neg_nat_eq (hh : 0 < h) (N : ℕ) :
    shiftQ h (-N) =ᶠ[codiscrete ℂ] fun s => 1 / ∏ k ∈ range N, (s + (k + 1) * h) := by
  filter_upwards [eventually_ne_pole hh] with s hs
  exact shiftQ_neg_nat hh N hs

lemma IsPolynomial.isRational {f : ℂ → ℂ} (hf : IsPolynomial f) : IsRational f := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p, 1, one_ne_zero, by simpa using hp⟩

/-- Theorem 5.1: the shift quotient is a rational function of `s` if and only if `r ∈ ℤ`. -/
theorem shiftQ_rational_iff (hh : 0 < h) : IsRational (shiftQ h r) ↔ ∃ n : ℤ, r = n := by
  constructor
  · intro h1
    by_contra! h2
    exact (shiftQ_infinite hh h2).1 h1.finite_poles
  · rintro ⟨n, rfl⟩
    obtain ⟨N, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact IsPolynomial.isRational ⟨shiftPoly h N, by exact_mod_cast shiftQ_nat_eq hh N⟩
    · refine ⟨1, ∏ k ∈ range N, (X + C (((k : ℂ) + 1) * h)),
        prod_ne_zero_iff.2 fun k _ => (monic_X_add_C _).ne_zero, ?_⟩
      have h1 := shiftQ_neg_nat_eq hh N
      rw [Int.cast_neg, Int.cast_natCast]
      refine h1.trans (Eventually.of_forall fun s => ?_)
      simp [eval_prod]

/-- Theorem 5.1: the shift quotient is a polynomial in `s` if and only if `r ∈ ℤ_{≥0}`. -/
theorem shiftQ_polynomial_iff (hh : 0 < h) : IsPolynomial (shiftQ h r) ↔ ∃ N : ℕ, r = N := by
  constructor
  · intro h1
    obtain ⟨n, rfl⟩ := (shiftQ_rational_iff hh).1 h1.isRational
    obtain ⟨N, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact ⟨N, by simp⟩
    · rcases N.eq_zero_or_pos with rfl | hN
      · exact ⟨0, by simp⟩
      · exfalso
        obtain ⟨p, hp⟩ := h1
        rw [Int.cast_neg, Int.cast_natCast] at hp
        -- `p(s) ∏ (s + kh) = 1` off a discrete set, but the left side vanishes at `s = -h`
        have h2 : ∀ᶠ s in 𝓝[≠] (-(h : ℂ)),
            p.eval s * ∏ k ∈ range N, (s + ((k : ℂ) + 1) * h) = 1 := by
          have h3 := ((shiftQ_neg_nat_eq hh N).symm.trans hp).and (eventually_ne_pole hh)
          filter_upwards [h3.filter_mono (nhdsNE_le_codiscrete _)] with s ⟨h4, h5⟩
          rw [← h4, one_div, inv_mul_cancel₀]
          refine prod_ne_zero_iff.2 fun k _ h6 => h5 k ?_
          linear_combination h6
        have h3 : Tendsto (fun s : ℂ => p.eval s * ∏ k ∈ range N, (s + ((k : ℂ) + 1) * h))
            (𝓝[≠] (-(h : ℂ)))
            (𝓝 (p.eval (-(h : ℂ)) * ∏ k ∈ range N, (-(h : ℂ) + ((k : ℂ) + 1) * h))) :=
          (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
        have h4 := tendsto_nhds_unique (h3.congr' h2) tendsto_const_nhds
        rw [prod_eq_zero (mem_range.2 hN) (by simp), mul_zero] at h4
        exact zero_ne_one h4
  · rintro ⟨N, rfl⟩
    exact ⟨shiftPoly h N, shiftQ_nat_eq hh N⟩

/-! ### Proposition 6.1 -/

/-- Proposition 6.1: if a nonzero polynomial `b` satisfies `b(u) = c R_{r,h}(au + β)` as
meromorphic functions of `u`, with `a, c ≠ 0`, then `r` is a natural number `N` and `deg b = N`. The
hypothesis `b ≠ 0` of the paper is not needed. Corollary 6.2 is the case where `b` is the
Bernstein--Sato polynomial of a polynomial. -/
theorem bernstein_quotient (hh : 0 < h) {b : ℂ[X]} {a c β : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
    (H : (fun u => b.eval u) =ᶠ[codiscrete ℂ] fun u => c * shiftQ h r (a * u + β)) :
    ∃ N : ℕ, r = N ∧ b.natDegree = N := by
  -- an affine substitution carries punctured neighborhoods to punctured neighborhoods
  have haff : ∀ (a' β' z : ℂ), a' ≠ 0 →
      Tendsto (fun u : ℂ => a' * u + β') (𝓝[≠] z) (𝓝[≠] (a' * z + β')) := fun a' β' z h1 =>
    tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto (by fun_prop) z).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun u hu h2 =>
        hu (mul_left_cancel₀ h1 (add_right_cancel h2))⟩
  have h1 : IsPolynomial (shiftQ h r) := by
    refine ⟨C c⁻¹ * b.comp (C a⁻¹ * X + C (-(a⁻¹ * β))), ?_⟩
    refine eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.2 fun z => ?_
    have h2 := (haff a⁻¹ (-(a⁻¹ * β)) z (inv_ne_zero ha)).eventually
      (H.filter_mono (nhdsNE_le_codiscrete _))
    filter_upwards [h2] with s hs
    have h3 : a * (a⁻¹ * s + -(a⁻¹ * β)) + β = s := by field_simp; ring
    rw [h3] at hs
    simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X]
    rw [hs, inv_mul_cancel_left₀ hc]
  obtain ⟨N, rfl⟩ := (shiftQ_polynomial_iff hh).1 h1
  refine ⟨N, rfl, ?_⟩
  have h2 : b = C c * (shiftPoly h N).comp (C a * X + C β) := by
    have : NeBot (codiscrete ℂ) := NeBot.mono inferInstance (nhdsNE_le_codiscrete 0)
    refine Polynomial.eq_of_infinite_eval_eq _ _ (frequently_cofinite_iff_infinite.1
      (Frequently.filter_mono (Eventually.frequently ?_) codiscrete_le_cofinite))
    refine eventually_codiscrete_iff_forall_eventually_nhdsNE.2 fun z => ?_
    filter_upwards [H.filter_mono (nhdsNE_le_codiscrete z), (haff a β z ha).eventually
      ((shiftQ_nat_eq hh N).filter_mono (nhdsNE_le_codiscrete _))] with u h3 h4
    rw [h3, h4]
    simp
  rw [h2, natDegree_C_mul hc, natDegree_comp, shiftPoly_natDegree, natDegree_linear ha, mul_one]

/-- Eq. (26): the polynomial `b(s) = ∏_{j<N} (s + 1 + jh)`, for `h = d/2` the `b`-function of the
determinant of a simple Euclidean Jordan algebra of rank `N` and multiplicity `d`. -/
noncomputable def detBPoly (h : ℝ) (N : ℕ) : ℂ[X] := ∏ j ∈ range N, (X + C (1 + (j : ℂ) * h))

/-- Eq. (27): `b(s) = (-1)^N R_{N,h}(-s - 1)`. So eq. (28) holds for this `b` with `r = N`,
`a = β = -1` and `c = (-1)^N`, and the hypothesis of Proposition 6.1 can be satisfied at every
integer `N ≥ 0`. -/
theorem detBPoly_eq (hh : 0 < h) (N : ℕ) :
    (fun s => (detBPoly h N).eval s) =ᶠ[codiscrete ℂ]
      fun s => (-1) ^ N * shiftQ h N (-1 * s + -1) := by
  refine eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.2 fun z => ?_
  have h1 : Tendsto (fun s : ℂ => -1 * s + -1) (𝓝[≠] z) (𝓝[≠] (-1 * z + -1)) :=
    tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto (by fun_prop) z).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun u hu h2 => hu (by
        have h3 : -1 * u + -1 = -1 * z + -1 := h2
        have h4 : u = z := by linear_combination -h3
        exact h4)⟩
  filter_upwards [h1.eventually ((shiftQ_nat_eq hh N).filter_mono (nhdsNE_le_codiscrete _))]
    with s hs
  rw [hs, shiftPoly_eval, detBPoly, eval_prod]
  have h2 : ((-1 : ℂ)) ^ N = ∏ _j ∈ range N, (-1 : ℂ) := by simp
  rw [h2, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  simp only [eval_add, eval_X, eval_C]
  ring

/-- The values of eq. (26) in Section 6: `(s + 1)(s + 5)(s + 9)` for the Albert algebra, where
`(N, d) = (3, 8)`, and `(s + 1)(s + 4)(s + 7)` for the formal step `d = 6`. -/
theorem detBPoly_eval_three (s : ℂ) :
    (detBPoly 4 3).eval s = (s + 1) * (s + 5) * (s + 9) ∧
      (detBPoly 3 3).eval s = (s + 1) * (s + 4) * (s + 7) := by
  constructor <;>
  · simp only [detBPoly, prod_range_succ, prod_range_zero, eval_mul, eval_add, eval_X, eval_C,
      one_mul]
    push_cast
    ring

/-- Corollary 12.1 (ii): for real `r ∉ ℤ_{≥0}` the shift quotient admits no polynomial datum
affine-compatible with it in the sense of eq. (28). -/
theorem no_bernstein_datum (hh : 0 < h) {r : ℝ} (hr : ∀ N : ℕ, r ≠ N) (b : ℂ[X]) {a c β : ℂ}
    (ha : a ≠ 0) (hc : c ≠ 0) :
    ¬ (fun u => b.eval u) =ᶠ[codiscrete ℂ] fun u => c * shiftQ h r (a * u + β) := fun H => by
  obtain ⟨N, h1, -⟩ := bernstein_quotient hh ha hc H
  exact hr N (by exact_mod_cast h1)

end GindikinRank
