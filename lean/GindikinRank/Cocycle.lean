/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 7.2: Lemma 7.1 (an entire additive
cocycle is a coboundary) and Lemma 7.2 (an entire multiplicative cocycle has an entire logarithm).

The proofs differ from the paper. For Lemma 7.1 the paper differentiates the cocycle equation. Here
`φ(s) = E(s/h, s)`, and the cocycle equation at `q = (s - rh)/h` is already the claim. For Lemma 7.2
the paper takes a primitive of `dH/H` on `ℂ²`. Here `Φ(s) = H(s/h, s)` is entire without zeros and
satisfies `H(r, s) Φ(s - rh) = Φ(s)`, so a logarithm of the one-variable function `Φ` is enough.
-/
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace GindikinRank

open Function Complex

variable {h : ℝ} {E H : ℂ → ℂ → ℂ}

/-- The additive cocycle equation (31): `E(r + q, s) = E(r, s) + E(q, s - rh)` and `E(0, s) = 0`. -/
structure IsAddCocycle (h : ℝ) (E : ℂ → ℂ → ℂ) : Prop where
  add : ∀ r q s, E (r + q) s = E r s + E q (s - r * h)
  zero : ∀ s, E 0 s = 0

/-- The multiplicative cocycle equation (32): `H(r + q, s) = H(r, s) H(q, s - rh)` and
`H(0, s) = 1`. -/
structure IsMulCocycle (h : ℝ) (H : ℂ → ℂ → ℂ) : Prop where
  mul : ∀ r q s, H (r + q) s = H r s * H q (s - r * h)
  one : ∀ s, H 0 s = 1

/-- A coboundary is an additive cocycle. -/
lemma isAddCocycle_coboundary (h : ℝ) (φ : ℂ → ℂ) :
    IsAddCocycle h fun r s => φ s - φ (s - r * h) where
  add r q s := by
    have : s - (r + q) * h = s - r * h - q * h := by ring
    simp only [this]; ring
  zero s := by simp

/-- Lemma 7.1: an entire solution `E` of (31) is `φ(s) - φ(s - rh)` with an entire `φ`, and `φ` is
unique up to an additive constant. (The step `h` is positive in the paper; `h ≠ 0` is enough.) -/
theorem add_cocycle_classification (hh : h ≠ 0) (hE : Differentiable ℂ (uncurry E))
    (hc : IsAddCocycle h E) :
    ∃ φ : ℂ → ℂ, Differentiable ℂ φ ∧ (∀ r s, E r s = φ s - φ (s - r * h)) ∧
      ∀ φ' : ℂ → ℂ, (∀ r s, E r s = φ' s - φ' (s - r * h)) → ∃ c, ∀ s, φ' s = φ s + c := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh
  have key : ∀ r s, E r s = E (s / h) s - E ((s - r * h) / h) (s - r * h) := fun r s => by
    have h1 := hc.add r ((s - r * h) / h) s
    have h2 : r + (s - r * h) / h = s / h := by field_simp; ring
    rw [h2] at h1
    rw [h1]; ring
  refine ⟨fun s => E (s / h) s, ?_, key, fun φ' h1 => ⟨φ' 0 - E (0 / h) 0, fun s => ?_⟩⟩
  · exact hE.comp ((differentiable_id.div_const _).prodMk differentiable_id)
  · have h2 := key (s / h) s
    have h3 := h1 (s / h) s
    have h4 : s - s / h * h = 0 := by field_simp; ring
    rw [h4] at h2 h3
    linear_combination h2 - h3

/-- An entire function without zeros is the exponential of an entire function. -/
lemma exists_entire_log {Φ : ℂ → ℂ} (h1 : Differentiable ℂ Φ) (h2 : ∀ z, Φ z ≠ 0) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ z, Φ z = exp (L z) := by
  have h3 : Differentiable ℂ fun z => deriv Φ z / Φ z := h1.deriv.div h1 h2
  obtain ⟨L, hL⟩ := h3.isExactOn_univ
  replace hL : ∀ z, HasDerivAt L (deriv Φ z / Φ z) z := fun z => hL z trivial
  have h4 : ∀ z, HasDerivAt (fun z => Φ z * exp (-L z)) 0 z := fun z => by
    have := (h1 z).hasDerivAt.mul (hL z).neg.cexp
    convert this using 1
    field_simp [h2 z]
    ring
  have h5 : ∀ z, Φ z * exp (-L z) = Φ 0 * exp (-L 0) := fun z =>
    is_const_of_deriv_eq_zero (fun z => (h4 z).differentiableAt) (fun z => (h4 z).deriv) z 0
  refine ⟨fun z => L z + log (Φ 0 * exp (-L 0)), fun z => (hL z).differentiableAt.add_const _,
    fun z => ?_⟩
  rw [exp_add, exp_log (mul_ne_zero (h2 0) (exp_ne_zero _)), ← h5 z, mul_left_comm, ← exp_add,
    add_neg_cancel, exp_zero, mul_one]

lemma IsMulCocycle.ne_zero (hc : IsMulCocycle h H) (r s : ℂ) : H r s ≠ 0 := fun h1 => by
  have := hc.mul r (-r) s
  rw [add_neg_cancel, hc.one, h1, zero_mul] at this
  exact one_ne_zero this

/-- Lemma 7.2: an entire solution `H` of (32) is `e^E` with an entire solution `E` of (31). -/
theorem mul_cocycle_log (hh : 0 < h) (hH : Differentiable ℂ (uncurry H)) (hc : IsMulCocycle h H) :
    ∃ E : ℂ → ℂ → ℂ, Differentiable ℂ (uncurry E) ∧ IsAddCocycle h E ∧
      ∀ r s, H r s = exp (E r s) := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  obtain ⟨L, h1, h2⟩ := exists_entire_log (Φ := fun s => H (s / h) s)
    (hH.comp ((differentiable_id.div_const _).prodMk differentiable_id)) fun s => hc.ne_zero _ _
  refine ⟨fun r s => L s - L (s - r * h), ?_, isAddCocycle_coboundary h L, fun r s => ?_⟩
  · exact (h1.comp differentiable_snd).sub
      (h1.comp (differentiable_snd.sub (differentiable_fst.mul_const _)))
  · have h3 := hc.mul r ((s - r * h) / h) s
    have h4 : r + (s - r * h) / h = s / h := by field_simp; ring
    rw [h4] at h3
    rw [exp_sub, ← h2, ← h2, h3, mul_div_cancel_right₀ _ (hc.ne_zero _ _)]

end GindikinRank
