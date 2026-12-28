/-
"The Barnes--Gindikin Symbol at Fractional Rank", Definition 2.2 and Theorems 3.1, 4.1, 4.2, 4.3.

The symbol is `𝒢_h(r, s) = (2π)^{A_h(r)} B_h(s + h - rh)/B_h(s + h)`, with the Barnes factor `B_h`
of `GindikinRank.BarnesFactor`. The functional equations are proved as identities of values at the
points where no factor is on the lattice `-(ℤ≥0 + hℤ≥0)`, the divisor of `1/B_h`. These points are
dense, so the equations determine the identities of meromorphic functions in the paper.
-/
import GindikinRank.BarnesFactor
import GindikinRank.ShiftQuotient
import Mathlib.Analysis.Normed.Module.Connected

namespace GindikinRank

open Finset Function Filter Topology Complex

variable {h : ℝ} {r q s : ℂ}

lemma countable_offLattice_compl (h : ℝ) : {a : ℂ | ¬ OffLattice h a}.Countable := by
  refine (Set.countable_range fun p : ℕ × ℕ => (-(p.1 + p.2 * h) : ℂ)).mono fun a ha => ?_
  rw [Set.mem_ofPred_eq, OffLattice] at ha
  push Not at ha
  obtain ⟨m, n, h1⟩ := ha
  exact ⟨(m, n), h1.symm⟩

/-- Near every point there is an `x` with `f(x)` off the lattice, for injective `f`. -/
lemma exists_offLattice_near {f : ℂ → ℂ} (hf : Injective f) (x₀ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, dist x x₀ < ε ∧ OffLattice h (f x) := by
  obtain ⟨x, hx, hx'⟩ := Metric.dense_iff.1
    (((countable_offLattice_compl h).preimage hf).dense_compl ℂ) x₀ ε hε
  exact ⟨x, hx, not_not.1 hx'⟩

lemma offLattice_of_re_pos (hh : 0 < h) {a : ℂ} (ha : 0 < a.re) : OffLattice h a := by
  intro m n h1
  rw [h1, neg_re, re_add_nat, natCast_re] at ha
  have : 0 ≤ (m : ℝ) + n * h := by positivity
  linarith

/-- The points `s` with `s + c` off the lattice form a codiscrete set. -/
lemma offLattice_add_mem_codiscrete (hh : 0 < h) (c : ℂ) :
    ∀ᶠ s in codiscrete ℂ, OffLattice h (s + c) := by
  have h1 : {s | OffLattice h (s + c)} = (fun s => barnesE h (s + c)) ⁻¹' {0}ᶜ := by
    ext a; exact (barnesE_ne_zero_iff hh).symm
  rw [Filter.Eventually, h1]
  refine (((differentiable_barnesE hh).comp (differentiable_id.add_const c)).differentiableOn
    |>.analyticOnNhd isOpen_univ).preimage_zero_mem_codiscrete (x := 1 - c) ?_
  simp only [sub_add_cancel]
  rw [barnesE_eq_exp hh (by simp)]
  exact exp_ne_zero _

/-- The cone exponent `A_h(r) = r/2 + hr(r - 1)/2`, eq. (8). -/
noncomputable def coneExp (h : ℝ) (r : ℂ) : ℂ := r / 2 + h * r * (r - 1) / 2

/-- Definition 2.2, eq. (9): the Barnes--Gindikin symbol
`𝒢_h(r, s) = (2π)^{A_h(r)} B_h(s + h - rh)/B_h(s + h)`. -/
noncomputable def symbol (h : ℝ) (r s : ℂ) : ℂ :=
  (2 * Real.pi : ℂ) ^ coneExp h r * (barnesB h (s + h - r * h) / barnesB h (s + h))

lemma two_pi_ne_zero' : (2 * Real.pi : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)

lemma two_pi_cpow_half : (2 * Real.pi : ℂ) ^ (1 / 2 : ℂ) = Real.sqrt (2 * Real.pi) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
  push_cast; rfl

lemma two_pi_cpow_ne_zero {z : ℂ} : (2 * Real.pi : ℂ) ^ z ≠ 0 := by simp [cpow_eq_zero_iff]

/-- Eq. (18): `A_h(r + q) = A_h(r) + A_h(q) + hrq`. -/
theorem coneExp_add (h : ℝ) (r q : ℂ) :
    coneExp h (r + q) = coneExp h r + coneExp h q + h * r * q := by
  rw [coneExp, coneExp, coneExp]; ring

lemma symbol_eq_div (h : ℝ) (r s : ℂ) : symbol h r s =
    (2 * Real.pi : ℂ) ^ coneExp h r * barnesE h (s + h) / barnesE h (s + h - r * h) := by
  rw [symbol, barnesB, barnesB]; simp only [div_eq_mul_inv, inv_inv]; ring

lemma differentiable_coneExp (h : ℝ) : Differentiable ℂ (coneExp h) := by
  unfold coneExp; fun_prop

lemma differentiable_two_pi_cpow (h : ℝ) :
    Differentiable ℂ fun r => (2 * Real.pi : ℂ) ^ coneExp h r := fun r =>
  (differentiable_coneExp h r).const_cpow (.inl two_pi_ne_zero')

/-- Definition 2.2: `𝒢_h` is meromorphic on `ℂ²`. It is the quotient of two entire functions of
`(r, s)`, and the denominator is not zero on a dense set. -/
theorem symbol_meromorphic (hh : 0 < h) : ∃ P Q : ℂ × ℂ → ℂ, Differentiable ℂ P ∧
    Differentiable ℂ Q ∧ Dense {p | Q p ≠ 0} ∧ ∀ r s, symbol h r s = P (r, s) / Q (r, s) := by
  refine ⟨fun p => (2 * Real.pi : ℂ) ^ coneExp h p.1 * barnesE h (p.2 + h),
    fun p => barnesE h (p.2 + h - p.1 * h), ?_, ?_, ?_, symbol_eq_div h⟩
  · exact ((differentiable_two_pi_cpow h).comp differentiable_fst).mul
      ((differentiable_barnesE hh).comp (differentiable_snd.add_const _))
  · exact (differentiable_barnesE hh).comp
      ((differentiable_snd.add_const _).sub (differentiable_fst.mul_const _))
  · rw [Metric.dense_iff]
    rintro ⟨r₀, s₀⟩ ε hε
    obtain ⟨s, hs, hs'⟩ := exists_offLattice_near (h := h) (f := fun s : ℂ => s + h - r₀ * h)
      (fun x y hxy => by simpa using hxy) s₀ hε
    refine ⟨(r₀, s), ?_, (barnesE_ne_zero_iff hh).2 hs'⟩
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]
    exact max_lt hε hs

/-- `𝒢_h(r, ·)` is meromorphic on `ℂ` for every `r`. -/
theorem symbol_meromorphic_snd (hh : 0 < h) (r s : ℂ) : MeromorphicAt (symbol h r) s := by
  have h1 : ∀ c : ℂ, MeromorphicAt (fun s => barnesE h (s + c)) s := fun c =>
    (((differentiable_barnesE hh).comp (differentiable_id.add_const c)).differentiableOn
      |>.analyticOnNhd isOpen_univ s (Set.mem_univ s)).meromorphicAt
  refine (((MeromorphicAt.const ((2 * Real.pi : ℂ) ^ coneExp h r) s).mul (h1 h)).div
    (h1 (h - r * h))).congr (Eventually.of_forall fun s => ?_)
  simp only [Pi.mul_apply, Pi.div_apply]
  rw [symbol_eq_div, ← add_sub_assoc]

/-- Definition 2.2, eq. (10): `log 𝒢_h(r, s) = F_h(s + h - rh) - F_h(s + h) + A_h(r) log 2π` is a
logarithm of the symbol, where both arguments of `F_h` have positive real part. -/
theorem symbol_eq_exp (hh : 0 < h) (h1 : 0 < (s + h - r * h).re) (h2 : 0 < (s + h).re) :
    symbol h r s = exp (barnesF h (s + h - r * h) - barnesF h (s + h) +
      coneExp h r * Real.log (2 * Real.pi)) := by
  rw [symbol, barnesB_eq_exp hh h1, barnesB_eq_exp hh h2, ← exp_sub,
    cpow_def_of_ne_zero two_pi_ne_zero', ← exp_add]
  congr 1
  have : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [this, ← ofReal_log (by positivity)]
  ring

/-- Definition 2.2, eq. (6): the regularized descending interval
`Reg ∑_{j=0}^{r-1} log Γ(s - jh) = F_h(s + h - rh) - F_h(s + h) + (r/2) log 2π`. It is used only if
`s + h - rh` and `s + h` have a positive real part, where `barnesF` is `F_h`. -/
noncomputable def regInterval (h : ℝ) (r s : ℂ) : ℂ :=
  barnesF h (s + h - r * h) - barnesF h (s + h) + r / 2 * Real.log (2 * Real.pi)

/-- At an integral rank `N` and a real `s > (N - 1)h` the regularized interval is the sum
`∑_{j < N} log Γ(s - jh)`. -/
theorem regInterval_nat (hh : 0 < h) (N : ℕ) {x : ℝ} (hx : 0 < x + h - N * h) :
    regInterval h N x = ∑ j ∈ range N, (Real.log (Real.Gamma (x - j * h)) : ℂ) := by
  induction N with
  | zero => simp [regInterval]
  | succ N ih =>
    push_cast at hx
    have h1 : 0 < x + h - N * h := by linarith
    have h2 : 0 < x - N * h := by linarith
    rw [sum_range_succ, ← ih h1]
    have h3 := barnesF_sub_h hh (a := ((x - N * h : ℝ) : ℂ)) (by simpa using h2)
    rw [lerch_ofReal h2, lerchReal_eq_add h2, lerchReal_one] at h3
    have h4 : (x : ℂ) + h - ((N + 1 : ℕ) : ℂ) * h = ((x - N * h : ℝ) : ℂ) := by push_cast; ring
    have h5 : (x : ℂ) + h - N * h = ((x - N * h : ℝ) : ℂ) + h := by push_cast; ring
    rw [regInterval, regInterval, h4, h5]
    push_cast at h3 ⊢
    linear_combination h3

/-- Eq. (6) at an integral rank `N`, for complex `s` with `Re (s - (N - 1)h) > 0`: the regularized
interval is the sum `∑_{j < N} log Γ(s - jh)`, with the branch of `log Γ` that is real for real
arguments. -/
theorem regInterval_nat_complex (hh : 0 < h) {L : ℂ → ℂ} (hL : IsLogGamma L) (N : ℕ)
    (hs : 0 < s.re + h - N * h) :
    regInterval h N s = ∑ j ∈ range N, L (s - j * h) := by
  induction N with
  | zero => simp [regInterval]
  | succ N ih =>
    push_cast at hs
    have h2 : 0 < (s - N * h).re := by
      have : (s - N * h).re = s.re - N * h := by simp
      rw [this]; linarith
    rw [sum_range_succ, ← ih (by linarith), hL.eq h2]
    have h3 := barnesF_sub_h hh h2
    have h4 : s + h - ((N + 1 : ℕ) : ℂ) * h = s - N * h := by push_cast; ring
    have h5 : s + h - (N : ℂ) * h = s - N * h + h := by ring
    rw [regInterval, regInterval, h4, h5]
    push_cast at h3 ⊢
    linear_combination h3

/-- `𝒢_h(0, s) = 1`. -/
theorem symbol_zero (hh : 0 < h) (h1 : OffLattice h (s + h)) : symbol h 0 s = 1 := by
  rw [symbol, coneExp, zero_mul, sub_zero, div_self (barnesB_ne_zero hh h1)]; simp

/-- Theorem 4.1, eq. (15): `𝒢_h(r + q, s) = (2π)^{hrq} 𝒢_h(r, s) 𝒢_h(q, s - rh)`, if the cut
`s + h - rh` is off the lattice. -/
theorem symbol_cocycle (hh : 0 < h) (h1 : OffLattice h (s + h - r * h)) :
    symbol h (r + q) s =
      (2 * Real.pi : ℂ) ^ (h * r * q) * symbol h r s * symbol h q (s - r * h) := by
  have h2 : s + h - (r + q) * h = s - r * h + h - q * h := by ring
  have h3 : s - r * h + h = s + h - r * h := by ring
  have h4 := barnesB_ne_zero hh h1
  rw [symbol, symbol, symbol, coneExp_add, cpow_add _ _ two_pi_ne_zero',
    cpow_add _ _ two_pi_ne_zero', h2, h3]
  generalize barnesB h (s + h - r * h) = x at *
  generalize barnesB h (s - r * h + h - q * h) = y at *
  field_simp

/-- Theorem 4.1, eq. (16): `𝒢_h(-r, s) 𝒢_h(r, s + rh) = (2π)^{hr²}`, if `s + h` and `s + h + rh` are
off the lattice. -/
theorem symbol_reflection (hh : 0 < h) (h1 : OffLattice h (s + h))
    (h2 : OffLattice h (s + h + r * h)) :
    symbol h (-r) s * symbol h r (s + r * h) = (2 * Real.pi : ℂ) ^ (h * r ^ 2) := by
  have h3 : s + h - -r * h = s + h + r * h := by ring
  have h4 : s + r * h + h - r * h = s + h := by ring
  have h5 : s + r * h + h = s + h + r * h := by ring
  have h6 : (h : ℂ) * r ^ 2 = coneExp h (-r) + coneExp h r := by rw [coneExp, coneExp]; ring
  have h7 := barnesB_ne_zero hh h1
  have h8 := barnesB_ne_zero hh h2
  rw [symbol, symbol, h3, h4, h5, h6, cpow_add _ _ two_pi_ne_zero']
  field_simp

/-- If `s + h` is on the lattice, a pole of `B_h`, then `𝒢_h(r, s) = 0`. If `s + h - rh` is on the
lattice too, this is only the value that Lean gives to a quotient of two poles: the symbol of the
paper is `1` at `r = 0`. -/
theorem symbol_eq_zero (hh : 0 < h) (h1 : ¬ OffLattice h (s + h)) (r : ℂ) : symbol h r s = 0 := by
  rw [symbol_eq_div, not_not.1 (mt (barnesE_ne_zero_iff hh).1 h1), mul_zero, zero_div]

lemma symbol_ne_zero (hh : 0 < h) (h1 : OffLattice h (s + h - r * h)) (h2 : OffLattice h (s + h)) :
    symbol h r s ≠ 0 :=
  mul_ne_zero two_pi_cpow_ne_zero
    (div_ne_zero (barnesB_ne_zero hh h1) (barnesB_ne_zero hh h2))

/-- Theorem 4.2, eq. (20): `𝒢_h(r + 1, s)/𝒢_h(r, s) = (2π)^{hr} Γ(s - rh)`. -/
theorem symbol_rank_shift (hh : 0 < h) (h1 : OffLattice h (s - r * h)) (h2 : OffLattice h (s + h)) :
    symbol h (r + 1) s / symbol h r s = (2 * Real.pi : ℂ) ^ (h * r) * Gamma (s - r * h) := by
  have h3 : s + h - (r + 1) * h = s - r * h := by ring
  have h4 : s + h - r * h = s - r * h + h := by ring
  have h5 : coneExp h (r + 1) = coneExp h r + (h * r + 1 / 2) := by
    rw [coneExp, coneExp]; ring
  have h6 := barnesB_ne_zero hh h2
  have h7 := barnesB_ne_zero hh h1.add_h
  have h8 := two_pi_cpow_ne_zero (z := coneExp h r)
  rw [symbol, symbol, h3, h4, barnesB_step_h hh (s - r * h), h5, cpow_add _ _ two_pi_ne_zero',
    cpow_add _ _ two_pi_ne_zero', two_pi_cpow_half]
  have := sqrt_two_pi_ne_zero
  generalize barnesB h (s - r * h + h) = x at *
  generalize Gamma (s - r * h) = y at *
  field_simp

/-- Theorem 4.2, eq. (19): `𝒢_h(r, s + 1)/𝒢_h(r, s) = R_{r,h}(s)`, the shift quotient. -/
theorem symbol_spectral_shift (hh : 0 < h) (h1 : OffLattice h (s + h - r * h))
    (h2 : OffLattice h (s + h)) : symbol h r (s + 1) / symbol h r s = shiftQ h r s := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have h3 : s + 1 + h - r * h = s + h - r * h + 1 := by ring
  have h4 : s + 1 + h = s + h + 1 := by ring
  have h5 := barnesB_ne_zero hh h2.add_one
  have h6 := barnesB_ne_zero hh h1.add_one
  have h7 := two_pi_cpow_ne_zero (z := coneExp h r)
  have h8 : (s + h) / h - 1 / 2 = r + ((s + h - r * h) / h - 1 / 2) := by field_simp; ring
  have h9 : (s + h) / h = s / h + 1 := by field_simp
  have h10 : (s + h - r * h) / h = s / h + 1 - r := by field_simp
  have h11 : (h : ℂ) ^ ((s + h - r * h) / h - 1 / 2) ≠ 0 := by simp [cpow_eq_zero_iff, hh']
  have h12 := h1.gamma_div_ne_zero hh
  have h13 := h2.gamma_div_ne_zero hh
  have h14 := sqrt_two_pi_ne_zero
  rw [symbol, symbol, h3, h4, barnesB_step_one hh (s + h - r * h), barnesB_step_one hh (s + h), h8,
    cpow_add _ _ hh', shiftQ, ← h10, ← h9]
  generalize barnesB h (s + h - r * h + 1) = x at *
  generalize barnesB h (s + h + 1) = y at *
  generalize Gamma ((s + h - r * h) / h) = z at *
  generalize Gamma ((s + h) / h) = w at *
  generalize (h : ℂ) ^ ((s + h - r * h) / h - 1 / 2) = v at *
  field_simp

/-- Theorem 4.2, the compatibility `R_{r+1,h}(s)/R_{r,h}(s) = s - rh`, off the poles of the Gamma
functions. -/
theorem shiftQ_compat (hh : 0 < h) (h1 : ∀ m : ℕ, s / h + 1 ≠ -m)
    (h2 : ∀ m : ℕ, s / h - r ≠ -m) : shiftQ h (r + 1) s / shiftQ h r s = s - r * h := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have h3 : s / h - r ≠ 0 := by simpa using h2 0
  have h4 : s / h + 1 - (r + 1) = s / h - r := by ring
  have h5 : s / h + 1 - r = s / h - r + 1 := by ring
  have h6 := Gamma_ne_zero h1
  have h7 := Gamma_ne_zero h2
  have h8 : (h : ℂ) ^ r ≠ 0 := by simp [cpow_eq_zero_iff, hh']
  rw [shiftQ, shiftQ, h4, h5, Gamma_add_one _ h3, cpow_add _ _ hh', cpow_one]
  have h9 : s - r * h = h * (s / h - r) := by field_simp
  rw [h9]
  generalize s / h - r = x at *
  generalize s / h + 1 = y at *
  field_simp

/-- Theorem 3.1, eq. (11): `𝒢_h(N, s) = (2π)^{hN(N-1)/2} ∏_{j<N} Γ(s - jh)` for `N ∈ ℕ`. -/
theorem symbol_nat (hh : 0 < h) (N : ℕ) (h1 : OffLattice h (s + h - N * h)) :
    symbol h N s =
      (2 * Real.pi : ℂ) ^ (h * N * (N - 1) / 2 : ℂ) * ∏ j ∈ range N, Gamma (s - j * h) := by
  induction N with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_zero] at h1
    rw [Nat.cast_zero, symbol_zero hh h1]; simp
  | succ N ih =>
    have h2 : s + h - ((N + 1 : ℕ) : ℂ) * h = s - N * h := by push_cast; ring
    rw [h2] at h1
    have h3 : s + h - N * h = s - N * h + h := by ring
    have h4 : ∀ n : ℕ, OffLattice h (s - N * h + n * h) := fun n => by
      induction n with
      | zero => simpa using h1
      | succ n ih =>
        have := ih.add_h
        have h5 : s - N * h + n * h + h = s - N * h + ((n + 1 : ℕ) : ℂ) * h := by push_cast; ring
        rwa [h5] at this
    have h5 : OffLattice h (s + h) := by
      have := h4 (N + 1)
      have h6 : s - N * h + ((N + 1 : ℕ) : ℂ) * h = s + h := by push_cast; ring
      rwa [h6] at this
    have h6 : OffLattice h (s + h - N * h) := by rw [h3]; exact h1.add_h
    have h7 := symbol_rank_shift hh h1 h5
    rw [div_eq_iff (symbol_ne_zero hh h6 h5), ih h6] at h7
    rw [Nat.cast_succ, h7, prod_range_succ]
    have h8 : (h : ℂ) * (N + 1) * (N + 1 - 1) / 2 = h * N + h * N * (N - 1) / 2 := by ring
    rw [h8, cpow_add _ _ two_pi_ne_zero']
    ring

/-! ### Identities of meromorphic functions of `s`

Two meromorphic functions on `ℂ` are equal if they agree off a closed discrete set. -/

/-- Theorem 3.1 as an identity of meromorphic functions of `s`. -/
theorem symbol_nat_meromorphic (hh : 0 < h) (N : ℕ) :
    symbol h N =ᶠ[codiscrete ℂ] fun s =>
      (2 * Real.pi : ℂ) ^ (h * N * (N - 1) / 2 : ℂ) * ∏ j ∈ range N, Gamma (s - j * h) := by
  filter_upwards [offLattice_add_mem_codiscrete hh (h - N * h)] with s h1
  exact symbol_nat hh N (by rwa [add_sub_assoc])

/-- Theorem 4.2, eq. (19), as an identity of meromorphic functions of `s`. -/
theorem symbol_spectral_shift_meromorphic (hh : 0 < h) (r : ℂ) :
    (fun s => symbol h r (s + 1)) =ᶠ[codiscrete ℂ] fun s => shiftQ h r s * symbol h r s := by
  filter_upwards [offLattice_add_mem_codiscrete hh (h - r * h),
    offLattice_add_mem_codiscrete hh h] with s h1 h2
  rw [← add_sub_assoc] at h1
  rw [← symbol_spectral_shift hh h1 h2, div_mul_cancel₀ _ (symbol_ne_zero hh h1 h2)]

/-! ### Reciprocal steps -/

/-- Theorem 4.3, eq. (24):
`𝒢_h(r, s) = (2π)^{(1-h)r} h^{rs + r(h-1)/2 - hr²/2} 𝒢_{1/h}(hr, s/h + 1 - 1/h)`, for all `r`, `s`.
The value of either side at a pole is `0` in Lean. -/
theorem symbol_duality (hh : 0 < h) (r s : ℂ) :
    symbol h r s = (2 * Real.pi : ℂ) ^ ((1 - h) * r : ℂ) *
      (h : ℂ) ^ (r * s + r * (h - 1) / 2 - h * r ^ 2 / 2 : ℂ) *
      symbol h⁻¹ (h * r) (s / h + 1 - 1 / h) := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have h1 : s / h + 1 - 1 / h + ((h⁻¹ : ℝ) : ℂ) = (s + h) / h := by push_cast; field_simp; ring
  have h2 : (s + h) / h - h * r * ((h⁻¹ : ℝ) : ℂ) = (s + h - r * h) / h := by
    push_cast; field_simp
  have h3 : coneExp h r = (1 - h) * r + coneExp h⁻¹ (h * r) := by
    rw [coneExp, coneExp]; push_cast; field_simp; ring
  have h4 : barnesQ h (s + h) = (r * s + r * (h - 1) / 2 - h * r ^ 2 / 2) +
      barnesQ h (s + h - r * h) := by
    rw [barnesQ, barnesQ]; field_simp; ring
  have h5 : (h : ℂ) ^ barnesQ h (s + h - r * h) ≠ 0 := by simp [cpow_eq_zero_iff, hh']
  rw [symbol_eq_div, symbol_eq_div, h1, h2, barnesE_duality hh (s + h),
    barnesE_duality hh (s + h - r * h), h3, h4, cpow_add _ _ two_pi_ne_zero', cpow_add _ _ hh']
  rcases eq_or_ne (barnesE h⁻¹ ((s + h - r * h) / h)) 0 with h6 | h6
  · rw [h6]; simp
  · generalize (h : ℂ) ^ barnesQ h (s + h - r * h) = u at *
    generalize barnesE h⁻¹ ((s + h - r * h) / h) = v at *
    field_simp

end GindikinRank
