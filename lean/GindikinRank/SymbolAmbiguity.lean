/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 7 for the symbol: Theorem 7.3 (complete
fixed-step entire ambiguity), Proposition 7.4 (reciprocal covariance couples the character indices),
eq. (51) (no log-convexity in the rank) and Corollary 7.9 (uniqueness under ratio normalization).

The statements of `GindikinRank.Ambiguity` and `GindikinRank.Characters` hold for functions `G` that
are nonzero on a dense set. Here `G = 𝒢_h`.
-/
import GindikinRank.Characters
import GindikinRank.Symbol

namespace GindikinRank

open Function Filter Topology Complex

variable {h : ℝ} {r q s : ℂ}

/-- The points `(r, s)` with `𝒢_h(r, s)`, `𝒢_h(r, s + 1)`, `𝒢_h(r + 1, s)` nonzero are dense. -/
lemma dense_regularSet (hh : 0 < h) : Dense (regularSet (symbol h)) := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  rw [Metric.dense_iff]
  rintro ⟨r₀, s₀⟩ ε hε
  obtain ⟨s, hs, h3⟩ := exists_offLattice_near (h := h) (f := fun s : ℂ => s + h)
    (add_left_injective (h : ℂ)) s₀ hε
  obtain ⟨r, hr, h4⟩ := exists_offLattice_near (h := h) (f := fun r : ℂ => s - r * h)
    (fun x y hxy => mul_right_cancel₀ hh' (sub_right_injective hxy)) r₀ hε
  have h5 : OffLattice h (s + h - r * h) := by
    have := h4.add_h
    rwa [sub_add_eq_add_sub] at this
  refine ⟨(r, s), ?_, symbol_ne_zero hh h5 h3, symbol_ne_zero hh ?_ ?_, symbol_ne_zero hh ?_ h3⟩
  · rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt hr hs
  · have := h5.add_one
    rwa [show s + h - r * h + 1 = s + 1 + h - r * h by ring] at this
  · have := h3.add_one
    rwa [show s + h + 1 = s + 1 + h by ring] at this
  · rwa [show s + h - (r + 1) * h = s - r * h by ring]

/-- The points `(r, q, s)` where the three symbols of the cocycle identity are nonzero and the cut
is off the lattice are dense. -/
lemma dense_cocycleSet (hh : 0 < h) : Dense {p : ℂ × ℂ × ℂ | OffLattice h (p.2.2 + h) ∧
    OffLattice h (p.2.2 + h - p.1 * h) ∧ OffLattice h (p.2.2 + h - (p.1 + p.2.1) * h)} := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  rw [Metric.dense_iff]
  rintro ⟨r₀, q₀, s₀⟩ ε hε
  obtain ⟨s, hs, h3⟩ := exists_offLattice_near (h := h) (f := fun s : ℂ => s + h)
    (add_left_injective (h : ℂ)) s₀ hε
  obtain ⟨r, hr, h4⟩ := exists_offLattice_near (h := h) (f := fun r : ℂ => s + h - r * h)
    (fun x y hxy => mul_right_cancel₀ hh' (sub_right_injective hxy)) r₀ hε
  obtain ⟨q, hq, h5⟩ := exists_offLattice_near (h := h) (f := fun q : ℂ => s + h - (r + q) * h)
    (fun x y hxy => add_right_injective r (mul_right_cancel₀ hh' (sub_right_injective hxy))) q₀ hε
  refine ⟨(r, q, s), ?_, h3, h4, h5⟩
  rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
  exact max_lt hr (max_lt hq hs)

/-- Lemma 7.2 and Theorem 7.3 for the symbol: let `H` be entire and not identically zero, and
suppose that `𝒢_h H` satisfies the rank-addition cocycle (15) and the two unit-shift equations (19)
and (20) of the symbol, at the points where the symbols that occur are nonzero. Then
`H(r, s) = exp(2πikr + ψ(s) - ψ(s - rh))` with an integer `k` and an entire `ψ` of periods `1` and
`h`. -/
theorem symbol_ambiguity (hh : 0 < h) {H : ℂ → ℂ → ℂ} (hH : Differentiable ℂ (uncurry H))
    (h0 : ∃ r s, H r s ≠ 0)
    (hc : ∀ r q s, symbol h (r + q) s ≠ 0 → symbol h r s ≠ 0 → symbol h q (s - r * h) ≠ 0 →
      symbol h (r + q) s * H (r + q) s = (2 * Real.pi : ℂ) ^ (h * r * q) *
        (symbol h r s * H r s) * (symbol h q (s - r * h) * H q (s - r * h)))
    (hs : SameUnitShifts (symbol h) fun r s => symbol h r s * H r s) :
    ∃ (k : ℤ) (ψ : ℂ → ℂ), Differentiable ℂ ψ ∧ Periodic ψ 1 ∧ Periodic ψ h ∧
      ∀ r s, H r s = exp (ambExp h k ψ r s) := by
  refine ambiguity_mul hh hH (isMulCocycle_of_deformation
    (c := fun r q => (2 * Real.pi : ℂ) ^ (h * r * q)) hH.continuous h0 ?_ (fun r q s _ h2 _ => ?_)
    hc) (dense_regularSet hh) hs
  · refine (dense_cocycleSet hh).mono fun p hp => ⟨symbol_ne_zero hh hp.2.2 hp.1,
      symbol_ne_zero hh hp.2.1 hp.1, symbol_ne_zero hh ?_ ?_⟩
    · rw [show p.2.2 - p.1 * h + h - p.2.1 * h = p.2.2 + h - (p.1 + p.2.1) * h by ring]
      exact hp.2.2
    · rw [show p.2.2 - p.1 * h + h = p.2.2 + h - p.1 * h by ring]
      exact hp.2.1
  · refine symbol_cocycle hh ((barnesE_ne_zero_iff hh).1 fun h3 => h2 ?_)
    rw [symbol_eq_div, h3, div_zero]

/-- Theorem 7.3 for the symbol, converse: for every integer `k` and every `ψ` of periods `1` and `h`
the function `𝒢_h exp(2πikr + ψ(s) - ψ(s - rh))` satisfies the cocycle (15), the reflection (16) and
both unit-shift equations, and it has the values `𝒢_h(N, s)` at the integral ranks `N`. -/
theorem symbol_ambiguity_converse (hh : 0 < h) (k : ℤ) {ψ : ℂ → ℂ} (h1 : Periodic ψ 1)
    (h2 : Periodic ψ h) {G' : ℂ → ℂ → ℂ}
    (hG' : ∀ r s, G' r s = symbol h r s * exp (ambExp h k ψ r s)) :
    (∀ r q s, OffLattice h (s + h - r * h) →
      G' (r + q) s = (2 * Real.pi : ℂ) ^ (h * r * q) * G' r s * G' q (s - r * h)) ∧
    (∀ r s, OffLattice h (s + h) → OffLattice h (s + h + r * h) →
      G' (-r) s * G' r (s + r * h) = (2 * Real.pi : ℂ) ^ (h * r ^ 2)) ∧
    SameUnitShifts (symbol h) G' ∧ ∀ (N : ℤ) (s : ℂ), G' N s = symbol h N s := by
  obtain ⟨h3, h4, h5, h6⟩ := ambiguity_converse (k := k) h1 h2 hG'
  exact ⟨fun r q s h7 => h3 _ r q s (symbol_cocycle hh h7),
    fun r s h7 h8 => h4 _ r s (symbol_reflection hh h7 h8), h5, h6⟩

/-- Theorem 7.3 for the symbol at irrational `h`: the only deformations are the rank characters
`e^{2πikr}`. -/
theorem symbol_ambiguity_irrational (hh : 0 < h) (hi : Irrational h) {E : ℂ → ℂ → ℂ}
    (hE : Differentiable ℂ (uncurry E)) (hc : IsAddCocycle h E)
    (hs : SameUnitShifts (symbol h) fun r s => symbol h r s * exp (E r s)) :
    ∃ k : ℤ, ∀ r s, E r s = 2 * Real.pi * I * k * r :=
  ambiguity_irrational hh hi hE hc (dense_regularSet hh) hs

/-- Proposition 7.4 for the symbol: the pair `𝒢_h e^{2πikr}`, `𝒢_{1/h} e^{2πik'r'}` satisfies
eq. (24) with the same elementary cofactor if and only if `k = hk'`. -/
theorem symbol_char_couple (hh : 0 < h) {k k' : ℤ} :
    (∀ r s, symbol h r s * exp (2 * Real.pi * I * k * r) =
      (2 * Real.pi : ℂ) ^ ((1 - h) * r : ℂ) *
        (h : ℂ) ^ (r * s + r * (h - 1) / 2 - h * r ^ 2 / 2 : ℂ) *
        (symbol h⁻¹ (h * r) (s / h + 1 - 1 / h) * exp (2 * Real.pi * I * k' * (h * r)))) ↔
      (k : ℝ) = h * k' :=
  char_couple (symbol_duality hh) ((dense_regularSet hh).mono fun _ hp => hp.1)

/-- Eq. (51): at `h = 1` the values `𝒢₁(0, 10)`, `𝒢₁(1, 10)`, `𝒢₁(2, 10)` are positive, and
`log 𝒢₁(2, 10) - 2 log 𝒢₁(1, 10) + log 𝒢₁(0, 10) = log(2π/9) < 0`. So `log 𝒢₁(·, 10)` is not
convex. -/
theorem symbol_not_logConvex : ∃ g₀ g₁ g₂ : ℝ, 0 < g₀ ∧ 0 < g₁ ∧ 0 < g₂ ∧
    symbol 1 0 10 = g₀ ∧ symbol 1 1 10 = g₁ ∧ symbol 1 2 10 = g₂ ∧
    Real.log g₂ - 2 * Real.log g₁ + Real.log g₀ = Real.log (2 * Real.pi / 9) ∧
    Real.log (2 * Real.pi / 9) < 0 := by
  have h1 : ∀ N : ℕ, N ≤ 2 → symbol 1 N 10 = (2 * Real.pi : ℂ) ^
      ((1 : ℝ) * N * (N - 1) / 2 : ℂ) * ∏ j ∈ Finset.range N, Gamma (10 - j * (1 : ℝ)) :=
    fun N hN => symbol_nat one_pos N (offLattice_of_re_pos one_pos (by
      have h2 : (N : ℝ) ≤ 2 := by exact_mod_cast hN
      simp
      linarith))
  have g10 : Gamma 10 = (362880 : ℝ) := by
    have := Gamma_nat_eq_factorial 9
    norm_num [Nat.factorial] at this ⊢
  have g9 : Gamma 9 = (40320 : ℝ) := by
    have := Gamma_nat_eq_factorial 8
    norm_num [Nat.factorial] at this ⊢
  refine ⟨1, 362880, 2 * Real.pi * (362880 * 40320), one_pos, by norm_num, by positivity,
    ?_, ?_, ?_, ?_, ?_⟩
  · have := h1 0 (by norm_num)
    simpa using this
  · have := h1 1 (by norm_num)
    simp only [Finset.prod_range_one] at this
    norm_num [g10] at this ⊢
    exact this
  · have := h1 2 le_rfl
    simp only [Finset.prod_range_succ, Finset.prod_range_zero] at this
    norm_num [g10, g9] at this ⊢
    exact this
  · rw [Real.log_one, add_zero, two_mul (Real.log _), ← sub_sub,
      ← Real.log_div (by positivity) (by norm_num), ← Real.log_div (by positivity) (by norm_num)]
    congr 1
    ring
  · refine Real.log_neg (by positivity) ?_
    rw [div_lt_one (by norm_num)]
    linarith [Real.pi_le_four]

/-- Corollary 7.9 at one rank `r`: let `F` be meromorphic on `ℂ` with the shift equation
`F(s + 1) = R_{r,h}(s) F(s)` of the symbol, eq. (19), and let `F(s)/𝒢_h(r, s) → 1` as `s → ∞` in a
set `S` that contains the positive real ray, at the points where both functions are analytic and
`𝒢_h` is not zero. Then `F = 𝒢_h(r, ·)` as meromorphic functions. The corollary in the paper is this
statement for every `r`. It assumes that the limit is uniform on compact sets of ranks, which is not
needed. -/
theorem symbol_ratio_unique (hh : 0 < h) (r : ℂ) {F : ℂ → ℂ} {S : Set ℂ}
    (hS : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ S) (hF : ∀ z, MeromorphicAt F z)
    (h1 : (fun s => F (s + 1)) =ᶠ[codiscrete ℂ] fun s => shiftQ h r s * F s)
    (h2 : Tendsto (fun s => F s / symbol h r s) (Bornology.cobounded ℂ ⊓
      𝓟 {s ∈ S | AnalyticAt ℂ F s ∧ AnalyticAt ℂ (symbol h r) s ∧ symbol h r s ≠ 0}) (𝓝 1)) :
    F =ᶠ[codiscrete ℂ] symbol h r := by
  refine ratio_unique hS hF (symbol_meromorphic_snd hh r) ?_ h1
    (symbol_spectral_shift_meromorphic hh r) h2
  filter_upwards [offLattice_add_mem_codiscrete hh (h - r * h),
    offLattice_add_mem_codiscrete hh h] with s h3 h4
  rw [← add_sub_assoc] at h3
  exact symbol_ne_zero hh h3 h4

end GindikinRank
