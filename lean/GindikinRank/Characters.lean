/-
"The Barnes--Gindikin Symbol at Fractional Rank", Proposition 7.4 (reciprocal covariance couples the
character indices) and Corollary 7.9 (uniqueness under ratio normalization).

Both statements speak about the symbol `𝒢_h`. The proofs use only the functional equation that is
named in the hypothesis, and the statements are proved here for every function `G` that satisfies
it.
-/
import GindikinRank.Ambiguity
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Real.Cardinality

namespace GindikinRank

open Function Complex Filter Topology

variable {h : ℝ} {k k' : ℤ}

/-- Proposition 7.4, eqs. (38) and (39): the rank characters `e^{2πikr}` at the step `h` and
`e^{2πik'r'}` at the step `1/h` agree under `r' = hr` if and only if `k = hk'`. -/
theorem char_compat_iff :
    (∀ r : ℂ, exp (2 * Real.pi * I * k * r) = exp (2 * Real.pi * I * k' * (h * r))) ↔
      (k : ℝ) = h * k' := by
  constructor
  · intro h1
    obtain ⟨n, hn⟩ := exists_int_of_exp_eq_one
      (f := fun r : ℂ => 2 * Real.pi * I * k * r - 2 * Real.pi * I * k' * (h * r))
      (by fun_prop) fun r => by rw [exp_sub, h1, div_self (exp_ne_zero _)]
    have h2 := (hn 1).trans (hn 0).symm
    have h3 : (2 * Real.pi * I) * ((k : ℂ) - h * k') = 0 := by linear_combination h2
    have h4 := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left two_pi_I_ne_zero)
    exact_mod_cast h4
  · intro h1 r
    have h2 : (k : ℂ) = h * k' := by exact_mod_cast congrArg ((↑) : ℝ → ℂ) h1
    rw [h2]
    congr 1; ring

/-- Proposition 7.4: suppose that `G(r, s) = c(r, s) G'(hr, s/h + 1 - 1/h)`, eq. (24) with the
cofactor `c`, and that `G` is nonzero on a dense set. The pair deformed by the rank characters
`e^{2πikr}` and `e^{2πik'r'}` satisfies the same equation if and only if `k = hk'`. For the paper
`G` and `G'` are the symbols at the steps `h` and `1/h`. -/
theorem char_couple {G G' c : ℂ → ℂ → ℂ}
    (hG : ∀ r s, G r s = c r s * G' (h * r) (s / h + 1 - 1 / h))
    (hd : Dense {p : ℂ × ℂ | G p.1 p.2 ≠ 0}) :
    (∀ r s, G r s * exp (2 * Real.pi * I * k * r) =
      c r s * (G' (h * r) (s / h + 1 - 1 / h) * exp (2 * Real.pi * I * k' * (h * r)))) ↔
      (k : ℝ) = h * k' := by
  rw [← char_compat_iff]
  constructor
  · intro h1 r
    refine congrFun (Continuous.ext_on (f := fun p : ℂ × ℂ => exp (2 * Real.pi * I * k * p.1))
      (g := fun p : ℂ × ℂ => exp (2 * Real.pi * I * k' * (h * p.1))) hd (by fun_prop)
      (by fun_prop) fun p hp => ?_) (r, 0)
    refine mul_left_cancel₀ hp ((h1 p.1 p.2).trans ?_)
    rw [← mul_assoc, ← hG]
  · intro h1 r s
    rw [h1, hG]; ring

/-- Proposition 7.4, eq. (40): for `h = p/q` in lowest terms the pairs with `k = hk'` are the
`(pm, qm)`, `m ∈ ℤ`. -/
theorem char_lattice {p q : ℕ} (hq : 0 < q) (hpq : p.Coprime q) :
    (k : ℝ) = (p : ℝ) / q * k' ↔ ∃ m : ℤ, k = p * m ∧ k' = q * m := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  constructor
  · intro h1
    have h2 : (q : ℤ) * k = p * k' := by
      field_simp at h1
      rw [mul_comm]
      exact_mod_cast h1
    have h3 : (q : ℤ) ∣ k' := by
      have : IsCoprime (q : ℤ) p := (Nat.isCoprime_iff_coprime.2 hpq).symm
      exact this.dvd_of_dvd_mul_left ⟨k, h2.symm⟩
    obtain ⟨m, rfl⟩ := h3
    refine ⟨m, ?_, rfl⟩
    have h4 : (q : ℤ) * k = q * (p * m) := by rw [h2]; ring
    exact mul_left_cancel₀ (by exact_mod_cast hq.ne') h4
  · rintro ⟨m, rfl, rfl⟩
    push_cast
    field_simp

/-- Proposition 7.4: for irrational `h`, `k = hk'` holds only for `k = k' = 0`. -/
theorem char_irrational (hh : Irrational h) : (k : ℝ) = h * k' ↔ k = 0 ∧ k' = 0 := by
  constructor
  · intro h1
    have h2 : k' = 0 := by
      by_contra h3
      exact (hh.mul_intCast h3) ⟨k, by rw [← h1]; simp⟩
    subst h2
    exact ⟨by simpa using h1, rfl⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- The complement of a set of the filter `codiscrete ℂ` is countable. -/
lemma countable_compl_of_codiscrete {A : Set ℂ} (hA : A ∈ codiscrete ℂ) : Aᶜ.Countable := by
  have h1 := (HereditarilyLindelofSpace.isLindelof (Aᶜ ∩ Set.univ)).countable_of_isDiscrete
    (isDiscrete_of_codiscreteWithin (by rwa [compl_compl]))
  rwa [Set.inter_univ] at h1

/-- A meromorphic function on `ℂ` with uncountably many zeros is `0` off a closed discrete set. -/
lemma eventuallyEq_zero_of_uncountable {f : ℂ → ℂ} (hf : ∀ z, MeromorphicAt f z)
    (h1 : ¬ {z | f z = 0}.Countable) : f =ᶠ[codiscrete ℂ] 0 := by
  by_cases h2 : ∃ z, meromorphicOrderAt f z ≠ ⊤
  · refine absurd ?_ h1
    obtain ⟨z, hz⟩ := h2
    have hf' : MeromorphicOn f Set.univ := fun z _ => hf z
    have h3 : ∀ᶠ z in codiscreteWithin Set.univ, f z ≠ 0 :=
      hf'.eventually_codiscreteWithin_apply_ne_zero fun w _ =>
        hf'.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ z)
          (Set.mem_univ w) hz
    refine (countable_compl_of_codiscrete h3).mono fun z hz' => ?_
    simpa using hz'
  · push Not at h2
    rw [EventuallyEq, Filter.Eventually, mem_codiscrete]
    intro z
    rw [disjoint_principal_right, compl_compl]
    exact meromorphicOrderAt_eq_top_iff.1 (h2 z)

/-- Corollary 7.9 for one rank `r`: let `F` and `G` be meromorphic, `G` not identically zero, with
the same equation `F(s + 1) = R(s) F(s)`, `G(s + 1) = R(s) G(s)` of meromorphic functions, and let
`F(s)/G(s) → 1` as `s → ∞` in a set `S` that contains the positive real ray, at the points where
`F` and `G` are analytic and `G` is not zero. Then `F = G` as meromorphic functions. For the paper
`G = 𝒢_h(r, ·)`, `R = R_{r,h}` is the shift quotient of eq. (19), and `S` is a closed sector. -/
theorem ratio_unique {F G R : ℂ → ℂ} {S : Set ℂ} (hS : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ S)
    (hF : ∀ z, MeromorphicAt F z) (hG : ∀ z, MeromorphicAt G z)
    (hG0 : ∀ᶠ s in codiscrete ℂ, G s ≠ 0)
    (h1 : (fun s => F (s + 1)) =ᶠ[codiscrete ℂ] fun s => R s * F s)
    (h2 : (fun s => G (s + 1)) =ᶠ[codiscrete ℂ] fun s => R s * G s)
    (h3 : Tendsto (fun s => F s / G s)
      (Bornology.cobounded ℂ ⊓ 𝓟 {s ∈ S | AnalyticAt ℂ F s ∧ AnalyticAt ℂ G s ∧ G s ≠ 0}) (𝓝 1)) :
    F =ᶠ[codiscrete ℂ] G := by
  set A : Set ℂ := {s | (AnalyticAt ℂ F s ∧ AnalyticAt ℂ G s ∧ G s ≠ 0) ∧
    F (s + 1) = R s * F s ∧ G (s + 1) = R s * G s} with hA
  have hF' : MeromorphicOn F Set.univ := fun z _ => hF z
  have hG' : MeromorphicOn G Set.univ := fun z _ => hG z
  have hAc : Aᶜ.Countable := countable_compl_of_codiscrete <| by
    filter_upwards [hF'.eventually_codiscreteWithin_analyticAt F,
      hG'.eventually_codiscreteWithin_analyticAt G, hG0, h1, h2] with s h4 h5 h6 h7 h8
    exact ⟨⟨h4, h5, h6⟩, h7, h8⟩
  -- the `s` with a translate `s + n` outside `A`
  set T : Set ℂ := ⋃ n : ℕ, (fun s : ℂ => s + n) ⁻¹' Aᶜ with hT
  have hTc : T.Countable := Set.countable_iUnion fun n =>
    hAc.preimage (add_left_injective (n : ℂ))
  have key : ∀ x : ℝ, 0 < x → (x : ℂ) ∉ T → F x - G x = 0 := fun x hx hxT => by
    have h4 : ∀ n : ℕ, (x : ℂ) + n ∈ A := fun n => by
      by_contra h5
      exact hxT (Set.mem_iUnion.2 ⟨n, h5⟩)
    have h5 : ∀ n : ℕ, F (x + n) / G (x + n) = F x / G x := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        have h6 := (h4 (n + 1)).1.2.2
        rw [Nat.cast_succ, ← add_assoc] at h6 ⊢
        rw [(h4 n).2.2] at h6
        rw [(h4 n).2.1, (h4 n).2.2, mul_div_mul_left _ _ (left_ne_zero_of_mul h6), ih]
    have h6 : Tendsto (fun n : ℕ => (x : ℂ) + n) atTop (Bornology.cobounded ℂ ⊓
        𝓟 {s ∈ S | AnalyticAt ℂ F s ∧ AnalyticAt ℂ G s ∧ G s ≠ 0}) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall fun n => ?_)⟩
      · rw [← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
        have : (x : ℂ) + n = ((x + n : ℝ) : ℂ) := by push_cast; rfl
        rw [this, norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      · refine ⟨?_, (h4 n).1⟩
        have := hS (x + n) (by positivity)
        push_cast at this
        exact this
    have h7 : F x / G x = 1 := by
      refine tendsto_nhds_unique ?_ (h3.comp h6)
      simp only [comp_def, h5]
      exact tendsto_const_nhds
    have h8 : G x ≠ 0 := by simpa using (h4 0).1.2.2
    rw [sub_eq_zero]
    exact (div_eq_one_iff_eq h8).1 h7
  have h4 := eventuallyEq_zero_of_uncountable (f := fun s => F s - G s)
    (fun z => (hF z).sub (hG z)) fun h5 => by
      have h6 : ((fun x : ℝ => (x : ℂ)) ⁻¹' ({z | F z - G z = 0} ∪ T)).Countable :=
        (h5.union hTc).preimage ofReal_injective
      have h8 : ¬ (Set.Ioi (0 : ℝ)).Countable := by
        rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioi_real, not_le]
        exact Cardinal.aleph0_lt_continuum
      refine h8 (h6.mono fun x hx => ?_)
      by_cases h7 : (x : ℂ) ∈ T
      · exact .inr h7
      · exact .inl (key x hx h7)
  filter_upwards [h4] with s hs
  exact sub_eq_zero.1 hs

end GindikinRank
