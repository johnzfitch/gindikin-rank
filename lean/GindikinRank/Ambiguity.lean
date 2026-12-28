/-
"The Barnes--Gindikin Symbol at Fractional Rank", Theorem 7.3 (complete fixed-step entire
ambiguity).

The theorem speaks about the symbol `𝒢_h`. The proof uses only that the values `G(r, s)`,
`G(r, s + 1)` and `G(r + 1, s)` are nonzero for a dense set of `(r, s)`, and the theorem is stated
here for every function `G` with this property. The steps are those of the paper.
-/
import GindikinRank.Cocycle
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.Int

namespace GindikinRank

open Function Complex

variable {h : ℝ} {E H G G' : ℂ → ℂ → ℂ} {ψ : ℂ → ℂ} {k : ℤ}

/-- A continuous function on a connected space with `e^f = 1` is a constant `2πik`. -/
lemma exists_int_of_exp_eq_one {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X]
    {f : X → ℂ} (hf : Continuous f) (h1 : ∀ x, exp (f x) = 1) :
    ∃ k : ℤ, ∀ x, f x = 2 * Real.pi * I * k := by
  choose n hn using fun x => exp_eq_one_iff.1 (h1 x)
  have h2 : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have : ((↑) : ℤ → ℝ) ∘ n = fun x => (f x / (2 * Real.pi * I)).re := by
      funext x
      rw [hn x, mul_div_cancel_right₀ _ two_pi_I_ne_zero, comp_apply, intCast_re]
    rw [this]
    exact continuous_re.comp (hf.div_const _)
  let x₀ : X := Classical.arbitrary X
  refine ⟨n x₀, fun x => ?_⟩
  rw [hn x, PreconnectedSpace.constant ‹_› h2 (x := x) (y := x₀)]
  ring

/-- The points `(r, s)` at which `G(r, s)`, `G(r, s + 1)` and `G(r + 1, s)` are nonzero. -/
def regularSet (G : ℂ → ℂ → ℂ) : Set (ℂ × ℂ) :=
  {p | G p.1 p.2 ≠ 0 ∧ G p.1 (p.2 + 1) ≠ 0 ∧ G (p.1 + 1) p.2 ≠ 0}

/-- `G'` has the same quotients as `G` for the two unit shifts, eqs. (19) and (20), at the points
where the values of `G` that occur are nonzero. -/
def SameUnitShifts (G G' : ℂ → ℂ → ℂ) : Prop :=
  (∀ r s, G r s ≠ 0 → G r (s + 1) ≠ 0 → G' r (s + 1) / G' r s = G r (s + 1) / G r s) ∧
    ∀ r s, G r s ≠ 0 → G (r + 1) s ≠ 0 → G' (r + 1) s / G' r s = G (r + 1) s / G r s

lemma exp_shift_eq_one (hE : Continuous (uncurry E)) (hd : Dense (regularSet G))
    (hs : SameUnitShifts G fun r s => G r s * exp (E r s)) :
    (∀ r s, exp (E r (s + 1) - E r s) = 1) ∧ ∀ r s, exp (E (r + 1) s - E r s) = 1 := by
  have h1 : Continuous fun p : ℂ × ℂ => E p.1 p.2 := hE
  have h2 : Continuous fun p : ℂ × ℂ => E p.1 (p.2 + 1) :=
    hE.comp (continuous_fst.prodMk (continuous_snd.add_const 1))
  have h3 : Continuous fun p : ℂ × ℂ => E (p.1 + 1) p.2 :=
    hE.comp ((continuous_fst.add_const 1).prodMk continuous_snd)
  have key : ∀ {a b x y : ℂ}, a ≠ 0 → b ≠ 0 → b * exp y / (a * exp x) = b / a →
      exp (y - x) = 1 := fun {a b x y} ha hb h4 => by
    have := exp_ne_zero x
    rw [exp_sub]
    field_simp at h4 ⊢
    exact h4
  constructor
  · intro r s
    refine congrFun (Continuous.ext_on (f := fun p : ℂ × ℂ => exp (E p.1 (p.2 + 1) - E p.1 p.2))
      (g := fun _ => 1) hd (h2.sub h1).cexp continuous_const fun p hp => ?_) (r, s)
    exact key hp.1 hp.2.1 (hs.1 _ _ hp.1 hp.2.1)
  · intro r s
    refine congrFun (Continuous.ext_on (f := fun p : ℂ × ℂ => exp (E (p.1 + 1) p.2 - E p.1 p.2))
      (g := fun _ => 1) hd (h3.sub h1).cexp continuous_const fun p hp => ?_) (r, s)
    exact key hp.1 hp.2.2 (hs.2 _ _ hp.1 hp.2.2)

/-- A continuous function with a real period `h > 0` and constant increments under `z ↦ z + 1` has
period `1`. -/
lemma periodic_one_of_increment (hh : 0 < h) (hψ : Continuous ψ) (h1 : Periodic ψ h) {c : ℂ}
    (h2 : ∀ z, ψ (z + 1) = ψ z + c) : Periodic ψ 1 := by
  have h3 : Continuous fun x : ℝ => ψ x := hψ.comp continuous_ofReal
  have h4 : Periodic (fun x : ℝ => ψ x) h := fun x => by
    change ψ ((x + h : ℝ) : ℂ) = ψ x
    rw [ofReal_add, h1]
  obtain ⟨C, hC⟩ := (h4.compact_of_continuous hh.ne' h3).isBounded.exists_norm_le
  have h5 : ∀ n : ℕ, ψ n = ψ 0 + n * c := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, h2, ih]; ring
  have h6 : ∀ n : ℕ, n * ‖c‖ ≤ C + C := fun n => by
    have h7 : (n : ℂ) * c = ψ (n : ℝ) - ψ (0 : ℝ) := by
      rw [ofReal_natCast, ofReal_zero, h5]; ring
    rw [← norm_natCast (α := ℂ), ← norm_mul, h7]
    exact (norm_sub_le _ _).trans (add_le_add (hC _ ⟨_, rfl⟩) (hC _ ⟨_, rfl⟩))
  have h7 : c = 0 := by
    by_contra h8
    obtain ⟨n, hn⟩ := exists_nat_gt ((C + C) / ‖c‖)
    rw [div_lt_iff₀ (norm_pos_iff.2 h8)] at hn
    exact absurd (h6 n) (not_le.2 hn)
  intro z
  rw [h2, h7, add_zero]

/-- If the function `G H` has the same rank-addition cocycle as `G`, with `H` entire and not
identically zero, then `H` solves (32). The factor `c(r, q)` is `(2π)^{hrq}` in eq. (15). The
equations are used only where the values of `G` are nonzero, and these points have to be dense. -/
theorem isMulCocycle_of_deformation {c : ℂ → ℂ → ℂ} (hH : Continuous (uncurry H))
    (h0 : ∃ r s, H r s ≠ 0)
    (hd : Dense {p : ℂ × ℂ × ℂ | G (p.1 + p.2.1) p.2.2 ≠ 0 ∧ G p.1 p.2.2 ≠ 0 ∧
      G p.2.1 (p.2.2 - p.1 * h) ≠ 0})
    (h1 : ∀ r q s, G (r + q) s ≠ 0 → G r s ≠ 0 → G q (s - r * h) ≠ 0 →
      G (r + q) s = c r q * G r s * G q (s - r * h))
    (h2 : ∀ r q s, G (r + q) s ≠ 0 → G r s ≠ 0 → G q (s - r * h) ≠ 0 →
      G (r + q) s * H (r + q) s =
        c r q * (G r s * H r s) * (G q (s - r * h) * H q (s - r * h))) :
    IsMulCocycle h H := by
  have h3 : ∀ r q s, H (r + q) s = H r s * H q (s - r * h) := fun r q s => by
    refine congrFun (Continuous.ext_on (f := fun p : ℂ × ℂ × ℂ => H (p.1 + p.2.1) p.2.2)
      (g := fun p => H p.1 p.2.2 * H p.2.1 (p.2.2 - p.1 * h)) hd ?_ ?_ fun p hp => ?_) (r, q, s)
    · exact hH.comp ((continuous_fst.add (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))
    · exact (hH.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).mul
        (hH.comp ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_snd.comp continuous_snd).sub (continuous_fst.mul_const _))))
    · have h4 := h2 _ _ _ hp.1 hp.2.1 hp.2.2
      have h5 := h1 _ _ _ hp.1 hp.2.1 hp.2.2
      refine mul_left_cancel₀ hp.1 (h4.trans ?_)
      rw [h5]; ring
  refine ⟨h3, fun s => ?_⟩
  -- `H(0, ·)` takes only the values `0` and `1`
  have h4 : ∀ s, H 0 s = 0 ∨ H 0 s = 1 := fun s => by
    have h5 := h3 0 0 s
    rw [add_zero, zero_mul, sub_zero] at h5
    rcases eq_or_ne (H 0 s) 0 with h6 | h6
    · exact .inl h6
    · exact .inr (mul_left_cancel₀ h6 (by rw [← h5, mul_one]))
  have h5 : Continuous fun s => H 0 s := hH.comp (continuous_const.prodMk continuous_id)
  obtain ⟨r₀, s₀, h6⟩ := h0
  have h7 : H 0 s₀ = 1 := (h4 s₀).resolve_left fun h8 => h6 <| by
    have := h3 0 r₀ s₀
    rwa [zero_add, h8, zero_mul] at this
  have h8 : IsClopen {s | H 0 s = 1} := by
    refine ⟨isClosed_eq h5 continuous_const, ?_⟩
    have : {s | H 0 s = 1} = {s | H 0 s ≠ 0} := by
      ext s
      exact ⟨fun h9 => by rw [Set.mem_ofPred_eq] at h9 ⊢; rw [h9]; exact one_ne_zero,
        fun h9 => (h4 s).resolve_left h9⟩
    rw [this]
    exact isOpen_ne_fun h5 continuous_const
  exact (h8.eq_univ ⟨s₀, h7⟩ ▸ Set.mem_univ s : s ∈ {s | H 0 s = 1})

/-- The exponent `2πikr + ψ(s) - ψ(s - rh)` of eq. (34). -/
noncomputable def ambExp (h : ℝ) (k : ℤ) (ψ : ℂ → ℂ) (r s : ℂ) : ℂ :=
  2 * Real.pi * I * k * r + ψ s - ψ (s - r * h)

/-- Theorem 7.3, eqs. (33) and (34): let `E` be an entire solution of (31), and suppose that
`G e^E` has the same unit-shift quotients as `G`. Then `E(r, s) = 2πikr + ψ(s) - ψ(s - rh)` with an
integer `k` and an entire `ψ` of periods `1` and `h`. Here `G` is any function for which
`regularSet G` is dense; for the paper `G` is the symbol. -/
theorem ambiguity (hh : 0 < h) (hE : Differentiable ℂ (uncurry E)) (hc : IsAddCocycle h E)
    (hd : Dense (regularSet G)) (hs : SameUnitShifts G fun r s => G r s * exp (E r s)) :
    ∃ (k : ℤ) (ψ : ℂ → ℂ), Differentiable ℂ ψ ∧ Periodic ψ 1 ∧ Periodic ψ h ∧
      ∀ r s, E r s = ambExp h k ψ r s := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  obtain ⟨φ, hφ, h1, -⟩ := add_cocycle_classification hh.ne' hE hc
  obtain ⟨h2, h3⟩ := exp_shift_eq_one hE.continuous hd hs
  have hE1 : Continuous fun p : ℂ × ℂ => E p.1 p.2 := hE.continuous
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq_one (f := fun p : ℂ × ℂ => E p.1 (p.2 + 1) - E p.1 p.2)
    ((hE.continuous.comp (continuous_fst.prodMk (continuous_snd.add_const 1))).sub hE1)
    fun p => h2 _ _
  obtain ⟨k, hk⟩ := exists_int_of_exp_eq_one (f := fun p : ℂ × ℂ => E (p.1 + 1) p.2 - E p.1 p.2)
    ((hE.continuous.comp ((continuous_fst.add_const 1).prodMk continuous_snd)).sub hE1)
    fun p => h3 _ _
  -- the increment of `φ` under `s ↦ s + 1` is constant
  have h4 : ∀ s, φ (s + 1) = φ s + (φ 1 - φ 0) := fun s => by
    have h5 := (hn (s / h, s)).trans (hn (0, s)).symm
    simp only [hc.zero, sub_self] at h5
    rw [h1, h1] at h5
    have h6 : s + 1 - s / h * h = 1 := by field_simp; ring
    have h7 : s - s / h * h = 0 := by field_simp; ring
    rw [h6, h7] at h5
    linear_combination h5
  have h5 : ∀ s, φ (s + h) = φ s + 2 * Real.pi * I * k := fun s => by
    have h6 := hk (0, s + h)
    simp only [hc.zero, zero_add, sub_zero] at h6
    rw [h1, one_mul, add_sub_cancel_right] at h6
    linear_combination h6
  have hψ : Differentiable ℂ fun z => φ z - 2 * Real.pi * I * k / h * z :=
    hφ.sub (differentiable_id.const_mul _)
  have hp : Periodic (fun z => φ z - 2 * Real.pi * I * k / h * z) h := fun z => by
    simp only [h5]
    field_simp
    ring
  refine ⟨k, _, hψ, periodic_one_of_increment hh hψ.continuous hp
    (c := φ 1 - φ 0 - 2 * Real.pi * I * k / h) fun z => ?_, hp, fun r s => ?_⟩
  · simp only [h4]; ring
  · rw [ambExp, h1]
    field_simp
    ring

/-- Theorem 7.3 for a multiplicative factor: an entire solution `H` of (32), for which `G H` has
the same unit-shift quotients as `G`, is `exp(2πikr + ψ(s) - ψ(s - rh))`, with `k` and `ψ` as in
`ambiguity`. By `isMulCocycle_of_deformation` equation (32) follows if `G` and `G H` satisfy the
rank-addition cocycle (15). -/
theorem ambiguity_mul (hh : 0 < h) (hH : Differentiable ℂ (uncurry H)) (hc : IsMulCocycle h H)
    (hd : Dense (regularSet G)) (hs : SameUnitShifts G fun r s => G r s * H r s) :
    ∃ (k : ℤ) (ψ : ℂ → ℂ), Differentiable ℂ ψ ∧ Periodic ψ 1 ∧ Periodic ψ h ∧
      ∀ r s, H r s = exp (ambExp h k ψ r s) := by
  obtain ⟨E, h1, h2, h3⟩ := mul_cocycle_log hh hH hc
  simp only [h3] at hs ⊢
  obtain ⟨k, ψ, h4, h5, h6, h7⟩ := ambiguity hh h1 h2 hd hs
  exact ⟨k, ψ, h4, h5, h6, fun r s => by rw [h7]⟩

/-- Theorem 7.3, the converse for the exponent: `E = 2πikr + ψ(s) - ψ(s - rh)`, `ψ` of periods `1`
and `h`, solves (31), and `e^E` has reflection factor `1`, is invariant under both unit shifts and
is `1` at the integer ranks. -/
theorem ambExp_spec (h1 : Periodic ψ 1) (hh : Periodic ψ h) :
    IsAddCocycle h (ambExp h k ψ) ∧
      (∀ r s, exp (ambExp h k ψ (-r) s) * exp (ambExp h k ψ r (s + r * h)) = 1) ∧
      (∀ r s, exp (ambExp h k ψ r (s + 1)) = exp (ambExp h k ψ r s)) ∧
      (∀ r s, exp (ambExp h k ψ (r + 1) s) = exp (ambExp h k ψ r s)) ∧
      ∀ (N : ℤ) (s : ℂ), exp (ambExp h k ψ N s) = 1 := by
  refine ⟨⟨fun r q s => ?_, fun s => ?_⟩, fun r s => ?_, fun r s => ?_, fun r s => ?_,
    fun N s => ?_⟩
  · have : s - (r + q) * h = s - r * h - q * h := by ring
    simp only [ambExp, this]; ring
  · simp [ambExp]
  · rw [← exp_add, exp_eq_one_iff]
    refine ⟨0, ?_⟩
    simp only [ambExp]
    rw [neg_mul, sub_neg_eq_add, add_sub_cancel_right]
    push_cast; ring
  · have : s + 1 - r * h = s - r * h + 1 := by ring
    simp only [ambExp, this]
    rw [h1, h1]
  · rw [exp_eq_exp_iff_exists_int]
    refine ⟨k, ?_⟩
    have : s - r * h = s - (r + 1) * h + h := by ring
    simp only [ambExp, this]
    rw [hh]; ring
  · rw [exp_eq_one_iff]
    refine ⟨k * N, ?_⟩
    have h2 := hh.int_mul N (s - N * h)
    rw [sub_add_cancel] at h2
    rw [ambExp, h2]
    push_cast; ring

/-- Theorem 7.3, the converse: `G' = G e^E` with `E` of the form (34) satisfies the rank-addition
cocycle (15), the reflection (16) and both unit-shift equations wherever `G` satisfies them, and
`G'(N, s) = G(N, s)` for `N ∈ ℤ`. This holds for every function `G`. -/
theorem ambiguity_converse (h1 : Periodic ψ 1) (hh : Periodic ψ h)
    (hG' : ∀ r s, G' r s = G r s * exp (ambExp h k ψ r s)) :
    (∀ c r q s, G (r + q) s = c * G r s * G q (s - r * h) →
        G' (r + q) s = c * G' r s * G' q (s - r * h)) ∧
      (∀ c r s, G (-r) s * G r (s + r * h) = c → G' (-r) s * G' r (s + r * h) = c) ∧
      SameUnitShifts G G' ∧ ∀ (N : ℤ) (s : ℂ), G' N s = G N s := by
  obtain ⟨h2, h3, h4, h5, h6⟩ := ambExp_spec (k := k) h1 hh
  refine ⟨fun c r q s h7 => ?_, fun c r s h7 => ?_, ⟨fun r s _ _ => ?_, fun r s _ _ => ?_⟩,
    fun N s => ?_⟩
  · rw [hG', hG', hG', h2.add, exp_add, h7]; ring
  · rw [hG', hG', mul_mul_mul_comm, h7, h3, mul_one]
  · rw [hG', hG', h4, mul_div_mul_right _ _ (exp_ne_zero _)]
  · rw [hG', hG', h5, mul_div_mul_right _ _ (exp_ne_zero _)]
  · rw [hG', h6, mul_one]

/-- Theorem 7.3: if the exponent itself, and not only `e^E`, is unchanged under `r ↦ r + 1`, then
`k = 0`. -/
theorem ambiguity_exact_lift (hh : Periodic ψ h) (h1 : ∀ r s, ambExp h k ψ (r + 1) s =
    ambExp h k ψ r s) : k = 0 := by
  have h2 := h1 0 h
  have h3 := hh 0
  simp only [ambExp, zero_add, one_mul, zero_mul, sub_zero, sub_self, mul_one,
    mul_zero] at h2 h3
  rw [h3, add_sub_cancel_right] at h2
  exact_mod_cast (mul_eq_zero.1 h2).resolve_left two_pi_I_ne_zero

/-- Theorem 7.3: for `h = p/q` in lowest terms the periods `1` and `h` together are the period
`1/q`. -/
theorem periods_iff_rat {p q : ℕ} (hq : 0 < q) (hpq : p.Coprime q) :
    (Periodic ψ 1 ∧ Periodic ψ ((p : ℂ) / q)) ↔ Periodic ψ (1 / q : ℂ) := by
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := (h1.int_mul (p.gcdB q)).add_period (h2.int_mul (p.gcdA q))
    have h4 : (1 : ℂ) / q = (p.gcdB q : ℂ) * 1 + (p.gcdA q : ℂ) * (p / q) := by
      have h5 : ((1 : ℤ) : ℂ) = ((p * p.gcdA q + q * p.gcdB q : ℤ) : ℂ) := by
        rw [← Nat.gcd_eq_gcd_ab, hpq]; rfl
      push_cast at h5
      field_simp
      linear_combination h5
    rwa [h4]
  · intro h1
    constructor
    · have := h1.nat_mul q
      rwa [mul_one_div_cancel hq'] at this
    · have := h1.nat_mul p
      rwa [mul_one_div] at this

/-- Theorem 7.3: for irrational `h` an entire function with the periods `1` and `h` is constant. -/
theorem periods_irrational (hh : Irrational h) (hψ : Differentiable ℂ ψ) (h1 : Periodic ψ 1)
    (h2 : Periodic ψ h) (s : ℂ) : ψ s = ψ 0 := by
  have h3 : Dense (AddSubgroup.closure {h, 1} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.2 (by rwa [div_one])
  have h4 : ∀ x : ℝ, ψ x = ψ 0 := fun x => by
    refine congrFun (Continuous.ext_on (f := fun x : ℝ => ψ x) (g := fun _ => ψ 0) h3
      (hψ.continuous.comp continuous_ofReal) continuous_const fun y hy => ?_) x
    obtain ⟨a, b, rfl⟩ := AddSubgroup.mem_closure_pair.1 hy
    have h5 := ((h2.int_mul a).add_period (h1.int_mul b)) 0
    rw [zero_add] at h5
    rw [← h5]
    simp only [zsmul_eq_mul]
    push_cast
    rfl
  have h5 : AnalyticOnNhd ℂ ψ Set.univ := fun z _ =>
    (hψ.differentiableOn (s := Set.univ)).analyticAt Filter.univ_mem
  refine congrFun (h5.eq_of_frequently_eq (g := fun _ => ψ 0) (z₀ := 0) analyticOnNhd_const ?_) s
  rw [frequently_nhdsWithin_iff]
  have h6 : Filter.Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ)) Filter.atTop
      (nhds 0) := by
    rw [← ofReal_zero]
    exact (continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  refine h6.frequently (Filter.Eventually.frequently (Filter.Eventually.of_forall fun n => ?_))
  exact ⟨h4 _, ofReal_ne_zero.2 (by positivity)⟩

/-- Theorem 7.3 for irrational `h`: the only deformations are the rank characters `e^{2πikr}`. -/
theorem ambiguity_irrational (hh : 0 < h) (hh' : Irrational h)
    (hE : Differentiable ℂ (uncurry E)) (hc : IsAddCocycle h E) (hd : Dense (regularSet G))
    (hs : SameUnitShifts G fun r s => G r s * exp (E r s)) :
    ∃ k : ℤ, ∀ r s, E r s = 2 * Real.pi * I * k * r := by
  obtain ⟨k, ψ, h1, h2, h3, h4⟩ := ambiguity hh hE hc hd hs
  refine ⟨k, fun r s => ?_⟩
  rw [h4, ambExp, periods_irrational hh' h1 h2 h3 s, periods_irrational hh' h1 h2 h3 (s - r * h),
    add_sub_cancel_right]

/-- Theorem 7.3 for irrational `h` and exact unit shifts of the exponent: `E = 0`. -/
theorem ambiguity_irrational_exact (hh : 0 < h) (hh' : Irrational h)
    (hE : Differentiable ℂ (uncurry E)) (hc : IsAddCocycle h E)
    (h1 : ∀ r s, E r (s + 1) = E r s) (h2 : ∀ r s, E (r + 1) s = E r s) (r s : ℂ) :
    E r s = 0 := by
  obtain ⟨k, h3⟩ := ambiguity_irrational (G := fun _ _ => 1) hh hh' hE hc
    (by simp [regularSet]) ⟨fun r s _ _ => by simp [h1], fun r s _ _ => by simp [h2]⟩
  have h4 := h2 0 0
  rw [h3, h3, zero_add, mul_one, mul_zero] at h4
  rw [h3, h4, zero_mul]

end GindikinRank
