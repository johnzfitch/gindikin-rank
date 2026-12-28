/-
"The Barnes--Gindikin Symbol at Fractional Rank", Definition 2.2, eqs. (7), (14), (22), (23): the
Barnes factor `B_h(a) = exp F_h(a)` and its meromorphic continuation to `ℂ`.

By eq. (14), `exp(-F_h(a)) = exp(-F_h(a + Nh)) ∏_{k < N} √(2π)/Γ(a + kh)`. The right-hand side is
analytic for `Re a > -Nh`, so `exp(-F_h)` extends to an entire function `barnesE h`. Its zeros are
the points of the lattice `-(ℤ≥0 + hℤ≥0)`, and `B_h = 1/barnesE h`.
-/
import GindikinRank.DoubleZeta
import Mathlib.Topology.DiscreteSubset

namespace GindikinRank

open Set Filter Topology Complex

variable {h : ℝ} {a : ℂ}

/-- The point `a` does not lie on the lattice `-(ℤ≥0 + hℤ≥0)`. -/
def OffLattice (h : ℝ) (a : ℂ) : Prop := ∀ m n : ℕ, a ≠ -(m + n * h)

lemma OffLattice.add_h (ha : OffLattice h a) : OffLattice h (a + h) := fun m n h1 =>
  ha m (n + 1) (by push_cast; linear_combination h1)

lemma OffLattice.add_one (ha : OffLattice h a) : OffLattice h (a + 1) := fun m n h1 =>
  ha (m + 1) n (by push_cast; linear_combination h1)

lemma OffLattice.add_nat (ha : OffLattice h a) (k : ℕ) : OffLattice h (a + k * h) := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    have := ih.add_h
    rwa [show a + k * h + h = a + ((k + 1 : ℕ) : ℂ) * h by push_cast; ring] at this

lemma OffLattice.gamma_ne_zero (ha : OffLattice h a) : Gamma a ≠ 0 :=
  Gamma_ne_zero fun m h1 => ha m 0 (by rw [h1]; simp)

lemma OffLattice.gamma_div_ne_zero (hh : 0 < h) (ha : OffLattice h a) : Gamma (a / h) ≠ 0 :=
  Gamma_ne_zero fun m h1 => ha 0 m (by
    have : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
    rw [div_eq_iff this] at h1
    rw [h1]; push_cast; ring)

lemma sqrt_two_pi_ne_zero : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))

/-! ### The entire function `1/B_h` -/

/-- The expression `exp(-F_h(a + Nh)) ∏_{k < N} √(2π)/Γ(a + kh)`. -/
noncomputable def barnesEN (h : ℝ) (N : ℕ) (a : ℂ) : ℂ :=
  exp (-barnesF h (a + N * h)) *
    ∏ k ∈ Finset.range N, (Real.sqrt (2 * Real.pi) : ℂ) * (Gamma (a + k * h))⁻¹

/-- The entire function `1/B_h`, which is `exp(-F_h(a))` for `Re a > 0`. -/
noncomputable def barnesE (h : ℝ) (a : ℂ) : ℂ := barnesEN h (⌊|a.re| / h⌋₊ + 1) a

lemma re_add_nat (a : ℂ) (h : ℝ) (N : ℕ) : (a + N * h).re = a.re + N * h := by
  rw [add_re, ← ofReal_natCast, ← ofReal_mul, ofReal_re]

lemma barnesEN_succ (hh : 0 < h) {N : ℕ} (hN : 0 < (a + N * h).re) :
    barnesEN h (N + 1) a = barnesEN h N a := by
  have h1 := exp_lerch hN
  have h2 : a + ((N + 1 : ℕ) : ℂ) * h = a + N * h + h := by push_cast; ring
  have h3 : Gamma (a + N * h) ≠ 0 := Gamma_ne_zero_of_re_pos hN
  have h4 := sqrt_two_pi_ne_zero
  have h5 : exp (-barnesF h (a + N * h)) = exp (-barnesF h (a + N * h + h)) *
      ((Real.sqrt (2 * Real.pi) : ℂ) * (Gamma (a + N * h))⁻¹) := by
    rw [← barnesF_sub_h hh hN, sub_eq_add_neg, add_comm, Complex.exp_add] at h1
    have h6 : exp (-barnesF h (a + N * h + h)) = exp (-barnesF h (a + N * h)) *
        (Gamma (a + N * h) / (Real.sqrt (2 * Real.pi) : ℂ)) := by
      rw [← h1, mul_left_comm, ← Complex.exp_add]; simp
    rw [h6]
    field_simp
  rw [barnesEN, barnesEN, Finset.prod_range_succ, h2, h5]
  ring

lemma barnesEN_eq_of_le (hh : 0 < h) {N M : ℕ} (hNM : N ≤ M) (hN : 0 < (a + N * h).re) :
    barnesEN h M a = barnesEN h N a := by
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ M hM ih =>
    rw [← ih, barnesEN_succ hh]
    rw [re_add_nat] at hN ⊢
    have : (N : ℝ) * h ≤ M * h := by gcongr
    linarith

lemma re_add_floor_pos (hh : 0 < h) (a : ℂ) : 0 < (a + ((⌊|a.re| / h⌋₊ + 1 : ℕ) : ℂ) * h).re := by
  rw [re_add_nat]
  have h1 := Nat.lt_floor_add_one (|a.re| / h)
  rw [div_lt_iff₀ hh] at h1
  push_cast
  linarith [neg_abs_le a.re]

lemma barnesE_eq (hh : 0 < h) {N : ℕ} (hN : 0 < (a + N * h).re) :
    barnesE h a = barnesEN h N a := by
  rcases le_total N (⌊|a.re| / h⌋₊ + 1) with h1 | h1
  · exact barnesEN_eq_of_le hh h1 hN
  · exact (barnesEN_eq_of_le hh h1 (re_add_floor_pos hh a)).symm

lemma barnesE_eq_exp (hh : 0 < h) (ha : 0 < a.re) : barnesE h a = exp (-barnesF h a) := by
  rw [barnesE_eq hh (N := 0) (by simpa using ha), barnesEN]; simp

/-- `1/B_h` is entire. -/
theorem differentiable_barnesE (hh : 0 < h) : Differentiable ℂ (barnesE h) := fun a => by
  set N := ⌊|a.re| / h⌋₊ + 1 with hN
  have h1 : 0 < (a + (N : ℂ) * h).re := re_add_floor_pos hh a
  have h2 : barnesE h =ᶠ[𝓝 a] barnesEN h N := by
    have h3 : IsOpen {b : ℂ | 0 < (b + (N : ℂ) * h).re} :=
      isOpen_lt continuous_const (by fun_prop)
    filter_upwards [h3.mem_nhds h1] with b hb using barnesE_eq hh hb
  refine DifferentiableAt.congr_of_eventuallyEq ?_ h2
  refine DifferentiableAt.mul ?_ ?_
  · have h3 : DifferentiableAt ℂ (barnesF h) (a + N * h) :=
      (differentiableOn_barnesF hh).differentiableAt ((isOpen_right 0).mem_nhds h1)
    exact (h3.comp a (differentiableAt_id.add_const _)).neg.cexp
  · refine DifferentiableAt.fun_finsetProd fun k _ => ?_
    exact ((differentiable_one_div_Gamma _).comp a (differentiableAt_id.add_const _)).const_mul _

/-- Eq. (14) at `N = 1`, exponentiated: `1/B_h(a) = √(2π)/Γ(a) · 1/B_h(a + h)`. -/
theorem barnesE_step_h (hh : 0 < h) (a : ℂ) :
    barnesE h a = (Real.sqrt (2 * Real.pi) : ℂ) * (Gamma a)⁻¹ * barnesE h (a + h) := by
  set N := ⌊|a.re| / h⌋₊ + 1 with hN
  have h1 : 0 < (a + (N : ℂ) * h).re := re_add_floor_pos hh a
  have h2 : 0 < (a + h + (N : ℂ) * h).re := by
    rw [add_right_comm]; exact re_add_pos h1 hh.le
  have h3 : a + ((N + 1 : ℕ) : ℂ) * h = a + h + N * h := by push_cast; ring
  have h4 : ∀ k : ℕ, a + ((k + 1 : ℕ) : ℂ) * h = a + h + k * h := fun k => by push_cast; ring
  rw [barnesE_eq hh h2, barnesE_eq hh (N := N + 1) (by rwa [h3]), barnesEN, barnesEN,
    Finset.prod_range_succ', h3, Finset.prod_congr rfl fun k _ => by rw [h4 k]]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  ring

/-- `1/B_h` vanishes exactly on the lattice `-(ℤ≥0 + hℤ≥0)`. -/
theorem barnesE_ne_zero_iff (hh : 0 < h) : barnesE h a ≠ 0 ↔ OffLattice h a := by
  constructor
  · intro h1 m n h2
    have h3 := re_add_floor_pos hh a
    set N := ⌊|a.re| / h⌋₊ + 1 with hN
    have h4 : n < N := by
      rw [re_add_nat, h2, neg_re, re_add_nat, natCast_re] at h3
      have h5 : (n : ℝ) * h < N * h := by linarith [m.cast_nonneg (α := ℝ)]
      exact_mod_cast lt_of_mul_lt_mul_right h5 hh.le
    refine h1 ?_
    rw [barnesE_eq hh h3, barnesEN, Finset.prod_eq_zero (Finset.mem_range.2 h4), mul_zero]
    rw [h2, show -(m + n * h : ℂ) + n * h = -m by ring, Gamma_neg_nat_eq_zero, inv_zero, mul_zero]
  · intro h1
    refine mul_ne_zero (exp_ne_zero _) (Finset.prod_ne_zero_iff.2 fun k _ => ?_)
    exact mul_ne_zero sqrt_two_pi_ne_zero (inv_ne_zero (h1.add_nat k).gamma_ne_zero)

/-- Two entire functions that agree for `Re a > 0` agree. -/
lemma entire_ext {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h1 : ∀ a : ℂ, 0 < a.re → f a = g a) : f = g := by
  refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := 1)
    (hf.differentiableOn.analyticOnNhd isOpen_univ)
    (hg.differentiableOn.analyticOnNhd isOpen_univ) ?_
  filter_upwards [(isOpen_right 0).mem_nhds (x := (1 : ℂ)) (by simp [mem_ofPred_eq])] with a ha
    using h1 a ha

/-- Eq. (22), exponentiated: `1/B_h(a) = √(2π)/Γ(a/h) · h^{1/2 - a/h} · 1/B_h(a + 1)`. -/
theorem barnesE_step_one (hh : 0 < h) (a : ℂ) :
    barnesE h a = (Real.sqrt (2 * Real.pi) : ℂ) * (Gamma (a / h))⁻¹ * (h : ℂ) ^ (1 / 2 - a / h) *
      barnesE h (a + 1) := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  refine congrFun (entire_ext (differentiable_barnesE hh) (g := fun a =>
    (Real.sqrt (2 * Real.pi) : ℂ) * (Gamma (a / h))⁻¹ * (h : ℂ) ^ (1 / 2 - a / h) *
      barnesE h (a + 1)) (fun a => ?_) fun a ha => ?_) a
  · refine DifferentiableAt.mul (DifferentiableAt.mul ?_ ?_) ?_
    · exact ((differentiable_one_div_Gamma _).comp a (by fun_prop :
        DifferentiableAt ℂ (fun a : ℂ => a / h) a)).const_mul _
    · exact (by fun_prop : DifferentiableAt ℂ (fun a : ℂ => 1 / 2 - a / h) a).const_cpow (.inl hh')
    · exact (differentiable_barnesE hh _).comp a (differentiableAt_id.add_const 1)
  · have ha' : 0 < (a + 1).re := by simpa using re_add_pos ha zero_le_one
    have h1 := exp_lerch (re_div_pos hh ha)
    have h2 := barnesF_sub_one hh ha
    have h3 : Gamma (a / h) ≠ 0 := Gamma_ne_zero_of_re_pos (re_div_pos hh ha)
    have h4 := sqrt_two_pi_ne_zero
    have h5 : -barnesF h a = -lerch (a / h) + (1 / 2 - a / h) * Real.log h +
        -barnesF h (a + 1) := by linear_combination -h2
    rw [barnesE_eq_exp hh ha, barnesE_eq_exp hh ha', h5, Complex.exp_add, Complex.exp_add,
      Complex.exp_neg (lerch _), h1, cpow_def_of_ne_zero hh', ofReal_log hh.le,
      mul_comm (1 / 2 - a / h) (log _)]
    generalize Gamma (a / h) = x at *
    field_simp

/-- Theorem 4.3, eq. (23), exponentiated: `1/B_h(a) = h^{Q_h(a)} · 1/B_{1/h}(a/h)`. -/
theorem barnesE_duality (hh : 0 < h) (a : ℂ) :
    barnesE h a = (h : ℂ) ^ barnesQ h a * barnesE h⁻¹ (a / h) := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have hi : 0 < h⁻¹ := inv_pos.2 hh
  refine congrFun (entire_ext (differentiable_barnesE hh) (g := fun a =>
    (h : ℂ) ^ barnesQ h a * barnesE h⁻¹ (a / h)) (fun a => ?_) fun a ha => ?_) a
  · refine DifferentiableAt.mul ?_ ?_
    · refine DifferentiableAt.const_cpow ?_ (.inl hh')
      unfold barnesQ
      fun_prop
    · exact (differentiable_barnesE hi _).comp a
        (by fun_prop : DifferentiableAt ℂ (fun a : ℂ => a / h) a)
  · rw [barnesE_eq_exp hh ha, barnesE_eq_exp hi (re_div_pos hh ha), barnesF_duality hh ha,
      cpow_def_of_ne_zero hh', ← ofReal_log hh.le, ← Complex.exp_add]
    congr 1; ring

/-! ### The Barnes factor -/

/-- Definition 2.2, eq. (7): the Barnes factor `B_h`, the meromorphic continuation of `exp F_h`. -/
noncomputable def barnesB (h : ℝ) (a : ℂ) : ℂ := (barnesE h a)⁻¹

/-- `B_h(a) = exp F_h(a)` for `Re a > 0`. -/
theorem barnesB_eq_exp (hh : 0 < h) (ha : 0 < a.re) : barnesB h a = exp (barnesF h a) := by
  rw [barnesB, barnesE_eq_exp hh ha, Complex.exp_neg, inv_inv]

/-- `B_h` is meromorphic on `ℂ`. -/
theorem meromorphic_barnesB (hh : 0 < h) (a : ℂ) : MeromorphicAt (barnesB h) a :=
  ((differentiable_barnesE hh).differentiableOn.analyticOnNhd isOpen_univ a
    (mem_univ a)).meromorphicAt.inv

/-- `B_h` is the only meromorphic continuation of `exp F_h`: a meromorphic function on `ℂ` that is
`exp F_h(a)` for `Re a > 0` agrees with `B_h` near every point, that point excepted. -/
theorem barnesB_unique (hh : 0 < h) {f : ℂ → ℂ} (hf : ∀ a, MeromorphicAt f a)
    (h1 : ∀ a : ℂ, 0 < a.re → f a = exp (barnesF h a)) (a : ℂ) : f =ᶠ[𝓝[≠] a] barnesB h := by
  have h2 : MeromorphicOn (f - barnesB h) univ := fun a _ => (hf a).sub (meromorphic_barnesB hh a)
  have h3 : meromorphicOrderAt (f - barnesB h) 1 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_right 0).mem_nhds (x := (1 : ℂ))
      (by simp [mem_ofPred_eq]))] with w hw
    rw [Pi.sub_apply, h1 w hw, barnesB_eq_exp hh hw, sub_self]
  have h4 : meromorphicOrderAt (f - barnesB h) a = ⊤ := by
    by_contra h5
    exact (h2.exists_meromorphicOrderAt_ne_top_iff_forall isConnected_univ).1 ⟨⟨a, mem_univ a⟩, h5⟩
      ⟨1, mem_univ 1⟩ h3
  rw [meromorphicOrderAt_eq_top_iff] at h4
  filter_upwards [h4] with w hw using sub_eq_zero.1 hw

/-- `B_h` has no zeros off the lattice. -/
theorem barnesB_ne_zero (hh : 0 < h) (ha : OffLattice h a) : barnesB h a ≠ 0 :=
  inv_ne_zero ((barnesE_ne_zero_iff hh).2 ha)

/-- Eq. (14) at `N = 1`, exponentiated: `B_h(a) = B_h(a + h) Γ(a)/√(2π)`. -/
theorem barnesB_step_h (hh : 0 < h) (a : ℂ) :
    barnesB h a = barnesB h (a + h) * (Gamma a / (Real.sqrt (2 * Real.pi) : ℂ)) := by
  rw [barnesB, barnesB, barnesE_step_h hh, mul_inv, mul_inv, inv_inv]
  ring

/-- Eq. (22), exponentiated: `B_h(a) = B_h(a + 1) h^{a/h - 1/2} Γ(a/h)/√(2π)`. -/
theorem barnesB_step_one (hh : 0 < h) (a : ℂ) :
    barnesB h a = barnesB h (a + 1) *
      ((h : ℂ) ^ (a / h - 1 / 2) * (Gamma (a / h) / (Real.sqrt (2 * Real.pi) : ℂ))) := by
  rw [barnesB, barnesB, barnesE_step_one hh, mul_inv, mul_inv, mul_inv, inv_inv, ← cpow_neg,
    neg_sub]
  ring

/-- Eq. (23), exponentiated: `B_h(a) = B_{1/h}(a/h) h^{-Q_h(a)}`. -/
theorem barnesB_duality (hh : 0 < h) (a : ℂ) :
    barnesB h a = barnesB h⁻¹ (a / h) * (h : ℂ) ^ (-barnesQ h a) := by
  rw [barnesB, barnesB, barnesE_duality hh, mul_inv, cpow_neg, mul_comm]

/-- The points off the lattice form a codiscrete set. -/
lemma offLattice_mem_codiscrete (hh : 0 < h) : {a | OffLattice h a} ∈ codiscrete ℂ := by
  have h1 : {a | OffLattice h a} = barnesE h ⁻¹' {0}ᶜ := by
    ext a; exact (barnesE_ne_zero_iff hh).symm
  rw [h1]
  refine ((differentiable_barnesE hh).differentiableOn.analyticOnNhd
    isOpen_univ).preimage_zero_mem_codiscrete (x := 1) ?_
  rw [barnesE_eq_exp hh (by simp)]
  exact exp_ne_zero _

end GindikinRank
