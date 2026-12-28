/-
"The Barnes--Gindikin Symbol at Fractional Rank": arithmetic of the content set
`Λ_D = {(i-1)D - (j-1)}`. At a rational step `D = a/b` in lowest terms it is `b⁻¹ℤ`
(Theorem 8.4), and the cells with a given root form a chain with difference `(b, a)`. At an
irrational step a root determines its cell, and the roots are dense, with arbitrarily late rows.
-/
import GindikinRank.Cells
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

namespace GindikinRank

open Finset

variable {r D s : ℝ} {N : ℕ} {c c' c₀ c₁ : ℕ × ℕ}

/-! ### Least cells -/

/-- Among the cells with a given root there is one in the first row possible. -/
lemma exists_min_fst (h : ∃ c, root D c = s) :
    ∃ c, root D c = s ∧ ∀ c', root D c' = s → c.1 ≤ c'.1 := by
  classical
  have h1 : ∃ p, ∃ c : ℕ × ℕ, c.1 = p ∧ root D c = s := let ⟨c, hc⟩ := h; ⟨_, c, rfl, hc⟩
  obtain ⟨c, h2, h3⟩ := Nat.find_spec h1
  exact ⟨c, h3, fun c' h4 => h2 ▸ Nat.find_min' h1 ⟨c', rfl, h4⟩⟩

/-- The cells with a given root have a coordinatewise least element, if there are any. -/
theorem exists_isLeast_root (hD : 0 < D) (h : s ∈ contentSet D) :
    ∃ c₀, IsLeast {c | root D c = s} c₀ := by
  obtain ⟨c, h1, h2⟩ := exists_min_fst h
  exact ⟨c, h1, fun c' h3 => (le_iff_fst hD (h3.trans h1.symm).le).2 (h2 c' h3)⟩

/-! ### Rational steps -/

section Rational

variable {a b : ℕ}

lemma root_rat (hb : 0 < b) (c : ℕ × ℕ) :
    root ((a : ℝ) / b) c = (((c.1 * a : ℤ) - c.2 * b : ℤ) : ℝ) / b := by
  have : (b : ℝ) ≠ 0 := by positivity
  rw [root]; push_cast; field_simp

/-- Theorem 8.4: at `D = a/b` in lowest terms the content set is the content grid `b⁻¹ℤ`. -/
theorem contentSet_rat (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    contentSet ((a : ℝ) / b) = Set.range fun m : ℤ => (m : ℝ) / b := by
  ext y
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨_, (root_rat hb c).symm⟩
  · rintro ⟨m, rfl⟩
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hab
    have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
    set T : ℤ := |m * u| + |m * v| with hT
    have h1 : 0 ≤ m * u + T * b := by
      have := neg_abs_le (m * u); have := abs_nonneg (m * v); have := abs_nonneg (m * u)
      nlinarith
    have h2 : 0 ≤ T * a - m * v := by
      have := le_abs_self (m * v); have := abs_nonneg (m * v); have := abs_nonneg (m * u)
      nlinarith
    refine ⟨((m * u + T * b).toNat, (T * a - m * v).toNat), ?_⟩
    rw [root_rat hb, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
    congr 2
    linear_combination m * huv

/-- At `D = a/b` in lowest terms, `rD` is a cell root if and only if `ar` is an integer. -/
theorem mem_contentSet_rat (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    r * ((a : ℝ) / b) ∈ contentSet ((a : ℝ) / b) ↔ ∃ m : ℤ, a * r = m := by
  have : (b : ℝ) ≠ 0 := by positivity
  rw [contentSet_rat ha hb hab]
  refine exists_congr fun m => ?_
  dsimp only
  rw [div_eq_iff this, mul_assoc, div_mul_cancel₀ _ this, mul_comm, eq_comm]

/-- At `D = a/b` in lowest terms the cells with the root of `c₀` are the `c₀ + t(b, a)`, `t ∈ ℤ`
that have nonnegative coordinates; those below `c₀` and above it are given by `t ≥ 0`. -/
lemma eq_add_of_root_eq (hb : 0 < b) (hab : a.Coprime b)
    (h : root ((a : ℝ) / b) c = root ((a : ℝ) / b) c₀) (hle : c₀ ≤ c) :
    ∃ t : ℕ, c = (c₀.1 + t * b, c₀.2 + t * a) := by
  have hb' : (b : ℝ) ≠ 0 := by positivity
  rw [root_rat hb, root_rat hb, div_left_inj' hb', Int.cast_inj] at h
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hle.1
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hle.2
  have h1 : p * a = q * b := by rw [hp, hq] at h; push_cast at h; zify; linarith
  obtain ⟨t, rfl⟩ : b ∣ p := (hab.symm.dvd_of_dvd_mul_right (Dvd.intro_left q h1.symm))
  refine ⟨t, Prod.ext (by rw [hp, mul_comm]) ?_⟩
  have h2 : q = t * a := by
    apply Nat.eq_of_mul_eq_mul_right hb; rw [← h1]; ring
  rw [hq, h2]

lemma root_add_mul (hb : 0 < b) (c : ℕ × ℕ) (t : ℕ) :
    root ((a : ℝ) / b) (c.1 + t * b, c.2 + t * a) = root ((a : ℝ) / b) c := by
  rw [root_rat hb, root_rat hb]
  congr 2
  push_cast; ring

/-- Proposition 9.6, eq. (88): at `D = a/b` in lowest terms the cells with a given root are
exactly `c₀ + t(b, a)`, `t ≥ 0`, where `c₀` is the least one. -/
theorem cells_eq_range_rat (hb : 0 < b) (hab : a.Coprime b)
    (h : IsLeast {c | root ((a : ℝ) / b) c = s} c₀) :
    {c | root ((a : ℝ) / b) c = s} = Set.range fun t : ℕ => (c₀.1 + t * b, c₀.2 + t * a) := by
  ext c
  constructor
  · intro hc
    obtain ⟨t, ht⟩ := eq_add_of_root_eq hb hab (hc.trans h.1.symm) (h.2 hc)
    exact ⟨t, ht.symm⟩
  · rintro ⟨t, rfl⟩
    exact (root_add_mul hb c₀ t).trans h.1

end Rational

/-- A positive rational step in lowest terms. -/
lemma exists_coprime_of_rat (hD : 0 < D) (h : ∃ q : ℚ, D = q) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ D = (a : ℝ) / b := by
  obtain ⟨q, rfl⟩ := h
  have hq : 0 < q := by exact_mod_cast hD
  have hn : 0 < q.num := Rat.num_pos.2 hq
  refine ⟨q.num.toNat, q.den, by omega, q.den_pos, ?_, ?_⟩
  · have := q.reduced
    rwa [← Int.toNat_of_nonneg hn.le, Int.natAbs_natCast] at this
  · have h1 : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hn.le
    rw [h1]; exact_mod_cast (Rat.num_div_den q).symm

/-- A natural step is the rational step `D/1`. -/
lemma contentSet_nat {D : ℕ} (hD : 0 < D) :
    contentSet (D : ℝ) = Set.range fun m : ℤ => (m : ℝ) := by
  have := contentSet_rat (a := D) (b := 1) hD one_pos (Nat.coprime_one_right D)
  simpa using this

/-! ### Irrational steps -/

/-- At an irrational step a root determines its cell. -/
theorem root_injective (h : Irrational D) : Function.Injective (root D) := by
  intro c c' hc
  simp only [root] at hc
  have h1 : c.1 = c'.1 := by
    by_contra hne
    have h2 : ((c.1 : ℝ) - c'.1) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
    refine h ⟨((c.2 : ℚ) - c'.2) / ((c.1 : ℚ) - c'.1), ?_⟩
    push_cast
    rw [div_eq_iff h2]; linarith
  have h3 : (c.2 : ℝ) = c'.2 := by rw [h1] at hc; linarith
  exact Prod.ext h1 (by exact_mod_cast h3)

/-- At an irrational step the roots are dense, and every interval contains the root of a cell in
an arbitrarily late row. -/
theorem exists_root_near (hD : 0 < D) (h : Irrational D) {u v : ℝ} (huv : u < v) (P : ℕ) :
    ∃ c : ℕ × ℕ, P ≤ c.1 ∧ root D c ∈ Set.Ioo u v := by
  have hd : Dense (AddSubgroup.closure {D, 1} : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff, div_one]; exact h
  obtain ⟨e, he, h0, h1⟩ := hd.exists_between (sub_pos.2 huv)
  obtain ⟨m, n, hmn⟩ := AddSubgroup.mem_closure_pair.1 he
  simp only [zsmul_eq_mul, mul_one] at hmn
  -- a point `p₀ D - q₀` to start from, and `j` steps of length `e` towards the interval
  have key : ∀ p₀ : ℕ, v ≤ p₀ * D → ∀ (M : ℕ) (w q : ℤ), P ≤ p₀ →
      u < p₀ * D - w + (M * D - q) → (p₀ : ℝ) * D - w + (M * D - q) < v →
      ∃ c : ℕ × ℕ, P ≤ c.1 ∧ root D c ∈ Set.Ioo u v := by
    intro p₀ hp M w q hP h2 h3
    have h4 : (0 : ℝ) < (w + q : ℤ) := by
      push_cast
      have : (0 : ℝ) ≤ M * D := by positivity
      linarith
    have h5 : 0 < w + q := by exact_mod_cast h4
    have h6 : (((w + q).toNat : ℕ) : ℝ) = (w + q : ℤ) := by exact_mod_cast Int.toNat_of_nonneg h5.le
    refine ⟨(p₀ + M, (w + q).toNat), by simp; omega, ?_⟩
    simp only [root, h6]
    push_cast
    exact ⟨by linarith, by linarith⟩
  obtain ⟨p₀, hp₀⟩ := exists_nat_ge (max (P : ℝ) (v / D))
  have hP : P ≤ p₀ := by exact_mod_cast (le_max_left _ _).trans hp₀
  have hv : v ≤ p₀ * D := (div_le_iff₀ hD).1 ((le_max_right _ _).trans hp₀)
  rcases le_or_gt 0 m with hm | hm
  · -- `e = mD + n` with `m ≥ 0`: start below `u`
    obtain ⟨w, hw⟩ := exists_int_ge (p₀ * D - u)
    obtain ⟨j, hj, -⟩ := existsUnique_add_zsmul_mem_Ioc h0 (p₀ * D - w) u
    simp only [zsmul_eq_mul, Set.mem_Ioc] at hj
    have hj0 : 0 < j := by
      by_contra hn
      have : (j : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hn
      nlinarith [hj.1]
    refine key p₀ hv (j * m).toNat w (-(j * n)) hP ?_ ?_ <;>
    · have h7 : (((j * m).toNat : ℕ) : ℝ) = (j * m : ℤ) := by
        exact_mod_cast Int.toNat_of_nonneg (by positivity)
      rw [h7]; push_cast
      have : (j : ℝ) * e = j * m * D + j * n := by rw [← hmn]; ring
      linarith [hj.1, hj.2]
  · -- `e = mD + n` with `m < 0`: start above `v`
    obtain ⟨w, hw⟩ := exists_int_le (p₀ * D - v)
    obtain ⟨j, hj, -⟩ := existsUnique_add_zsmul_mem_Ioc h0 (p₀ * D - w) u
    simp only [zsmul_eq_mul, Set.mem_Ioc] at hj
    have hj0 : j < 0 := by
      by_contra hn
      have : (0 : ℝ) ≤ j := by exact_mod_cast not_lt.1 hn
      nlinarith [hj.2]
    refine key p₀ hv (j * m).toNat w (-(j * n)) hP ?_ ?_ <;>
    · have h7 : (((j * m).toNat : ℕ) : ℝ) = (j * m : ℤ) := by
        exact_mod_cast Int.toNat_of_nonneg (mul_pos_of_neg_of_neg hj0 hm).le
      rw [h7]; push_cast
      have : (j : ℝ) * e = j * m * D + j * n := by rw [← hmn]; ring
      linarith [hj.1, hj.2]

/-- The content set is countable. -/
lemma countable_contentSet (D : ℝ) : (contentSet D).Countable := Set.countable_range _

/-! ### Finitely many cells -/

lemma finite_area_le (N : ℕ) : {c : ℕ × ℕ | area c ≤ N}.Finite := by
  refine ((Finset.range N ×ˢ Finset.range N).finite_toSet).subset fun c hc => ?_
  simp only [Set.mem_ofPred_eq, area] at hc
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
  constructor
  · nlinarith [Nat.zero_le (c.1 * c.2)]
  · nlinarith [Nat.zero_le (c.1 * c.2)]

/-- In a given range of rows only finitely many cells have a root above a given bound. -/
lemma finite_row_le (D y : ℝ) (p : ℕ) : {c : ℕ × ℕ | c.1 ≤ p ∧ y ≤ root D c}.Finite := by
  refine ((Finset.range (p + 1)).finite_toSet.biUnion (t := fun i =>
    (fun q : ℕ => (i, q)) '' {q : ℕ | (q : ℝ) ≤ i * D - y}) fun i _ => ?_).subset ?_
  · refine Set.Finite.image _ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (i * D - y)
    exact (Set.finite_Iic n).subset fun q (hq : (q : ℝ) ≤ _) => by exact_mod_cast hq.trans hn
  · rintro ⟨i, q⟩ ⟨h1, h2⟩
    simp only [root] at h2
    simp only [Set.mem_iUnion]
    refine ⟨i, by simpa [Nat.lt_succ_iff] using h1, q, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq]; linarith

end GindikinRank
