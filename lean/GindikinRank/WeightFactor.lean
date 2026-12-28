/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 8.2: the factor between the pivots and the
weights of the Jack `z`-measures.

By Proposition 8.3 the factor is `(rs)_n H(λ,D)/n!`. The section begins with this factor and says
that its sign depends only on the degree. The factor itself is not constant on each degree, because
the hook product `H(λ,D)`, eq. (63), is not. For the partitions `(4)`, `(2,2)`, `(1,1,1,1)` of `4`
it is `24`, `2(D+1)(D+2)` and `(D+1)(2D+1)(3D+1)`, and these numbers are not all equal for any
`D > 0`.
What is constant on each degree is the sign of the factor (`sign_pivot_eq_zWeight`).
-/
import GindikinRank.Blocks
import GindikinRank.Pairing

namespace GindikinRank

open Finset

variable {D : ℝ}

/-- The hook product `H(λ, D)` of `λ = (m^n)`. -/
lemma hookBO_block (D : ℝ) (n m : ℕ) :
    hookBO D (block n m) = ∏ i ∈ range n, rising (i * D + 1) m := by
  have h1 : hookBO D (block n m) = ∏ i ∈ range n, ∏ j ∈ range m,
      (((m - 1 - j : ℕ) : ℝ) + ((n - 1 - i : ℕ) : ℝ) * D + 1) := by
    have h2 : ∀ c ∈ range n ×ˢ range m, ((arm (block n m) c : ℝ) + leg (block n m) c * D + 1) =
        ((m - 1 - c.2 : ℕ) : ℝ) + ((n - 1 - c.1 : ℕ) : ℝ) * D + 1 := fun c hc => by
      obtain ⟨h3, h4⟩ := mem_product.1 hc
      rw [arm, leg, rowLen_block (mem_range.1 h3), colLen_block (mem_range.1 h4)]
      rw [show m - (c.2 + 1) = m - 1 - c.2 by omega, show n - (c.1 + 1) = n - 1 - c.1 by omega]
    rw [hookBO, ← prod_product', ← prod_congr rfl h2]
    rfl
  rw [h1, ← prod_range_reflect]
  refine prod_congr rfl fun i hi => ?_
  rw [rising_eq_prod, ← prod_range_reflect]
  refine prod_congr rfl fun j hj => ?_
  have h3 : n - 1 - (n - 1 - i) = i := by have := mem_range.1 hi; omega
  have h4 : m - 1 - (m - 1 - j) = j := by have := mem_range.1 hj; omega
  rw [h3, h4]; ring

/-- For no `D > 0` is the hook product `H(λ, D)` constant on the partitions of `4`. -/
theorem hookBO_not_const (hD : 0 < D) :
    ¬ ∃ K : ℝ, ∀ μ : YoungDiagram, μ.card = 4 → hookBO D μ = K := by
  rintro ⟨K, h⟩
  have h1 := h (block 1 4) (card_block 1 4)
  have h2 := h (block 2 2) (card_block 2 2)
  have h3 := h (block 4 1) (card_block 4 1)
  rw [hookBO_block] at h1 h2 h3
  simp only [rising_eq_prod, prod_range_succ, prod_range_zero] at h1 h2 h3
  push_cast at h1 h2 h3
  have h4 : (D - 2) * (D + 5) = 0 := by linear_combination (h2 - h1) / 2
  have h5 : D = 2 := by
    rcases mul_eq_zero.1 h4 with h5 | h5 <;> linarith
  rw [h5] at h1 h3
  linarith

/-- Section 8.2: where all pivots are positive, they are not the weights `M^{(n)}_{rD,s,D}(λ)` of
eq. (64) up to a factor that depends only on the degree `n = |λ|`. The factor of eq. (65) is
`(rs)_n H(λ,D)/n!`. -/
theorem pivot_ne_const_mul_zWeight (hD : 0 < D) {r s : ℝ} (h : ∀ μ, 0 < pivot r D μ s) :
    ¬ ∃ K : ℕ → ℝ, ∀ μ, pivot r D μ s = K μ.card * zWeight (r * D) s D μ := by
  rintro ⟨K, hK⟩
  have h0 : 0 < r * s := by
    have h1 := h (rect (0, 0))
    rwa [pivot_one_box hD] at h1
  have h1 : 0 < rising (r * s) 4 := by
    rw [rising_eq_prod]; exact prod_pos fun a _ => by positivity
  refine hookBO_not_const hD ⟨K 4 * 24 / rising (r * s) 4, fun μ hμ => ?_⟩
  have h2 := pivot_eq_zWeight hD r s μ (by rw [hμ]; exact h1.ne')
  have h3 := hK μ
  have h4 : zWeight (r * D) s D μ ≠ 0 := fun h4 => (h μ).ne' (by rw [h3, h4, mul_zero])
  rw [hμ] at h2 h3
  have h5 := mul_right_cancel₀ h4 (h2.symm.trans h3)
  have h6 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h6, div_eq_iff (by norm_num)] at h5
  rw [eq_div_iff h1.ne', ← h5, mul_comm]

/-- The hypothesis of the previous theorem holds for `D = 1`, `r = s = 1/2`. -/
example : ∀ μ, 0 < pivot (1 / 2) 1 μ (1 / 2) := fun μ => by
  have h1 : ∀ x : ℝ, x = 1 / 2 → cellPoly 1 μ x ≠ 0 := fun x hx =>
    prod_ne_zero_iff.2 fun c _ h2 => by
      rw [root, hx] at h2
      have h3 : (1 : ℝ) + 2 * c.2 = 2 * c.1 := by linarith
      have h4 : 1 + 2 * c.2 = 2 * c.1 := by exact_mod_cast h3
      omega
  have h2 : (1 / 2 : ℝ) * 1 = 1 / 2 := by norm_num
  rw [pivot, h2]
  exact div_pos (mul_self_pos.2 (h1 _ rfl)) (mul_pos (pow_pos one_pos _) (hook_pos one_pos μ))

end GindikinRank
