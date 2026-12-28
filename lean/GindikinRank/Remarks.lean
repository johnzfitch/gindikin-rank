/-
"The Barnes--Gindikin Symbol at Fractional Rank", the computations in Remarks 4.1, 7.1, 8.1 and 8.2:
the transport of periodic coboundaries under `h ↦ 1/h`, the envelope of the fundamental coboundaries
near the real axis, eq. (44), the two-point cell kernel, eqs. (67) to (69), and the Gram matrix of
the moment form `⟨x^a, x^b⟩ = Γ(s + a + b)` on the span of `1` and `x`.
-/
import GindikinRank.Coboundaries
import GindikinRank.Duality
import GindikinRank.Ladder
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace GindikinRank

open Finset Complex

/-! ### Remark 4.1 -/

/-- Remark 4.1: the profile at step `1/h` in the variable `u = s/h + 1 - 1/h`. -/
def dualProfile (h : ℝ) (ψ : ℂ → ℂ) (u : ℂ) : ℂ := ψ (h * u - h + 1)

/-- Remark 4.1: a profile of period `1/q` at the step `h = p/q` goes to one of period `1/p` at the
step `1/h`, and the deformations correspond under eq. (24). -/
theorem cob_duality {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {ψ : ℂ → ℂ}
    (hψ : ∀ s, ψ (s + 1 / q) = ψ s) :
    (∀ u, dualProfile ((p : ℝ) / q) ψ (u + 1 / p) = dualProfile ((p : ℝ) / q) ψ u) ∧
      ∀ r s, cob ((p : ℝ) / q) ψ r s = cob ((p : ℝ) / q)⁻¹ (dualProfile ((p : ℝ) / q) ψ)
        (r * ((p : ℝ) / q : ℝ)) (s / ((p : ℝ) / q : ℝ) + 1 - 1 / ((p : ℝ) / q : ℝ)) := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  constructor
  · intro u
    rw [dualProfile, dualProfile, ← hψ (((p : ℝ) / q : ℝ) * u - ((p : ℝ) / q : ℝ) + 1)]
    congr 1; push_cast; field_simp; ring
  · intro r s
    rw [cob, cob, dualProfile, dualProfile]
    congr 2 <;> · push_cast; field_simp; ring

/-! ### Remark 7.1 -/

lemma norm_sin_bounds (w : ℂ) : ‖sin w‖ ≤ Real.exp |w.im| ∧
    (Real.exp |w.im| - Real.exp (-|w.im|)) / 2 ≤ ‖sin w‖ := by
  have h1 : ‖exp (-w * I)‖ = Real.exp w.im := by rw [norm_exp_mul_I, neg_im, neg_neg]
  have h2 : ‖exp (w * I)‖ = Real.exp (-w.im) := norm_exp_mul_I w
  have h3 : ‖sin w‖ = ‖exp (-w * I) - exp (w * I)‖ / 2 := by
    rw [sin, norm_div, norm_mul, norm_I, mul_one, norm_ofNat]
  rw [h3]
  constructor
  · have h4 := norm_sub_le (exp (-w * I)) (exp (w * I))
    rw [h1, h2] at h4
    have h5 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.2 (le_abs_self _)
    have h6 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.2 (neg_le_abs _)
    linarith
  · have h4 := abs_norm_sub_norm_le (exp (-w * I)) (exp (w * I))
    rw [h1, h2] at h4
    refine div_le_div_of_nonneg_right (le_trans ?_ h4) two_pos.le
    rcases le_total 0 w.im with h5 | h5
    · rw [abs_of_nonneg h5]; exact le_abs_self _
    · rw [abs_of_nonpos h5, neg_neg, ← neg_sub]; exact neg_le_abs _

lemma norm_cos_bounds (w : ℂ) : ‖cos w‖ ≤ Real.exp |w.im| ∧
    (Real.exp |w.im| - Real.exp (-|w.im|)) / 2 ≤ ‖cos w‖ := by
  have h1 := norm_sin_bounds (w + Real.pi / 2)
  have h2 : (w + Real.pi / 2 : ℂ).im = w.im := by
    have : (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, add_im, ofReal_im, add_zero]
  rwa [sin_add_pi_div_two, h2] at h1

lemma exp_lower {δ y : ℝ} (h : δ ≤ |y|) : (1 - Real.exp (-(2 * δ))) / 2 * Real.exp |y| ≤
    (Real.exp |y| - Real.exp (-|y|)) / 2 := by
  have h1 : Real.exp (-|y|) = Real.exp (-(2 * |y|)) * Real.exp |y| := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(2 * |y|)) ≤ Real.exp (-(2 * δ)) := Real.exp_le_exp.2 (by linarith)
  rw [h1]
  nlinarith [Real.exp_pos |y|]

/-- The exponent of eq. (44): `πq(hR sin θ + |2b - hR sin θ|)` with `b = Im s`. -/
noncomputable def envelope (q : ℕ) (h b θ R : ℝ) : ℝ :=
  Real.pi * q * (h * R * Real.sin θ + |2 * b - h * R * Real.sin θ|)

/-- Remark 7.1, eq. (44): on the ray `r = Re^{iθ}` with `sin θ > 0` both fundamental deformations
are at most `2 e^{envelope}`, and for `hR sin θ` at a distance of at least `δ` from `0` and from
`2 Im s` they are at least a fixed positive multiple of `e^{envelope}`. -/
theorem cob_envelope {q : ℕ} (hq : 0 < q) {h θ : ℝ} (hh : 0 < h) (hθ : 0 < Real.sin θ) (s : ℂ) :
    let r : ℝ → ℂ := fun R => R * exp (θ * I)
    let E₁ := cob h (fun s => cos (2 * Real.pi * q * s))
    let E₂ := cob h (fun s => sin (2 * Real.pi * q * s))
    (∀ R, 0 ≤ R → ‖E₁ (r R) s‖ ≤ 2 * Real.exp (envelope q h s.im θ R) ∧
      ‖E₂ (r R) s‖ ≤ 2 * Real.exp (envelope q h s.im θ R)) ∧
    ∀ δ > 0, ∃ c > 0, ∀ R, δ ≤ h * R * Real.sin θ → δ ≤ |2 * s.im - h * R * Real.sin θ| →
      c * Real.exp (envelope q h s.im θ R) ≤ ‖E₁ (r R) s‖ ∧
        c * Real.exp (envelope q h s.im θ R) ≤ ‖E₂ (r R) s‖ := by
  intro r E₁ E₂
  have hπq : 0 < Real.pi * q := mul_pos Real.pi_pos (by exact_mod_cast hq)
  have i1 : ∀ R, (Real.pi * q * r R * h : ℂ).im = Real.pi * q * (h * R * Real.sin θ) := fun R => by
    have : (Real.pi * q * r R * h : ℂ) = ((Real.pi * q * h * R : ℝ) : ℂ) * exp (θ * I) := by
      simp only [r]; push_cast; ring
    rw [this, ray_im]; ring
  have i2 : ∀ R, (Real.pi * q * (2 * s - r R * h) : ℂ).im =
      Real.pi * q * (2 * s.im - h * R * Real.sin θ) := fun R => by
    have : (Real.pi * q * (2 * s - r R * h) : ℂ) = ((2 * (Real.pi * q) : ℝ) : ℂ) * s -
        ((Real.pi * q * h * R : ℝ) : ℂ) * exp (θ * I) := by
      simp only [r]; push_cast; ring
    rw [this, sub_im, ray_im, im_ofReal_mul]; ring
  have n1 : ∀ R, ‖E₁ (r R) s‖ = 2 * (‖sin (Real.pi * q * r R * h)‖ *
      ‖sin (Real.pi * q * (2 * s - r R * h))‖) := fun R => by
    simp only [E₁]
    rw [(cob_factor q h (r R) s).1, norm_mul, norm_mul, norm_neg, norm_ofNat, mul_assoc]
  have n2 : ∀ R, ‖E₂ (r R) s‖ = 2 * (‖sin (Real.pi * q * r R * h)‖ *
      ‖cos (Real.pi * q * (2 * s - r R * h))‖) := fun R => by
    simp only [E₂]
    rw [(cob_factor q h (r R) s).2, norm_mul, norm_mul, norm_ofNat, mul_assoc]
  have he : ∀ R, 0 ≤ h * R * Real.sin θ → Real.exp (envelope q h s.im θ R) =
      Real.exp |(Real.pi * q * r R * h : ℂ).im| *
        Real.exp |(Real.pi * q * (2 * s - r R * h) : ℂ).im| := fun R hR => by
    rw [i1, i2, ← Real.exp_add, abs_mul (Real.pi * q), abs_mul (Real.pi * q), abs_of_pos hπq,
      abs_of_nonneg hR, envelope, mul_add]
  constructor
  · intro R hR
    rw [n1, n2, he R (by positivity)]
    constructor <;> gcongr
    exacts [(norm_sin_bounds _).1, (norm_sin_bounds _).1, (norm_sin_bounds _).1,
      (norm_cos_bounds _).1]
  · intro δ hδ
    set c := (1 - Real.exp (-(2 * (Real.pi * q * δ)))) / 2 with hc
    have hc0 : 0 < c := by
      have : Real.exp (-(2 * (Real.pi * q * δ))) < 1 := Real.exp_lt_one_iff.2 (by
        have := mul_pos hπq hδ; linarith)
      rw [hc]; linarith
    refine ⟨2 * (c * c), by positivity, fun R h1 h2 => ?_⟩
    have g1 : Real.pi * q * δ ≤ |(Real.pi * q * r R * h : ℂ).im| := by
      rw [i1, abs_mul, abs_of_pos hπq]
      exact mul_le_mul_of_nonneg_left (h1.trans (le_abs_self _)) hπq.le
    have g2 : Real.pi * q * δ ≤ |(Real.pi * q * (2 * s - r R * h) : ℂ).im| := by
      rw [i2, abs_mul, abs_of_pos hπq]
      exact mul_le_mul_of_nonneg_left h2 hπq.le
    have k1 := (exp_lower g1).trans (norm_sin_bounds _).2
    have k2 := (exp_lower g2).trans (norm_sin_bounds _).2
    have k3 := (exp_lower g2).trans (norm_cos_bounds _).2
    rw [← hc] at k1 k2 k3
    rw [n1, n2, he R (hδ.le.trans h1)]
    constructor
    · have := mul_le_mul k1 k2 (by positivity) (norm_nonneg _)
      linarith
    · have := mul_le_mul k1 k3 (by positivity) (norm_nonneg _)
      linarith

/-- Remark 7.1: the envelope is constant up to `R₂ = 2 Im s/(h sin θ)` and has slope
`2πqh sin θ` after it. -/
theorem envelope_slope (q : ℕ) {h b θ : ℝ} (hh : 0 < h) (hθ : 0 < Real.sin θ) (R : ℝ) :
    (R ≤ 2 * b / (h * Real.sin θ) → envelope q h b θ R = 2 * Real.pi * q * b) ∧
      (2 * b / (h * Real.sin θ) ≤ R →
        envelope q h b θ R = 2 * Real.pi * q * h * Real.sin θ * R - 2 * Real.pi * q * b) := by
  have h1 : 0 < h * Real.sin θ := mul_pos hh hθ
  rw [le_div_iff₀ h1, div_le_iff₀ h1, envelope]
  constructor
  · intro h2
    rw [abs_of_nonneg (by linarith)]; ring
  · intro h2
    rw [abs_of_nonpos (by linarith)]; ring

/-! ### Remark 8.1 -/

variable {D : ℝ}

/-- The two-point cell kernel of eq. (67). -/
noncomputable def twoPoint (D : ℝ) (μ : YoungDiagram) (x y : ℝ) : ℝ :=
  cellPoly D μ x * cellPoly D μ y / (D ^ μ.card * hook D μ)

lemma pivot_eq_twoPoint (r D : ℝ) (μ : YoungDiagram) (s : ℝ) :
    pivot r D μ s = twoPoint D μ (r * D) s := rfl

/-- Remark 8.1: the kernel is nonnegative if no content lies strictly between `x` and `y`, and
positive if moreover `x` and `y` are not contents. -/
theorem twoPoint_chamber (hD : 0 < D) {x y : ℝ} (h : ∀ ξ ∈ contentSet D, ξ ∉ Set.uIoo x y)
    (μ : YoungDiagram) : 0 ≤ twoPoint D μ x y ∧
      (x ∉ contentSet D → y ∉ contentSet D → 0 < twoPoint D μ x y) := by
  have h1 : x / D * D = x := div_mul_cancel₀ x hD.ne'
  have h2 := pivot_eq_twoPoint (x / D) D μ y
  rw [h1] at h2
  rw [← h2]
  refine ⟨chamber hD (by rwa [h1]) μ, fun hx hy => ?_⟩
  exact chamber_pos hD (by rwa [h1]) (by rwa [h1]) hy μ

/-- The cell polynomial at a complex point. -/
noncomputable def cellPolyC (D : ℝ) (μ : YoungDiagram) (z : ℂ) : ℂ := ∏ c ∈ μ.cells, (z - root D c)

/-- Remark 8.1, eq. (68): the kernel at `(x, x̄)` is `|F(x)|²/(D^{|λ|} H_λ(D)) ≥ 0`. -/
theorem twoPoint_conj (hD : 0 < D) (μ : YoungDiagram) (z : ℂ) :
    cellPolyC D μ z * cellPolyC D μ (starRingEnd ℂ z) / (D ^ μ.card * hook D μ : ℝ) =
        ((‖cellPolyC D μ z‖ ^ 2 / (D ^ μ.card * hook D μ) : ℝ) : ℂ) ∧
      0 ≤ ‖cellPolyC D μ z‖ ^ 2 / (D ^ μ.card * hook D μ) := by
  have h1 : cellPolyC D μ (starRingEnd ℂ z) = starRingEnd ℂ (cellPolyC D μ z) := by
    rw [cellPolyC, cellPolyC, map_prod]
    exact prod_congr rfl fun c _ => by rw [map_sub, conj_ofReal]
  refine ⟨?_, div_nonneg (sq_nonneg _) (pivot_den_pos hD μ).le⟩
  rw [h1, mul_conj, normSq_eq_norm_sq]
  push_cast; rfl

/-- Remark 8.1, eq. (69): conjugation of partitions with `(D, x, y) ↦ (1/D, -x/D, -y/D)` multiplies
the kernel by a positive factor. -/
theorem twoPoint_transpose (hD : 0 < D) (μ : YoungDiagram) (x y : ℝ) :
    twoPoint (1 / D) μ.transpose (-x / D) (-y / D) =
        hook D μ / hook (1 / D) μ.transpose * twoPoint D μ x y ∧
      0 < hook D μ / hook (1 / D) μ.transpose := by
  refine ⟨?_, div_pos (hook_pos hD μ) (hook_pos (one_div_pos.2 hD) _)⟩
  have h1 : x / D * D = x := div_mul_cancel₀ x hD.ne'
  have h2 := pivot_transpose hD (x / D) μ y
  rw [pivot_eq_twoPoint, pivot_eq_twoPoint, h1] at h2
  rw [← h2]; congr 1; ring

/-! ### Remark 8.2 -/

/-- Remark 8.2: the matrix with the rows `(1, 2)` and `(2, 1)` has a positive diagonal and the
eigenvalue `-1`. -/
theorem single_entry_example : (∀ i, 0 < !![(1 : ℝ), 2; 2, 1] i i) ∧
    !![(1 : ℝ), 2; 2, 1].mulVec ![1, -1] = (-1 : ℝ) • ![1, -1] := by
  constructor
  · intro i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- The Gram matrix of `⟨x^a, x^b⟩ = Γ(s + a + b)` on the span of `1` and `x`. -/
noncomputable def momentGram (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => Real.Gamma (s + a.1 + b.1)

/-- Remark 8.2: `det G(s) = Γ(s) Γ(s + 1)` and `v(x)ᵀ G(s)⁻¹ v(x) = ((x - s)² + s)/Γ(s + 1)`. -/
theorem momentGram_det {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (momentGram s).det = Real.Gamma s * Real.Gamma (s + 1) ∧
      ![1, x] ⬝ᵥ ((momentGram s)⁻¹).mulVec ![1, x] =
        ((x - s) ^ 2 + s) / Real.Gamma (s + 1) := by
  have h1 : Real.Gamma (s + 1) = s * Real.Gamma s := Real.Gamma_add_one hs.ne'
  have h2 : Real.Gamma (s + 1 + 1) = (s + 1) * (s * Real.Gamma s) := by
    rw [Real.Gamma_add_one (by linarith), h1]
  have h3 : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  have h4 : (momentGram s).det = Real.Gamma s * Real.Gamma (s + 1) := by
    rw [Matrix.det_fin_two]
    simp only [momentGram, Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      add_zero, h1, h2]
    ring
  refine ⟨h4, ?_⟩
  rw [Matrix.inv_def, h4, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  simp only [momentGram, Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    add_zero, h1, h2, Matrix.smul_mulVec, dotProduct_smul]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  field_simp
  ring

/-- Remark 8.2: the surrogate `-log Γ` is concave there. -/
theorem concaveOn_surrogate :
    ConcaveOn ℝ (Set.Icc (1 / 2 : ℝ) 1) fun s => -Real.log (Real.Gamma s) :=
  (Real.convexOn_log_Gamma.subset (fun _ hx => lt_of_lt_of_le (by norm_num) hx.1)
    (convex_Icc _ _)).neg

/-- Remark 8.2: at `x = 1` the logarithm of `((x - s)² + s)/Γ(s + 1)` is not concave on
`[1/2, 1]`. -/
theorem not_concaveOn_moment : ¬ ConcaveOn ℝ (Set.Icc (1 / 2 : ℝ) 1)
    fun s => Real.log (((1 - s) ^ 2 + s) / Real.Gamma (s + 1)) := by
  intro hc
  have hG : ∀ x : ℝ, 0 < x → 0 < Real.Gamma x := fun _ => Real.Gamma_pos_of_pos
  have h1 := @hc.2 (1 / 2) (by norm_num) 1 (by norm_num) (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at h1
  norm_num at h1
  have hh := Real.Gamma_one_half_eq
  have g1 : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hh]; ring
  have g2 : Real.Gamma (7 / 2) = 15 / 8 * Real.sqrt Real.pi := by
    rw [show (7 / 2 : ℝ) = 3 / 2 + 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num), g1]; ring
  have g3 : Real.Gamma (11 / 4) = 7 / 4 * Real.Gamma (7 / 4) := by
    rw [show (11 / 4 : ℝ) = 7 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hp2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hG' := hG (7 / 4) (by norm_num)
  have h2 := @Real.convexOn_log_Gamma.2 (11 / 4) (by norm_num) (7 / 2) (by norm_num) (2 / 3)
    (1 / 3) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul, Function.comp] at h2
  norm_num at h2
  rw [g2, g3] at h2
  rw [g1] at h1
  generalize Real.sqrt Real.pi = p at *
  generalize Real.Gamma (7 / 4) = G at *
  have h3 : Real.log (2 ^ 3) ≤ Real.log ((7 / 4 * G) ^ 2 * (15 / 8 * p)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; linarith
  have h4 : Real.log (3 / 4 / (p / 2)) ≤ Real.log ((13 / 16 / G) ^ 2) := by
    rw [Real.log_pow]; push_cast; linarith
  have h5 := (Real.log_le_log_iff (by positivity) (by positivity)).1 h3
  have h6 := (Real.log_le_log_iff (by positivity) (by positivity)).1 h4
  have h7 : 3 / 4 * G ^ 2 ≤ (13 / 16) ^ 2 * (p / 2) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at h6
    exact h6
  have h8 : 3 / 4 * G ^ 2 * p ≤ (13 / 16) ^ 2 * (Real.pi / 2) := by
    rw [← hp2]
    nlinarith [mul_le_mul_of_nonneg_right h7 hp.le]
  nlinarith [Real.pi_lt_d2]

end GindikinRank
