/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3, for Corollary 12.4: the
orthogonality of the Laguerre symmetric functions.

For the form of `PivotForm.lean` and `Δ = lowOp D r s`, the main result is
`(e^Δ f, e^Δ g) = [e^Δ (f g)]_0` (`pivForm_expLow`). So the functions `L_λ = e^{-Δ} P_λ` are
orthogonal for `(f, g) ↦ [e^Δ (f g)]_0`.

The paper cites Korotkikh for the orthogonality. The proof here is a different one. It needs that
multiplication by every `p_k` is symmetric for `(e^Δ f, e^Δ g)`. For `p_1` this follows from
`e^Δ p_1 = (p_1 + 2 N + r s + Δ) e^Δ`. With the derivation `V`, `V p_k = k p_{k+1}`, one finds
`(e^Δ V f, e^Δ g) + (e^Δ f, e^Δ V g) = (e^Δ (p_2 - (c/2) p_1) f, e^Δ g)` for a constant `c`
(`pivForm_exp_derV`). The other `p_k` follow by induction from `[V, p_k] = k p_{k+1}`.
-/
import JackFunctions.LaguerreFunctions

namespace JackFunctions

open Finset MvPolynomial GindikinRank

variable {D r s : ℝ} {μ ν : YoungDiagram}

/-! ### The commutators with `Δ` -/

section Ring

variable {R : Type*} [Ring R]

lemma comm_jacobi (a b c : R) : a * (b * c - c * b) - (b * c - c * b) * a =
    ((a * b - b * a) * c - c * (a * b - b * a)) +
      (b * (a * c - c * a) - (a * c - c * a) * b) := by
  noncomm_ring

variable [Algebra ℝ R] {κ : ℝ} {L C A N V W Q : R}

/-- `[T, 2 N + κ] = 2 j T` if `[T, N] = j T`. -/
lemma comm_deg {T : R} {j : ℝ} (h : T * N - N * T = j • T) :
    T * ((2 : ℝ) • N + κ • 1) - ((2 : ℝ) • N + κ • 1) * T = (2 * j) • T := by
  have h1 : T * ((2 : ℝ) • N + κ • 1) - ((2 : ℝ) • N + κ • 1) * T =
      (2 : ℝ) • (T * N - N * T) := by
    rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_one,
      one_mul]
    module
  rw [h1, h, smul_smul]

lemma comm_mul_deg {a b : R} {i j : ℝ} (h1 : a * N - N * a = i • a) (h2 : b * N - N * b = j • b) :
    (a * b - b * a) * N - N * (a * b - b * a) = (i + j) • (a * b - b * a) := by
  have h3 : (a * b - b * a) * N - N * (a * b - b * a) = (a * (b * N - N * b) +
      (a * N - N * a) * b) - (b * (a * N - N * a) + (b * N - N * b) * a) := by noncomm_ring
  rw [h3, h1, h2, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
  module

lemma chain_ring (hA : L * A - A * L = (2 : ℝ) • N + κ • 1) (hN : L * N - N * L = L)
    (hC : C * N = N * C) (hV : V = D • (C * A - A * C)) (hW : W = D • (L * C - C * L))
    (hQ : Q = L * W - W * L) :
    L * V - V * L = W * A - A * W ∧
    L * (W * A - A * W) - (W * A - A * W) * L = (Q * A - A * Q) + (2 : ℝ) • W ∧
    L * ((Q * A - A * Q) + (2 : ℝ) • W) - ((Q * A - A * Q) + (2 : ℝ) • W) * L =
      ((L * Q - Q * L) * A - A * (L * Q - Q * L)) + (6 : ℝ) • Q := by
  have hN' : L * N - N * L = (1 : ℝ) • L := by rw [hN, one_smul]
  have hC' : C * N - N * C = (0 : ℝ) • C := by rw [hC, sub_self, zero_smul]
  have hWN : W * N - N * W = (1 : ℝ) • W := by
    have h := comm_mul_deg hN' hC'
    rw [hW, smul_mul_assoc, mul_smul_comm, ← smul_sub, h, add_zero, smul_comm]
  have hQN : Q * N - N * Q = (2 : ℝ) • Q := by
    rw [hQ, comm_mul_deg hN' hWN]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · have h1 : L * V - V * L = D • (L * (C * A - A * C) - (C * A - A * C) * L) := by
      rw [hV, mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [h1, comm_jacobi, hA, comm_deg hC', mul_zero, zero_smul, add_zero, hW, smul_mul_assoc,
      mul_smul_comm, smul_sub]
  · rw [comm_jacobi, hA, comm_deg hWN, ← hQ, mul_one]
  · have h1 : L * ((Q * A - A * Q) + (2 : ℝ) • W) - ((Q * A - A * Q) + (2 : ℝ) • W) * L =
        (L * (Q * A - A * Q) - (Q * A - A * Q) * L) + (2 : ℝ) • (L * W - W * L) := by
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
    rw [h1, comm_jacobi, hA, comm_deg hQN, ← hQ]
    module

end Ring

/-! ### The adjoint operators -/

/-- The adjoint `W` of `V`. -/
noncomputable def adjV (D r s : ℝ) : Module.End ℝ SymF :=
  D • (lowOp D r s * lapOp (1 / D) - lapOp (1 / D) * lowOp D r s)

/-- The adjoint `Q` of the multiplication by `p_2`. -/
noncomputable def adjQ (D r s : ℝ) : Module.End ℝ SymF :=
  lowOp D r s * adjV D r s - adjV D r s * lowOp D r s

/-- `X = [W, p_1]`. -/
noncomputable def opX (D r s : ℝ) : Module.End ℝ SymF :=
  adjV D r s * mulOp (X 0) - mulOp (X 0) * adjV D r s

/-- `Y = [Q, p_1] + 2 W`. -/
noncomputable def opY (D r s : ℝ) : Module.End ℝ SymF :=
  (adjQ D r s * mulOp (X 0) - mulOp (X 0) * adjQ D r s) + (2 : ℝ) • adjV D r s

lemma derV_eq (hD : 0 < D) : derOp derV =
    D • (lapOp (1 / D) * mulOp (X 0) - mulOp (X 0) * lapOp (1 / D)) := by
  rw [lap_mulOp_zero (one_div_pos.2 hD).ne', smul_smul, mul_one_div_cancel hD.ne', one_smul]

lemma chain_low (hD : 0 < D) (r s : ℝ) :
    lowOp D r s * derOp derV - derOp derV * lowOp D r s = opX D r s ∧
    lowOp D r s * opX D r s - opX D r s * lowOp D r s = opY D r s ∧
    lowOp D r s * opY D r s - opY D r s * lowOp D r s =
      ((lowOp D r s * adjQ D r s - adjQ D r s * lowOp D r s) * mulOp (X 0) -
        mulOp (X 0) * (lowOp D r s * adjQ D r s - adjQ D r s * lowOp D r s)) +
          (6 : ℝ) • adjQ D r s :=
  chain_ring (lowOp_comm_zero hD r s) (lowOp_comm_derN hD r s)
    (lap_mul_derN (one_div_pos.2 hD)) (derV_eq hD) rfl rfl

lemma chain_V (hD : 0 < D) (r s : ℝ) (f : SymF) :
    lowOp D r s (derV f) = derV (lowOp D r s f) + opX D r s f :=
  sub_eq_iff_eq_add'.1 (LinearMap.congr_fun (chain_low hD r s).1 f)

lemma chain_X (hD : 0 < D) (r s : ℝ) (f : SymF) :
    lowOp D r s (opX D r s f) = opX D r s (lowOp D r s f) + opY D r s f :=
  sub_eq_iff_eq_add'.1 (LinearMap.congr_fun (chain_low hD r s).2.1 f)

lemma chain_Y (hD : 0 < D) (r s : ℝ) (f : SymF) :
    lowOp D r s (opY D r s f) = opY D r s (lowOp D r s f) +
      (((lowOp D r s (adjQ D r s (X 0 * f)) - adjQ D r s (lowOp D r s (X 0 * f))) -
        X 0 * (lowOp D r s (adjQ D r s f) - adjQ D r s (lowOp D r s f))) +
          (6 : ℝ) • adjQ D r s f) :=
  sub_eq_iff_eq_add'.1 (LinearMap.congr_fun (chain_low hD r s).2.2 f)

lemma chain_p (hD : 0 < D) (r s : ℝ) (f : SymF) : lowOp D r s (X 0 * f) =
    X 0 * lowOp D r s f + ((2 : ℝ) • derN f + (r * s) • f) :=
  sub_eq_iff_eq_add'.1 (LinearMap.congr_fun (lowOp_comm_zero hD r s) f)

lemma chain_p2 (hD : 0 < D) (r s : ℝ) (f : SymF) : lowOp D r s (X 1 * f) =
    X 1 * lowOp D r s f + ((4 : ℝ) • derV f + (2 * (r * D + s + 1 - D)) • (X 0 * f)) :=
  sub_eq_iff_eq_add'.1 (LinearMap.congr_fun (lowOp_comm_one hD r s) f)

lemma chain_N (hD : 0 < D) (r s : ℝ) (f : SymF) :
    lowOp D r s (derN f) = derN (lowOp D r s f) + lowOp D r s f :=
  sub_eq_iff_eq_add'.1 (LinearMap.congr_fun (lowOp_comm_derN hD r s) f)

lemma derV_X_mul (k : ℕ) (f : SymF) :
    derV (X k * f) = X k * derV f + ((k : ℝ) + 1) • (X (k + 1) * f) := by
  rw [Derivation.leibniz, derV_X, smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_comm f]

lemma pivForm_X_mul_right (hD : 0 < D) (r s : ℝ) (f g : SymF) :
    pivForm hD r s f (X 0 * g) = pivForm hD r s (lowOp D r s f) g := by
  rw [pivForm_comm, pivForm_X_mul, pivForm_comm]

lemma pivForm_adjV (hD : 0 < D) (r s : ℝ) (h f : SymF) :
    pivForm hD r s h (adjV D r s f) = pivForm hD r s (derV h) f := by
  have h1 : adjV D r s f = D • (lowOp D r s (lap (1 / D) f) - lap (1 / D) (lowOp D r s f)) := rfl
  have h2 : derV h = D • (lap (1 / D) (X 0 * h) - X 0 * lap (1 / D) h) :=
    LinearMap.congr_fun (derV_eq hD) h
  rw [h1, h2]
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, pivForm_lap,
    pivForm_X_mul]

lemma pivForm_adjQ (hD : 0 < D) (r s : ℝ) (h f : SymF) :
    pivForm hD r s h (adjQ D r s f) = pivForm hD r s (X 1 * h) f := by
  have h1 : adjQ D r s f = lowOp D r s (adjV D r s f) - adjV D r s (lowOp D r s f) := rfl
  have h2 := derV_X_mul 0 h
  rw [Nat.cast_zero, zero_add, zero_add, one_smul] at h2
  rw [h1, map_sub, ← pivForm_X_mul, pivForm_adjV, pivForm_adjV, ← pivForm_X_mul, h2, map_add,
    LinearMap.add_apply]
  ring

/-- `[Δ, Q] = 0` up to terms orthogonal to everything. -/
lemma pivForm_comm_adjQ (hD : 0 < D) (r s : ℝ) (h f : SymF) :
    pivForm hD r s h (lowOp D r s (adjQ D r s f)) =
      pivForm hD r s h (adjQ D r s (lowOp D r s f)) := by
  rw [← pivForm_X_mul, pivForm_adjQ, pivForm_adjQ, ← pivForm_X_mul, mul_left_comm]

/-- `[Δ, Y] = 6 Q` up to terms orthogonal to everything. -/
lemma pivForm_chain_Y (hD : 0 < D) (r s : ℝ) (h f : SymF) :
    pivForm hD r s h (lowOp D r s (opY D r s f)) =
      pivForm hD r s h (opY D r s (lowOp D r s f)) + 6 * pivForm hD r s h (adjQ D r s f) := by
  rw [chain_Y hD]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, pivForm_X_mul_right,
    pivForm_comm_adjQ hD r s]
  ring

/-! ### Multiplication by the power sums is symmetric -/

/-- `e^Δ p_1 = (p_1 + 2 N + r s + Δ) e^Δ`. -/
lemma pivForm_exp_p (hD : 0 < D) (r s : ℝ) (h f : SymF) :
    pivForm hD r s h (expLow D r s 1 (X 0 * f)) =
      pivForm hD r s h (X 0 * expLow D r s 1 f) +
        (2 * pivForm hD r s h (derN (expLow D r s 1 f)) +
          r * s * pivForm hD r s h (expLow D r s 1 f)) +
        pivForm hD r s h (lowOp D r s (expLow D r s 1 f)) := by
  have h1 := pivForm_expLow_chain hD r s (fun i => match i with
    | 0 => mulOp (X 0)
    | 1 => (2 : ℝ) • derOp derN + (r * s) • 1
    | 2 => lowOp D r s
    | _ => 0) (fun i h f => by
      rcases i with _ | _ | _ | i
      · have := congrArg (pivForm hD r s h) (chain_p hD r s f)
        rw [map_add] at this
        simpa using this
      · have := chain_N hD r s f
        simp [this]; ring
      · simp
      · simp) (fun i h f hi => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
        rw [show 5 + k = k + 4 + 1 by omega]; simp) h f
  simp only [sum_range_succ, range_zero, sum_empty] at h1
  simpa using h1

/-- `e^Δ V = (V + X + Y/2 + Q) e^Δ`. -/
lemma pivForm_exp_V (hD : 0 < D) (r s : ℝ) (h f : SymF) :
    pivForm hD r s h (expLow D r s 1 (derV f)) =
      pivForm hD r s h (derV (expLow D r s 1 f)) + pivForm hD r s h (opX D r s (expLow D r s 1 f)) +
        1 / 2 * pivForm hD r s h (opY D r s (expLow D r s 1 f)) +
        pivForm hD r s h (adjQ D r s (expLow D r s 1 f)) := by
  have h1 := pivForm_expLow_chain hD r s (fun i => match i with
    | 0 => derOp derV
    | 1 => opX D r s
    | 2 => (1 / 2 : ℝ) • opY D r s
    | 3 => adjQ D r s
    | _ => 0) (fun i h f => by
      rcases i with _ | _ | _ | _ | i
      · simp [chain_V hD r s f]
      · simp [chain_X hD r s f]; ring
      · simp [pivForm_chain_Y hD r s h f]; ring
      · simp [pivForm_comm_adjQ hD r s h f]
      · simp) (fun i h f hi => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
        rw [show 5 + k = k + 4 + 1 by omega]; simp) h f
  simp only [sum_range_succ, range_zero, sum_empty] at h1
  simpa using h1

/-- `e^Δ p_2 = (p_2 + (4 V + c p_1) + (2 X + c N + c r s / 2) + (2 Y / 3 + c Δ / 3) + Q) e^Δ` with
`c = 2 (r D + s + 1 - D)`. -/
lemma pivForm_exp_p2 (hD : 0 < D) (r s : ℝ) (h f : SymF) {c : ℝ}
    (hc : c = 2 * (r * D + s + 1 - D)) :
    pivForm hD r s h (expLow D r s 1 (X 1 * f)) =
      pivForm hD r s h (X 1 * expLow D r s 1 f) +
        (4 * pivForm hD r s h (derV (expLow D r s 1 f)) +
          c * pivForm hD r s h (X 0 * expLow D r s 1 f)) +
        (2 * pivForm hD r s h (opX D r s (expLow D r s 1 f)) +
          (c * pivForm hD r s h (derN (expLow D r s 1 f)) +
            c * (r * s) / 2 * pivForm hD r s h (expLow D r s 1 f))) +
        (2 / 3 * pivForm hD r s h (opY D r s (expLow D r s 1 f)) +
          c / 3 * pivForm hD r s h (lowOp D r s (expLow D r s 1 f))) +
        pivForm hD r s h (adjQ D r s (expLow D r s 1 f)) := by
  have h1 := pivForm_expLow_chain hD r s (fun i => match i with
    | 0 => mulOp (X 1)
    | 1 => (4 : ℝ) • derOp derV + c • mulOp (X 0)
    | 2 => (2 : ℝ) • opX D r s + (c • derOp derN + (c * (r * s) / 2) • 1)
    | 3 => (2 / 3 : ℝ) • opY D r s + (c / 3) • lowOp D r s
    | 4 => adjQ D r s
    | _ => 0) (fun i h f => by
      rcases i with _ | _ | _ | _ | _ | i
      · simp [chain_p2 hD r s f, hc]
      · simp [chain_V hD r s f, chain_p hD r s f]; ring
      · simp [chain_X hD r s f, chain_N hD r s f]; ring
      · simp [pivForm_chain_Y hD r s h f]; ring
      · simp [pivForm_comm_adjQ hD r s h f]
      · simp) (fun i h f hi => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
        rw [show 5 + k = k + 4 + 1 by omega]; simp) h f
  simp only [sum_range_succ, range_zero, sum_empty] at h1
  simpa using h1

/-- Multiplication by `p_1` is symmetric for `(e^Δ f, e^Δ g)`. -/
lemma expForm_p (hD : 0 < D) (r s : ℝ) (f g : SymF) :
    pivForm hD r s (expLow D r s 1 (X 0 * f)) (expLow D r s 1 g) =
      pivForm hD r s (expLow D r s 1 f) (expLow D r s 1 (X 0 * g)) := by
  set F := expLow D r s 1 f with hF
  set H := expLow D r s 1 g with hH
  rw [pivForm_comm, pivForm_exp_p, pivForm_exp_p, ← hF, ← hH, pivForm_X_mul_right,
    pivForm_X_mul_right, pivForm_comm hD r s H (derN F), pivForm_derN, pivForm_comm hD r s H F,
    pivForm_comm hD r s H (lowOp D r s F), pivForm_comm hD r s (lowOp D r s H) F]
  ring

/-- `(e^Δ V f, e^Δ g) + (e^Δ f, e^Δ V g) = (e^Δ (p_2 - (c/2) p_1) f, e^Δ g)`. -/
theorem expForm_V (hD : 0 < D) (r s : ℝ) (f g : SymF) :
    pivForm hD r s (expLow D r s 1 g) (expLow D r s 1 (derV f)) +
      pivForm hD r s (expLow D r s 1 f) (expLow D r s 1 (derV g)) =
    pivForm hD r s (expLow D r s 1 g) (expLow D r s 1 (X 1 * f)) -
      (r * D + s + 1 - D) * pivForm hD r s (expLow D r s 1 g) (expLow D r s 1 (X 0 * f)) := by
  rw [pivForm_exp_V, pivForm_exp_V, pivForm_exp_p2 hD r s _ _ rfl, pivForm_exp_p]
  set F := expLow D r s 1 f
  set H := expLow D r s 1 g
  have eX : ∀ h f, pivForm hD r s h (opX D r s f) =
      pivForm hD r s (derV h) (X 0 * f) - pivForm hD r s (derV (lowOp D r s h)) f := fun h f => by
    have h1 : opX D r s f = adjV D r s (X 0 * f) - X 0 * adjV D r s f := rfl
    rw [h1, map_sub, pivForm_adjV, pivForm_X_mul_right hD r s h, pivForm_adjV]
  have eY : ∀ h f, pivForm hD r s h (opY D r s f) = 6 * pivForm hD r s (derV h) f +
      2 * (r * D + s + 1 - D) * pivForm hD r s (X 0 * h) f := fun h f => by
    have h1 : opY D r s f = (adjQ D r s (X 0 * f) - X 0 * adjQ D r s f) + (2 : ℝ) • adjV D r s f :=
      rfl
    rw [h1, map_add, map_sub, map_smul, pivForm_adjQ, pivForm_adjV,
      pivForm_X_mul_right hD r s h, pivForm_adjQ, pivForm_X_mul_right, chain_p2 hD]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hX : pivForm hD r s F (opX D r s H) = pivForm hD r s H (opX D r s F) := by
    have h1 := congrArg (fun x => pivForm hD r s x H) (chain_V hD r s F)
    simp only [map_add, LinearMap.add_apply] at h1
    rw [eX, pivForm_X_mul_right, h1, pivForm_comm hD r s (opX D r s F)]
    ring
  rw [hX, eY, eY, pivForm_adjQ, pivForm_adjQ, pivForm_X_mul hD r s F, pivForm_X_mul hD r s H,
    pivForm_X_mul_right, pivForm_comm hD r s F (derV H), pivForm_comm hD r s (derV F) H,
    pivForm_comm hD r s F (lowOp D r s H), pivForm_comm hD r s (X 1 * F) H]
  ring

/-- Multiplication by `p_k` is symmetric for `(e^Δ f, e^Δ g)`. -/
lemma expForm_X (hD : 0 < D) (r s : ℝ) (k : ℕ) : ∀ f g : SymF,
    pivForm hD r s (expLow D r s 1 g) (expLow D r s 1 (X k * f)) =
      pivForm hD r s (expLow D r s 1 f) (expLow D r s 1 (X k * g)) := by
  have h0 : ∀ f g : SymF, pivForm hD r s (expLow D r s 1 g) (expLow D r s 1 (X 0 * f)) =
      pivForm hD r s (expLow D r s 1 f) (expLow D r s 1 (X 0 * g)) := fun f g => by
    rw [← expForm_p, pivForm_comm]
  have h1 : ∀ f g : SymF, pivForm hD r s (expLow D r s 1 g) (expLow D r s 1 (X 1 * f)) =
      pivForm hD r s (expLow D r s 1 f) (expLow D r s 1 (X 1 * g)) := fun f g => by
    have h2 := expForm_V hD r s f g
    have h3 := expForm_V hD r s g f
    rw [h0 f g] at h2
    linear_combination h3 - h2
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro f g
    have e : ∀ f, expLow D r s 1 (derV (X k * f)) = expLow D r s 1 (X k * derV f) +
        ((k : ℝ) + 1) • expLow D r s 1 (X (k + 1) * f) := fun f => by
      rw [derV_X_mul, ← expLowOp_apply hD, map_add, map_smul]; rfl
    have h2 := expForm_V hD r s (X k * f) g
    have h3 := expForm_V hD r s f (X k * g)
    have h4 := ih (derV f) g
    have h5 := ih f (derV g)
    have h6 := h1 (X k * f) g
    have h7 := h0 (X k * f) g
    have h8 := h1 f (X k * g)
    have h9 := h0 f (X k * g)
    have h10 := ih f (X 1 * g)
    have h11 := ih f (X 0 * g)
    rw [mul_left_comm] at h10 h11
    rw [e, map_add, map_smul, smul_eq_mul] at h2 h3
    have h12 : ((k : ℝ) + 1) ≠ 0 := by positivity
    let E := expLow D r s 1
    refine mul_left_cancel₀ h12 ?_
    linear_combination h2 - h3 - h4 + pivForm_comm hD r s (E (X k * g)) (E (derV f)) -
      pivForm_comm hD r s (E (X k * f)) (E (derV g)) - h5 +
      (h6 + pivForm_comm hD r s (E (X k * f)) (E (X 1 * g)) + h10 - h8) -
      (r * D + s + 1 - D) *
        (h7 + pivForm_comm hD r s (E (X k * f)) (E (X 0 * g)) + h11 - h9)

/-- The functional `E f = [e^Δ f]_0`. -/
noncomputable def lagE (hD : 0 < D) (r s : ℝ) : SymF →ₗ[ℝ] ℝ :=
  (lcoeff ℝ 0).comp (expLowOp hD r s 1)

lemma lagE_eq (hD : 0 < D) (r s : ℝ) (f : SymF) :
    lagE hD r s f = pivForm hD r s 1 (expLow D r s 1 f) := by
  rw [pivForm_one, constantCoeff_eq]; rfl

/-- **`(e^Δ f, e^Δ g) = [e^Δ (f g)]_0`.** -/
theorem pivForm_expLow (hD : 0 < D) (r s : ℝ) (f g : SymF) :
    pivForm hD r s (expLow D r s 1 f) (expLow D r s 1 g) = lagE hD r s (f * g) := by
  have h1 : ∀ p f g : SymF, pivForm hD r s (expLow D r s 1 g) (expLow D r s 1 (p * f)) =
      pivForm hD r s (expLow D r s 1 f) (expLow D r s 1 (p * g)) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a =>
      intro f g
      have e : ∀ f, expLow D r s 1 (C a * f) = a • expLow D r s 1 f := fun f => by
        rw [← smul_eq_C_mul, ← expLowOp_apply hD, map_smul, expLowOp_apply]
      rw [e, e, map_smul, map_smul, pivForm_comm]
    | add p q hp hq =>
      intro f g
      have e : ∀ f g, expLow D r s 1 (f + g) = expLow D r s 1 f + expLow D r s 1 g := fun f g =>
        (expLowOp hD r s 1).map_add f g
      rw [add_mul, add_mul, e, e, map_add, map_add, hp, hq]
    | mul_X p k hp =>
      intro f g
      rw [mul_assoc, hp, pivForm_comm, expForm_X, mul_assoc, mul_left_comm]
  have h2 := h1 f g 1
  rw [mul_one, expLow_one hD] at h2
  rw [lagE_eq, h2, pivForm_comm]

end JackFunctions
