/-
"The Barnes--Gindikin Symbol at Fractional Rank", Proposition 6.4: cubic forms that are their own
dual. These are the cubic forms `f` for which `(∂_i f)(∂_1 f, ..., ∂_m f) = x_i f` and
`(∂_i f)(∂) f = c x_i`. Then `(∂_i f)(∂) f^{σ+1} = (σ + 1)(σ + c) x_i f^σ`, and Euler's formula
gives `f(∂) f^{σ+1} = (σ + 1)(σ + c)(σ + m/3) f^σ` in `m` variables, as in eq. (26).

So `(σ + 1)(σ + c)(σ + m/3)` is in the Bernstein ideal. The file also proves that `-m/3` is a root
of every element of this ideal. The root `-1` is in `BernsteinRoots.lean`, and `LocalQuadric.lean`
treats the root `-c`.
-/
import GindikinRank.BernsteinRoots

namespace GindikinRank

open Polynomial (C X)
open scoped Polynomial

/-! ### Cubic forms that are their own dual -/

section Cubic

variable {ι : Type*}

/-- A cubic form `f` in the variables `x_i` with the derivatives `∂_i f = ∑ ε x_j x_k`, the sum over
the entries `(ε, j, k)` of a list `T_i`, and with
`∑ ε ∂_j ∂_k f = c x_i` and `∑ ε (∂_j f)(∂_k f) = x_i f` over the same list. -/
structure IsDualCubic [Fintype ι] (f : MvPolynomial ι ℂ) (T : ι → List (ℤ × ι × ι)) (c : ℕ) :
    Prop where
  pderiv_eq : ∀ i, MvPolynomial.pderiv i f =
    ((T i).map fun t => t.1 • (MvPolynomial.X t.2.1 * MvPolynomial.X t.2.2)).sum
  second : ∀ i, ((T i).map fun t =>
    t.1 • MvPolynomial.pderiv t.2.1 (MvPolynomial.pderiv t.2.2 f)).sum = c • MvPolynomial.X i
  adjoint : ∀ i, ((T i).map fun t => t.1 • (MvPolynomial.pderiv t.2.1 f *
    MvPolynomial.pderiv t.2.2 f)).sum = MvPolynomial.X i * f
  euler : ∑ i, MvPolynomial.X i * MvPolynomial.pderiv i f = 3 * f

lemma sum_map_lin {α K : Type*} [CommRing K] (L : List (ℤ × α)) (A B D : K) (g h : α → K) :
    (L.map fun t => t.1 • (A * (B * g t.2 + D * h t.2))).sum =
      A * (B * (L.map fun t => t.1 • g t.2).sum + D * (L.map fun t => t.1 • h t.2).sum) := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons]
    simp only [zsmul_eq_mul]
    ring

variable [Fintype ι] {f : MvPolynomial ι ℂ} {T : ι → List (ℤ × ι × ι)} {c : ℕ}

namespace IsDualCubic

variable (hf : IsDualCubic f T c)
include hf

/-- `(∂_i f)(∂) f^{n+1} = (n + 1)(n + c) x_i f^n`. -/
lemma second_pow (i : ι) (n : ℕ) : ((T i).map fun t =>
    t.1 • MvPolynomial.pderiv t.2.1 (MvPolynomial.pderiv t.2.2 (f ^ (n + 1)))).sum =
      MvPolynomial.C (((n + 1) * (n + c) : ℕ) : ℂ) * (MvPolynomial.X i * f ^ n) := by
  have h1 : ∀ j k, MvPolynomial.pderiv j (MvPolynomial.pderiv k (f ^ (n + 1))) =
      ((n + 1 : ℕ) : MvPolynomial ι ℂ) * ((n * f ^ (n - 1)) *
        (MvPolynomial.pderiv j f * MvPolynomial.pderiv k f) +
          f ^ n * MvPolynomial.pderiv j (MvPolynomial.pderiv k f)) := fun j k => by
    rw [MvPolynomial.pderiv_pow, Nat.add_sub_cancel, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, ← map_natCast MvPolynomial.C,
      MvPolynomial.pderiv_C]
    ring
  simp only [h1]
  rw [sum_map_lin (T i) _ _ _ (fun t => MvPolynomial.pderiv t.1 f * MvPolynomial.pderiv t.2 f)
    (fun t => MvPolynomial.pderiv t.1 (MvPolynomial.pderiv t.2 f)), hf.second, hf.adjoint]
  have h2 : (n : MvPolynomial ι ℂ) * f ^ (n - 1) * f = n * f ^ n := by
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel]; ring
  rw [map_natCast, nsmul_eq_mul]
  push_cast
  linear_combination (n + 1 : MvPolynomial ι ℂ) * MvPolynomial.X i * h2

omit [Fintype ι] hf in
lemma apolar_quad (q p : MvPolynomial ι ℂ) (L : List (ℤ × ι × ι)) :
    apolar q (p * (L.map fun t => t.1 • (MvPolynomial.X t.2.1 * MvPolynomial.X t.2.2)).sum) =
      apolar (L.map fun t =>
        t.1 • MvPolynomial.pderiv t.2.1 (MvPolynomial.pderiv t.2.2 q)).sum p := by
  induction L with
  | nil =>
    have := apolar_C_mul (0 : ℂ) 0 p
    simp only [map_zero, zero_mul] at this
    simp [this]
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, map_add, ih, apolar_add]
    congr 1
    have h1 : t.1 • MvPolynomial.pderiv t.2.1 (MvPolynomial.pderiv t.2.2 q) =
        MvPolynomial.C (t.1 : ℂ) * MvPolynomial.pderiv t.2.1 (MvPolynomial.pderiv t.2.2 q) := by
      rw [zsmul_eq_mul, map_intCast]
    rw [h1, apolar_C_mul, ← apolar_X_mul, ← apolar_X_mul, mul_smul_comm, map_zsmul, zsmul_eq_mul]
    congr 2; ring

/-- `⟨p ∂_i f, f^{n+1}⟩ = (n + 1)(n + c) ⟨p, x_i f^n⟩`. -/
lemma apolar_mul_pderiv (p : MvPolynomial ι ℂ) (i : ι) (n : ℕ) :
    apolar (f ^ (n + 1)) (p * MvPolynomial.pderiv i f) =
      ((n + 1) * (n + c) : ℕ) * apolar (MvPolynomial.X i * f ^ n) p := by
  rw [hf.pderiv_eq, apolar_quad, hf.second_pow, apolar_C_mul]

/-- `∑ ∂_i (x_i f^n) = (m + 3n) f^n` in `m` variables. -/
lemma sum_pderiv (n : ℕ) : ∑ i, MvPolynomial.pderiv i (MvPolynomial.X i * f ^ n) =
    ((Fintype.card ι + 3 * n : ℕ) : MvPolynomial ι ℂ) * f ^ n := by
  have h1 : ∀ i, MvPolynomial.pderiv i (MvPolynomial.X i * f ^ n) =
      f ^ n + (n : MvPolynomial ι ℂ) * f ^ (n - 1) * (MvPolynomial.X i * MvPolynomial.pderiv i f) :=
        fun i => by
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_pow]; ring
  have h2 : (n : MvPolynomial ι ℂ) * f ^ (n - 1) * f = n * f ^ n := by
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel]; ring
  simp only [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hf.euler, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  push_cast
  linear_combination 3 * h2

/-- `⟨p f, f^{n+1}⟩ = (n + 1)(n + c)(n + e) ⟨p, f^n⟩` in `3e` variables. This is the identity
`f(∂) f^{n+1} = (n + 1)(n + c)(n + e) f^n`. -/
lemma apolar_mul_self {e : ℕ} (he : Fintype.card ι = 3 * e) (p : MvPolynomial ι ℂ) (n : ℕ) :
    apolar (f ^ (n + 1)) (p * f) =
      ((n + 1) * (n + c) * (n + e) : ℕ) * apolar (f ^ n) p := by
  have h1 : 3 * apolar (f ^ (n + 1)) (p * f) =
      ∑ i, apolar (f ^ (n + 1)) (MvPolynomial.X i * p * MvPolynomial.pderiv i f) := by
    rw [← map_sum]
    have : ∑ i, MvPolynomial.X i * p * MvPolynomial.pderiv i f = (3 : ℂ) • (p * f) := by
      rw [MvPolynomial.smul_eq_C_mul, map_ofNat, mul_left_comm, ← hf.euler, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, map_smul, smul_eq_mul]
  have h2 : ∀ i, apolar (f ^ (n + 1)) (MvPolynomial.X i * p * MvPolynomial.pderiv i f) =
      ((n + 1) * (n + c) : ℕ) * apolar (MvPolynomial.pderiv i (MvPolynomial.X i * f ^ n)) p :=
    fun i => by rw [hf.apolar_mul_pderiv, apolar_X_mul]
  have h3 : ∑ i, apolar (MvPolynomial.pderiv i (MvPolynomial.X i * f ^ n)) p =
      ((3 * e + 3 * n : ℕ) : ℂ) * apolar (f ^ n) p := by
    have h4 : ∀ s : Finset ι, ∑ i ∈ s, apolar (MvPolynomial.pderiv i (MvPolynomial.X i * f ^ n)) p =
        apolar (∑ i ∈ s, MvPolynomial.pderiv i (MvPolynomial.X i * f ^ n)) p := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty =>
        have := apolar_C_mul (0 : ℂ) 0 p
        simp only [map_zero, zero_mul] at this
        simp [this]
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, apolar_add, ih]
    rw [h4, hf.sum_pderiv, he, ← map_natCast MvPolynomial.C, apolar_C_mul]
  simp only [h2] at h1
  rw [← Finset.mul_sum, h3] at h1
  push_cast at h1 ⊢
  linear_combination h1 / 3

/-- `f` has no constant term. -/
lemma coeff_zero : MvPolynomial.constantCoeff f = 0 := by
  have h1 := congrArg (MvPolynomial.constantCoeff (R := ℂ)) hf.euler
  rw [map_sum, map_mul, map_ofNat] at h1
  simpa using h1

end IsDualCubic

variable (hf : IsDualCubic f T c)
include hf

/-- `-e` is a root of every element of the Bernstein ideal of `f`, for a cubic form `f` in `3e`
variables that is its own dual. -/
theorem IsDualCubic.eval_neg {e : ℕ} (he : Fintype.card ι = 3 * e) (hc : 0 < c) (he0 : 0 < e)
    {b : ℂ[X]} (hb : b ∈ bernsteinIdeal f) : b.eval (-(e : ℂ)) = 0 := by
  have key := fun p n => hf.apolar_mul_self he p n
  refine eval_eq_zero_of_ideals (fun n =>
    { carrier := {p | ∀ q, apolar (f ^ n) (q * p) = 0}
      add_mem' := fun ha hb q => by rw [mul_add, map_add, ha q, hb q, add_zero]
      zero_mem' := fun q => by rw [mul_zero, map_zero]
      smul_mem' := fun r p hp q => by rw [smul_eq_mul, ← mul_assoc]; exact hp _ })
    (fun n p hp q => ?_) (fun n i p hp q => ?_) (fun q => ?_) (fun n h => ?_) hb
  · rw [← mul_assoc, key, hp, mul_zero]
  · have h1 : q * (f * MvPolynomial.pderiv i p +
        MvPolynomial.C (-(e : ℂ) - n) * (p * MvPolynomial.pderiv i f)) =
        q * MvPolynomial.pderiv i p * f +
          (-(e : ℂ) - n) • (q * p * MvPolynomial.pderiv i f) := by
      rw [MvPolynomial.smul_eq_C_mul]; ring
    have h2 := apolar_pderiv i (f ^ n) (q * p)
    rw [MvPolynomial.pderiv_mul, map_add, hp, zero_add] at h2
    rw [h1, map_add, map_smul, key, hf.apolar_mul_pderiv, ← h2, smul_eq_mul]
    push_cast; ring
  · rw [pow_zero, apolar_one, ← MvPolynomial.constantCoeff_eq, map_mul, hf.coeff_zero, mul_zero]
  · have h1 : ∀ n, apolar (f ^ n) (f ^ n) ≠ 0 := fun n => by
      induction n with
      | zero => simp [apolar_one]
      | succ n ih =>
        nth_rw 2 [pow_succ]
        rw [key]
        exact mul_ne_zero (Nat.cast_ne_zero.2 (by positivity)) ih
    exact h1 n (by simpa using h 1)

/-- `(σ + 1)(σ + c)(σ + e)` is in the Bernstein ideal of `f`, with the operator
`∑ ∂_i (∂_i f)(∂)/3 = f(∂)`. -/
theorem IsDualCubic.mem_bernsteinIdeal {e : ℕ} (he : Fintype.card ι = 3 * e) (h0 : f ≠ 0) :
    (X + 1) * (X + C (c : ℂ)) * (X + C (e : ℂ)) ∈ bernsteinIdeal f := by
  have hF : toFrac f ≠ 0 := by
    rw [toFrac, ne_eq, FaithfulSMul.algebraMap_eq_zero_iff]
    exact fun h => h0 (MvPolynomial.map_injective C Polynomial.C_injective (by rw [h, map_zero]))
  set s : FracS ι := algebraMap ℂ[X] (FracS ι) X with hs
  -- the identities of the structure for the image of `f` in the field
  have toFrac_add : ∀ p q : MvPolynomial ι ℂ, toFrac (p + q) = toFrac p + toFrac q := fun p q => by
    simp [toFrac]
  have toFrac_mul : ∀ p q : MvPolynomial ι ℂ, toFrac (p * q) = toFrac p * toFrac q := fun p q => by
    simp [toFrac]
  have toFrac_list : ∀ (L : List (ℤ × ι × ι)) (g : ι × ι → MvPolynomial ι ℂ),
      toFrac (L.map fun t => t.1 • g t.2).sum = (L.map fun t => t.1 • toFrac (g t.2)).sum :=
    fun L g => by
      induction L with
      | nil => simp [toFrac]
      | cons t L ih => simp only [List.map_cons, List.sum_cons, toFrac_add, ih]; simp [toFrac]
  have dF : ∀ i (p : MvPolynomial ι ℂ), dFrac i (toFrac p) = toFrac (MvPolynomial.pderiv i p) :=
    fun i p => by rw [toFrac, dFrac_algebraMap, MvPolynomial.pderiv_map, toFrac]
  have hn : ∀ i u, nabla f i u = dFrac i u +
      s * (toFrac (MvPolynomial.pderiv i f) / toFrac f) * u := fun i u => by rw [← dF]; rfl
  have ds : ∀ i, dFrac i s = 0 := fun i => Derivation.map_algebraMap _ _
  have h1 : ∀ k, nabla f k (toFrac f) = (1 + s) * toFrac (MvPolynomial.pderiv k f) := fun k => by
    rw [hn, dF]; field_simp
  have h2 : ∀ j k, nabla f j (nabla f k (toFrac f)) = (1 + s) * ((s / toFrac f) *
      toFrac (MvPolynomial.pderiv j f * MvPolynomial.pderiv k f) +
        1 * toFrac (MvPolynomial.pderiv j (MvPolynomial.pderiv k f))) := fun j k => by
    rw [h1, hn, Derivation.leibniz, map_add, ds, Derivation.map_one_eq_zero, dF, toFrac_mul]
    simp only [smul_eq_mul]
    field_simp
    ring
  set x : ι → FracS ι := fun i => algebraMap (PolyS ι) (FracS ι) (MvPolynomial.X i) with hx
  have hxf : ∀ i, x i = toFrac (MvPolynomial.X i) := fun i => by simp [hx, toFrac]
  let Q : ι → Module.End ℂ[X] (FracS ι) := fun i =>
    ((T i).map fun t => t.1 • (nabla f t.2.1 * nabla f t.2.2)).sum
  have hQ : ∀ i, Q i (toFrac f) = (1 + s) * (c + s) * x i := fun i => by
    have h3 : ∀ L : List (ℤ × ι × ι),
        (L.map fun t => t.1 • (nabla f t.2.1 * nabla f t.2.2)).sum (toFrac f) =
          (L.map fun t => t.1 • ((1 + s) * ((s / toFrac f) *
            toFrac (MvPolynomial.pderiv t.2.1 f * MvPolynomial.pderiv t.2.2 f) +
              1 * toFrac (MvPolynomial.pderiv t.2.1 (MvPolynomial.pderiv t.2.2 f))))).sum :=
      fun L => by
        induction L with
        | nil => simp
        | cons t L ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, LinearMap.add_apply, ih,
            zsmul_eq_mul, Module.End.mul_apply, Module.End.intCast_apply, Module.End.mul_apply, h2]
    rw [h3, sum_map_lin (T i) _ _ _
      (fun t => toFrac (MvPolynomial.pderiv t.1 f * MvPolynomial.pderiv t.2 f))
      (fun t => toFrac (MvPolynomial.pderiv t.1 (MvPolynomial.pderiv t.2 f))),
      ← toFrac_list _ (fun t => MvPolynomial.pderiv t.1 f * MvPolynomial.pderiv t.2 f),
      ← toFrac_list _ (fun t => MvPolynomial.pderiv t.1 (MvPolynomial.pderiv t.2 f)),
      hf.adjoint, hf.second, toFrac_mul, ← hxf]
    have h4 : toFrac (c • MvPolynomial.X i : MvPolynomial ι ℂ) = c * x i := by
      rw [hxf, nsmul_eq_mul, toFrac_mul]; simp [toFrac]
    rw [h4]
    field_simp
    ring
  have hE : ∑ i, x i * toFrac (MvPolynomial.pderiv i f) = 3 * toFrac f := by
    have h3 := congrArg toFrac hf.euler
    rw [toFrac_mul] at h3
    have h4 : toFrac (3 : MvPolynomial ι ℂ) = 3 := by
      rw [toFrac, map_ofNat, map_ofNat]
    rw [h4] at h3
    rw [← h3, toFrac, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hxf, ← toFrac_mul, toFrac]
  have h5 : ∀ i, nabla f i ((1 + s) * (c + s) * x i) =
      (1 + s) * (c + s) + (1 + s) * (c + s) * s / toFrac f *
        (x i * toFrac (MvPolynomial.pderiv i f)) := fun i => by
    have h6 : dFrac i (x i) = 1 := by
      rw [hx, dFrac_algebraMap, MvPolynomial.pderiv_X_self, map_one]
    have h7 : dFrac i ((1 + s) * (c + s)) = 0 := by
      have : (1 + s) * (c + s) = algebraMap ℂ[X] (FracS ι) ((1 + X) * (C (c : ℂ) + X)) := by
        rw [hs]; simp
      rw [this, Derivation.map_algebraMap]
    rw [hn, Derivation.leibniz, h6, h7]
    simp only [smul_eq_mul]
    ring
  refine ⟨C (1 / 3 : ℂ) • ∑ i, nabla f i * Q i, Subalgebra.smul_mem _ (sum_mem fun i _ =>
    mul_mem (Algebra.subset_adjoin (.inr ⟨i, rfl⟩)) (list_sum_mem fun P hP => ?_)) _, ?_⟩
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hP
    exact zsmul_mem (mul_mem (Algebra.subset_adjoin (.inr ⟨_, rfl⟩))
      (Algebra.subset_adjoin (.inr ⟨_, rfl⟩))) _
  · have h6 : (∑ i, nabla f i * Q i) (toFrac f) = ∑ i, ((1 + s) * (c + s) +
        (1 + s) * (c + s) * s / toFrac f * (x i * toFrac (MvPolynomial.pderiv i f))) := by
      rw [LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [Module.End.mul_apply, hQ, h5]
    rw [LinearMap.smul_apply, h6, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, he,
      ← Finset.mul_sum, hE, nsmul_eq_mul, Algebra.smul_def, map_mul, map_mul, map_add,
      map_add, map_add, ← hs]
    have h8 : algebraMap ℂ[X] (FracS ι) (C (1 / 3 : ℂ)) * 3 = 1 := by
      rw [← map_ofNat (algebraMap ℂ[X] (FracS ι)) 3, ← map_mul, ← map_ofNat C 3, ← map_mul]
      norm_num
    have h9 : ∀ n : ℕ, algebraMap ℂ[X] (FracS ι) (C (n : ℂ)) = n := fun n => by simp
    rw [h9, h9, map_one]
    push_cast
    field_simp
    linear_combination (1 + s) * (c + s) * (e + s) * h8

end Cubic

end GindikinRank
