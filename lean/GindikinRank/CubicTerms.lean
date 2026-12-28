/-
"The Barnes--Gindikin Symbol at Fractional Rank", eq. (26) for the rank `3`: a finite test for the
identities of `IsDualCubic` (`DualCubic.lean`). A cubic form is given as a list of terms
`ε x_a x_b x_c` with integers `ε`. The derivatives and the products that occur are lists of terms
again, and an identity between two lists is decided by sorting the factors of each term and adding
the coefficients of equal monomials. For the terms of degree `4` the four sorted factors are packed
into one number, which makes the test fast enough for 27 variables.
-/
import GindikinRank.DualCubic
import Mathlib.Data.List.Sort

namespace GindikinRank

open Polynomial (C X)
open scoped Polynomial

/-! ### Lists of terms -/

section Lists

variable {ι R : Type*} [CommRing R]

/-- The value of a term `ε x_a x_b ⋯`. -/
def termVal (v : ι → R) (t : ℤ × List ι) : R := t.1 * (t.2.map v).prod

/-- The value of a list of terms. -/
def listVal (v : ι → R) (L : List (ℤ × List ι)) : R := (L.map (termVal v)).sum

variable (code : ι → ℕ) (v : ι → R)

/-- The factors of a term in the order given by `code`. -/
def sortTerm (l : List ι) : List ι := l.insertionSort fun a b => code a ≤ code b

/-- Equality of lists, tested on the codes. -/
def sameCode : List ι → List ι → Bool
  | [], [] => true
  | a :: l, b :: l' => Nat.beq (code a) (code b) && sameCode l l'
  | _, _ => false

/-- Add a term to a list in which the monomials are different. -/
def addTerm (t : ℤ × List ι) : List (ℤ × List ι) → List (ℤ × List ι)
  | [] => [t]
  | u :: L => bif sameCode code t.2 u.2 then (t.1 + u.1, u.2) :: L else u :: addTerm t L

/-- Sort the factors and collect equal monomials. -/
def collect (L : List (ℤ × List ι)) : List (ℤ × List ι) :=
  L.foldr (fun t acc => addTerm code (t.1, sortTerm code t.2) acc) []

/-- The test: all collected coefficients vanish. -/
def vanishes (L : List (ℤ × List ι)) : Bool := (collect code L).all fun t => t.1 == 0

lemma sameCode_eq {code : ι → ℕ} (hc : Function.Injective code) :
    ∀ l l' : List ι, sameCode code l l' = true → l = l'
  | [], [], _ => rfl
  | a :: l, b :: l', h => by
    rw [sameCode, Bool.and_eq_true] at h
    rw [hc (Nat.eq_of_beq_eq_true h.1), sameCode_eq hc l l' h.2]
  | [], _ :: _, h => by simp [sameCode] at h
  | _ :: _, [], h => by simp [sameCode] at h

lemma listVal_addTerm {code : ι → ℕ} (hc : Function.Injective code) (t : ℤ × List ι)
    (L : List (ℤ × List ι)) : listVal v (addTerm code t L) = termVal v t + listVal v L := by
  induction L with
  | nil => simp [addTerm, listVal]
  | cons u L ih =>
    rw [addTerm]
    rcases h : sameCode code t.2 u.2 with _ | _
    · simp only [Bool.cond_false]
      rw [listVal, List.map_cons, List.sum_cons, ← listVal, ih, listVal, listVal, List.map_cons,
        List.sum_cons]
      ring
    · simp only [Bool.cond_true]
      have h1 := sameCode_eq hc _ _ h
      simp only [listVal, List.map_cons, List.sum_cons, termVal, h1]
      push_cast; ring

lemma listVal_collect {code : ι → ℕ} (hc : Function.Injective code) (L : List (ℤ × List ι)) :
    listVal v (collect code L) = listVal v L := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    have h1 : collect code (t :: L) = addTerm code (t.1, sortTerm code t.2) (collect code L) := rfl
    rw [h1, listVal_addTerm v hc, ih, listVal, listVal, List.map_cons, List.sum_cons]
    congr 1
    rw [termVal, termVal]
    congr 1
    exact ((List.perm_insertionSort _ t.2).map v).prod_eq

lemma listVal_eq_zero {code : ι → ℕ} (hc : Function.Injective code) {L : List (ℤ × List ι)}
    (h : vanishes code L = true) : listVal v L = 0 := by
  rw [← listVal_collect v hc]
  rw [vanishes, List.all_eq_true] at h
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  have h1 : t.1 = 0 := by simpa using h t ht
  rw [termVal, h1, Int.cast_zero, zero_mul]

lemma listVal_append (L L' : List (ℤ × List ι)) :
    listVal v (L ++ L') = listVal v L + listVal v L' := by
  rw [listVal, List.map_append, List.sum_append, ← listVal, ← listVal]

lemma listVal_flatMap {α : Type*} (g : α → List (ℤ × List ι)) (L : List α) :
    listVal v (L.flatMap g) = (L.map fun a => listVal v (g a)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, listVal_append, ih, List.map_cons, List.sum_cons]

/-! ### Terms of degree `4` -/

/-- The smaller of two numbers. -/
def cmin (a b : ℕ) : ℕ := bif Nat.ble a b then a else b

/-- The larger of two numbers. -/
def cmax (a b : ℕ) : ℕ := bif Nat.ble a b then b else a

/-- Four numbers below `32` as one number. -/
def pack4 (a b c d : ℕ) : ℕ := a + 32 * (b + 32 * (c + 32 * d))

/-- The number that stands for a monomial of degree `4`: its factors are sorted and packed. -/
def key4 (a b c d : ℕ) : ℕ :=
  pack4 (cmin (cmin a b) (cmin c d))
    (cmin (cmax (cmin a b) (cmin c d)) (cmin (cmax a b) (cmax c d)))
    (cmax (cmax (cmin a b) (cmin c d)) (cmin (cmax a b) (cmax c d)))
    (cmax (cmax a b) (cmax c d))

/-- Add a term to a list in which the monomials are different. -/
def addKey (t : ℤ × ℕ) : List (ℤ × ℕ) → List (ℤ × ℕ)
  | [] => [t]
  | u :: L => bif Nat.beq t.2 u.2 then (t.1 + u.1, u.2) :: L else u :: addKey t L

/-- The test for terms of degree `4`: all collected coefficients vanish. -/
def vanishesKey (L : List (ℤ × ℕ)) : Bool := (L.foldr addKey []).all fun t => t.1 == 0

/-- The monomial that belongs to a number. -/
def unpack4 (F : ℕ → R) (k : ℕ) : R :=
  F (k % 32) * F (k / 32 % 32) * F (k / 1024 % 32) * F (k / 32768 % 32)

lemma cmin_mul_cmax (F : ℕ → R) (a b : ℕ) : F (cmin a b) * F (cmax a b) = F a * F b := by
  rw [cmin, cmax]
  rcases Nat.ble a b with _ | _
  · simp only [Bool.cond_false]; ring
  · simp only [Bool.cond_true]

lemma cmin_lt {a b n : ℕ} (ha : a < n) (hb : b < n) : cmin a b < n := by
  rw [cmin]; rcases Nat.ble a b with _ | _ <;> assumption

lemma cmax_lt {a b n : ℕ} (ha : a < n) (hb : b < n) : cmax a b < n := by
  rw [cmax]; rcases Nat.ble a b with _ | _ <;> assumption

lemma unpack4_pack4 (F : ℕ → R) {a b c d : ℕ} (ha : a < 32) (hb : b < 32) (hc : c < 32)
    (hd : d < 32) : unpack4 F (pack4 a b c d) = F a * F b * F c * F d := by
  have h1 : pack4 a b c d % 32 = a := by rw [pack4]; omega
  have h2 : pack4 a b c d / 32 % 32 = b := by rw [pack4]; omega
  have h3 : pack4 a b c d / 1024 % 32 = c := by rw [pack4]; omega
  have h4 : pack4 a b c d / 32768 % 32 = d := by rw [pack4]; omega
  rw [unpack4, h1, h2, h3, h4]

lemma unpack4_key4 (F : ℕ → R) {a b c d : ℕ} (ha : a < 32) (hb : b < 32) (hc : c < 32)
    (hd : d < 32) : unpack4 F (key4 a b c d) = F a * F b * F c * F d := by
  have h1 := cmin_lt ha hb
  have h2 := cmax_lt ha hb
  have h3 := cmin_lt hc hd
  have h4 := cmax_lt hc hd
  have e1 := cmin_mul_cmax F a b
  have e2 := cmin_mul_cmax F c d
  rw [key4]
  set w₁ := cmin a b
  set w₂ := cmax a b
  set w₃ := cmin c d
  set w₄ := cmax c d
  have h5 := cmax_lt h1 h3
  have h6 := cmin_lt h2 h4
  rw [unpack4_pack4 F (cmin_lt h1 h3) (cmin_lt h5 h6) (cmax_lt h5 h6) (cmax_lt h2 h4),
    mul_assoc (F (cmin w₁ w₃)), cmin_mul_cmax]
  linear_combination F (cmin w₂ w₄) * F (cmax w₂ w₄) * cmin_mul_cmax F w₁ w₃ +
    F w₁ * F w₃ * cmin_mul_cmax F w₂ w₄ + F w₃ * F w₄ * e1 + F a * F b * e2

/-- The value of a list of packed terms. -/
def keyVal (F : ℕ → R) (L : List (ℤ × ℕ)) : R :=
  (L.map fun t => (t.1 : R) * unpack4 F t.2).sum

lemma keyVal_eq_zero (F : ℕ → R) {L : List (ℤ × ℕ)} (h : vanishesKey L = true) :
    keyVal F L = 0 := by
  have h1 : ∀ (t : ℤ × ℕ) (L : List (ℤ × ℕ)),
      keyVal F (addKey t L) = t.1 * unpack4 F t.2 + keyVal F L := fun t L => by
    induction L with
    | nil => simp [addKey, keyVal]
    | cons u L ih =>
      rw [addKey]
      rcases h : Nat.beq t.2 u.2 with _ | _
      · simp only [Bool.cond_false]
        rw [keyVal, List.map_cons, List.sum_cons, ← keyVal, ih, keyVal, keyVal, List.map_cons,
          List.sum_cons]
        ring
      · simp only [Bool.cond_true]
        have h1 := Nat.eq_of_beq_eq_true h
        simp only [keyVal, List.map_cons, List.sum_cons, h1]
        push_cast; ring
  have h2 : keyVal F (L.foldr addKey []) = keyVal F L := by
    clear h
    induction L with
    | nil => rfl
    | cons t L ih => rw [List.foldr_cons, h1, ih, keyVal, keyVal, List.map_cons, List.sum_cons]
  rw [← h2]
  rw [vanishesKey, List.all_eq_true] at h
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  have h3 : t.1 = 0 := by simpa using h t ht
  rw [h3, Int.cast_zero, zero_mul]

lemma keyVal_append (F : ℕ → R) (L L' : List (ℤ × ℕ)) :
    keyVal F (L ++ L') = keyVal F L + keyVal F L' := by
  rw [keyVal, List.map_append, List.sum_append, ← keyVal, ← keyVal]

lemma keyVal_flatMap {α : Type*} (F : ℕ → R) (g : α → List (ℤ × ℕ)) (L : List α) :
    keyVal F (L.flatMap g) = (L.map fun a => keyVal F (g a)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, keyVal_append, ih, List.map_cons, List.sum_cons]

end Lists

/-! ### Cubic forms -/

section Cubic

variable {ι : Type*} (code : ι → ℕ)

/-- The cubic form with the terms `ε x_a x_b x_c`. -/
noncomputable def cubicOf (S : List (ℤ × ι × ι × ι)) : MvPolynomial ι ℂ :=
  (S.map fun t => t.1 • (MvPolynomial.X t.2.1 * MvPolynomial.X t.2.2.1 *
    MvPolynomial.X t.2.2.2)).sum

/-- The terms of the derivative `∂_i` of a cubic form. -/
def derivTerms (S : List (ℤ × ι × ι × ι)) (i : ι) : List (ℤ × ι × ι) :=
  S.flatMap fun t =>
    (bif Nat.beq (code t.2.1) (code i) then [(t.1, t.2.2.1, t.2.2.2)] else []) ++
    ((bif Nat.beq (code t.2.2.1) (code i) then [(t.1, t.2.1, t.2.2.2)] else []) ++
    (bif Nat.beq (code t.2.2.2) (code i) then [(t.1, t.2.1, t.2.2.1)] else []))

/-- The terms of `∑ ε ∂_j ∂_k f - c x_i`, the sum over the terms `ε x_j x_k` of `∂_i f`. -/
def secondTerms (S : List (ℤ × ι × ι × ι)) (c : ℕ) (i : ι) : List (ℤ × List ι) :=
  (-c, [i]) :: (derivTerms code S i).flatMap fun t => (derivTerms code S t.2.2).flatMap fun u =>
    (bif Nat.beq (code u.2.1) (code t.2.1) then [(t.1 * u.1, [u.2.2])] else []) ++
    (bif Nat.beq (code u.2.2) (code t.2.1) then [(t.1 * u.1, [u.2.1])] else [])

/-- The terms of `∑ ε (∂_j f)(∂_k f) - x_i f`, the sum over the terms `ε x_j x_k` of `∂_i f`. -/
def adjointTerms (S : List (ℤ × ι × ι × ι)) (i : ι) : List (ℤ × ℕ) :=
  (S.map fun t => (-t.1, key4 (code i) (code t.2.1) (code t.2.2.1) (code t.2.2.2))) ++
    (derivTerms code S i).flatMap fun t => (derivTerms code S t.2.1).flatMap fun u =>
      (derivTerms code S t.2.2).map fun w =>
        (t.1 * u.1 * w.1, key4 (code u.2.1) (code u.2.2) (code w.2.1) (code w.2.2))

variable {code} (hc : Function.Injective code) (S : List (ℤ × ι × ι × ι))
include hc

lemma beq_code (a i : ι) : Nat.beq (code a) (code i) = true ↔ a = i := by
  rw [Nat.beq_eq]; exact hc.eq_iff

lemma pderiv_X_code (a i : ι) : MvPolynomial.pderiv i (MvPolynomial.X a : MvPolynomial ι ℂ) =
    bif Nat.beq (code a) (code i) then 1 else 0 := by
  classical
  by_cases h : a = i
  · subst h
    rw [(beq_code hc a a).2 rfl, MvPolynomial.pderiv_X_self]; rfl
  · rw [Bool.eq_false_iff.2 fun h1 => h ((beq_code hc a i).1 h1), MvPolynomial.pderiv_X_of_ne h]
    rfl

lemma pderiv_cubicOf (i : ι) : MvPolynomial.pderiv i (cubicOf S) =
    ((derivTerms code S i).map fun t =>
      t.1 • (MvPolynomial.X t.2.1 * MvPolynomial.X t.2.2)).sum := by
  induction S with
  | nil => simp [cubicOf, derivTerms]
  | cons t S ih =>
    have h1 : cubicOf (t :: S) = t.1 • (MvPolynomial.X t.2.1 * MvPolynomial.X t.2.2.1 *
        MvPolynomial.X t.2.2.2) + cubicOf S := rfl
    rw [h1, map_add, ih, derivTerms, derivTerms, List.flatMap_cons, List.map_append,
      List.sum_append]
    congr 1
    rw [map_zsmul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, pderiv_X_code hc,
      pderiv_X_code hc, pderiv_X_code hc]
    rcases Nat.beq (code t.2.1) (code i) with _ | _ <;>
      rcases Nat.beq (code t.2.2.1) (code i) with _ | _ <;>
      rcases Nat.beq (code t.2.2.2) (code i) with _ | _ <;>
      simp only [Bool.cond_true, Bool.cond_false, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, zsmul_eq_mul] <;>
      ring

omit hc in
lemma euler_cubicOf [Fintype ι] : ∑ i, MvPolynomial.X i * MvPolynomial.pderiv i (cubicOf S) =
    3 * cubicOf S := by
  classical
  induction S with
  | nil => simp [cubicOf]
  | cons t S ih =>
    have h1 : cubicOf (t :: S) = t.1 • (MvPolynomial.X t.2.1 * MvPolynomial.X t.2.2.1 *
        MvPolynomial.X t.2.2.2) + cubicOf S := rfl
    have h2 : ∀ a : ι, ∑ i, MvPolynomial.X i * MvPolynomial.pderiv i
        (MvPolynomial.X a : MvPolynomial ι ℂ) = MvPolynomial.X a := fun a => by
      simp [MvPolynomial.pderiv_X, Pi.single_apply]
    have h3 : ∀ i, MvPolynomial.X i * MvPolynomial.pderiv i (cubicOf (t :: S)) =
        (t.1 : MvPolynomial ι ℂ) * (MvPolynomial.X t.2.2.1 * MvPolynomial.X t.2.2.2) *
          (MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.X t.2.1)) +
        (t.1 : MvPolynomial ι ℂ) * (MvPolynomial.X t.2.1 * MvPolynomial.X t.2.2.2) *
          (MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.X t.2.2.1)) +
        (t.1 : MvPolynomial ι ℂ) * (MvPolynomial.X t.2.1 * MvPolynomial.X t.2.2.1) *
          (MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.X t.2.2.2)) +
        MvPolynomial.X i * MvPolynomial.pderiv i (cubicOf S) := fun i => by
      rw [h1, map_add, map_zsmul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, zsmul_eq_mul]
      ring
    simp only [h3]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h2, h2, h2, ih, h1, zsmul_eq_mul]
    ring

omit hc in
lemma sum_map_mul_sum {α β R : Type*} [CommRing R] (L : List α) (L' : List β) (g : α → R)
    (g' : β → R) : (L.map g).sum * (L'.map g').sum =
      (L.map fun a => (L'.map fun b => g a * g' b).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, add_mul, ih, List.map_cons, List.sum_cons,
      List.sum_map_mul_left]

/-- The test for `IsDualCubic`. -/
theorem isDualCubic_cubicOf [Fintype ι] {c : ℕ} (hc' : ∀ i, code i < 32)
    (h1 : ∀ i, vanishes code (secondTerms code S c i) = true)
    (h2 : ∀ i, vanishesKey (adjointTerms code S i) = true) :
    IsDualCubic (cubicOf S) (derivTerms code S) c where
  pderiv_eq := pderiv_cubicOf hc S
  second i := by
    have h3 := listVal_eq_zero (R := MvPolynomial ι ℂ) MvPolynomial.X hc (h1 i)
    have h4 : ∀ (j : ι) (u : ℤ × ι × ι), MvPolynomial.pderiv j
        (u.1 • (MvPolynomial.X u.2.1 * MvPolynomial.X u.2.2) : MvPolynomial ι ℂ) =
        u.1 • ((bif Nat.beq (code u.2.1) (code j) then 1 else 0) * MvPolynomial.X u.2.2 +
          MvPolynomial.X u.2.1 * bif Nat.beq (code u.2.2) (code j) then 1 else 0) := fun j u => by
      rw [map_zsmul, MvPolynomial.pderiv_mul, pderiv_X_code hc, pderiv_X_code hc]
    have h5 : ∀ (j : ι) (L : List (ℤ × ι × ι)), MvPolynomial.pderiv j
        (L.map fun u => u.1 • (MvPolynomial.X u.2.1 * MvPolynomial.X u.2.2)).sum =
        (L.map fun u => u.1 • ((bif Nat.beq (code u.2.1) (code j) then 1 else 0) *
          MvPolynomial.X u.2.2 + MvPolynomial.X u.2.1 *
            bif Nat.beq (code u.2.2) (code j) then 1 else 0)).sum := fun j L => by
      rw [map_list_sum, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun u _ => h4 j u)
    rw [secondTerms, listVal, List.map_cons, List.sum_cons, ← listVal, listVal_flatMap] at h3
    have h6 : ∀ t : ℤ × ι × ι, t.1 • MvPolynomial.pderiv t.2.1
        (MvPolynomial.pderiv t.2.2 (cubicOf S)) = listVal (R := MvPolynomial ι ℂ) MvPolynomial.X
          ((derivTerms code S t.2.2).flatMap fun u =>
            (bif Nat.beq (code u.2.1) (code t.2.1) then [(t.1 * u.1, [u.2.2])] else []) ++
            (bif Nat.beq (code u.2.2) (code t.2.1) then [(t.1 * u.1, [u.2.1])] else [])) :=
      fun t => by
        rw [pderiv_cubicOf hc, h5, listVal_flatMap, zsmul_eq_mul, ← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
        rcases Nat.beq (code u.2.1) (code t.2.1) with _ | _ <;>
          rcases Nat.beq (code u.2.2) (code t.2.1) with _ | _ <;>
          simp only [Bool.cond_true, Bool.cond_false, listVal, termVal, List.map_append,
            List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
            List.prod_cons, List.prod_nil, zsmul_eq_mul, Int.cast_mul] <;>
          ring
    simp only [h6]
    rw [termVal] at h3
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h3
    rw [nsmul_eq_mul]
    push_cast at h3
    linear_combination h3
  adjoint i := by
    -- the variable with a given number
    have : Nonempty ι := ⟨i⟩
    set F : ℕ → MvPolynomial ι ℂ := fun n => MvPolynomial.X (Function.invFun code n) with hF
    have hF' : ∀ a, F (code a) = MvPolynomial.X a := fun a => by
      rw [hF]
      exact congrArg MvPolynomial.X (Function.leftInverse_invFun hc a)
    have hk : ∀ a b c d : ι, unpack4 F (key4 (code a) (code b) (code c) (code d)) =
        MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c * MvPolynomial.X d :=
      fun a b c d => by
        rw [unpack4_key4 F (hc' a) (hc' b) (hc' c) (hc' d), hF', hF', hF', hF']
    have h3 := keyVal_eq_zero F (h2 i)
    rw [adjointTerms, keyVal_append, keyVal_flatMap] at h3
    have h4 : keyVal F (S.map fun t =>
        (-t.1, key4 (code i) (code t.2.1) (code t.2.2.1) (code t.2.2.2))) =
        -(MvPolynomial.X i * cubicOf S) := by
      rw [← neg_mul, cubicOf, ← List.sum_map_mul_left, keyVal, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
      simp only [Function.comp, hk, Int.cast_neg, zsmul_eq_mul]
      ring
    have h5 : ∀ t : ℤ × ι × ι, t.1 • (MvPolynomial.pderiv t.2.1 (cubicOf S) *
        MvPolynomial.pderiv t.2.2 (cubicOf S)) = keyVal F
          ((derivTerms code S t.2.1).flatMap fun u => (derivTerms code S t.2.2).map fun w =>
            (t.1 * u.1 * w.1, key4 (code u.2.1) (code u.2.2) (code w.2.1) (code w.2.2))) :=
      fun t => by
        rw [pderiv_cubicOf hc, pderiv_cubicOf hc, sum_map_mul_sum, keyVal_flatMap, zsmul_eq_mul,
          ← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
        rw [keyVal, List.map_map, ← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun w _ => ?_)
        simp only [Function.comp, hk, Int.cast_mul, zsmul_eq_mul]
        ring
    simp only [h5]
    rw [h4] at h3
    linear_combination h3
  euler := euler_cubicOf S

end Cubic

/-! ### The `b`-function from the three roots -/

/-- If `(σ + 1)(σ + a)(σ + b)` is in the Bernstein ideal and `-1`, `-a`, `-b` are different roots of
every element, then it is the `b`-function. -/
theorem bFunction_eq_of_roots {ι : Type*} {f : MvPolynomial ι ℂ} {a b : ℂ}
    (h : (X + 1) * (X + C a) * (X + C b) ∈ bernsteinIdeal f) (h1a : 1 ≠ a) (h1b : 1 ≠ b)
    (hab : a ≠ b) (r1 : ∀ p ∈ bernsteinIdeal f, p.eval (-1) = 0)
    (ra : ∀ p ∈ bernsteinIdeal f, p.eval (-a) = 0)
    (rb : ∀ p ∈ bernsteinIdeal f, p.eval (-b) = 0) :
    bernsteinIdeal f = Ideal.span {(X + 1) * (X + C a) * (X + C b)} ∧
      bFunction f = (X + 1) * (X + C a) * (X + C b) := by
  have e1 : (X + 1 : ℂ[X]) = X + C 1 := by simp
  have h0 : bernsteinIdeal f = Ideal.span {(X + 1) * (X + C a) * (X + C b)} := by
    refine le_antisymm (fun p hp => ?_) ((Ideal.span_singleton_le_iff_mem _).2 h)
    rw [Ideal.mem_span_singleton]
    have hd : ∀ a : ℂ, p.eval (-a) = 0 → X + C a ∣ p := fun a h => by
      have := Polynomial.dvd_iff_isRoot.2 h
      rwa [map_neg, sub_neg_eq_add] at this
    have hc : ∀ a a' : ℂ, a ≠ a' → IsCoprime (X + C a) (X + C a') := fun a a' h => by
      have := Polynomial.isCoprime_X_sub_C_of_isUnit_sub (a := -a) (b := -a')
        (IsUnit.mk0 _ (by rw [neg_sub_neg]; exact sub_ne_zero.2 h.symm))
      simpa using this
    rw [e1]
    exact IsCoprime.mul_dvd (IsCoprime.mul_left (hc _ _ h1b) (hc _ _ hab))
      (IsCoprime.mul_dvd (hc _ _ h1a) (hd 1 (r1 p hp)) (hd a (ra p hp))) (hd b (rb p hp))
  refine ⟨h0, ?_⟩
  have hm : ((X + 1) * (X + C a) * (X + C b) : ℂ[X]).Monic := by
    rw [e1]
    exact ((Polynomial.monic_X_add_C 1).mul (Polynomial.monic_X_add_C a)).mul
      (Polynomial.monic_X_add_C b)
  rw [bFunction, monicGenerator, h0]
  refine Eq.trans ?_ hm.normalize_eq_self
  refine (normalize_eq_normalize_iff_associated.2 ?_)
  exact Ideal.span_singleton_eq_span_singleton.1 (Ideal.span_singleton_generator _)

end GindikinRank
