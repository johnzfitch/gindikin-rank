/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3: the Lax operator in variables.

An element of `Λ[w]` becomes a polynomial in `x_1, …, x_n` when a variable `x_o` is chosen for `w`
(`mark o`). Under this map the Lax operator is the operator
`Y_o = α x_o ∂/∂x_o + ∑_{j ≠ o} Q_{oj}`, where `(x_o - x_j) Q_{oj} F = x_j (F - s_{oj} F)` and
`s_{oj}` exchanges the variables (`mark_lax`). The operator `Q_{oj}` moves the exponents of `x_o`
and `x_j` towards each other, so the tail functions do not grow (`tail_move_le`), and `Y_o` is
triangular for the dominance order. Its action on the coefficients at the rearrangements of a fixed
partition is a triangular matrix (`lead_lax`).
-/
import JackFunctions.Lax
import JackFunctions.Monomial

namespace JackFunctions

open Finset MvPolynomial GindikinRank

variable {α : ℝ} {μ ν : YoungDiagram} {n : ℕ} {o j : Fin n}

/-! ### The exchange operators -/

/-- The exponent vector `a` with the entries at `o` and `j` replaced by `r` and `q`. -/
noncomputable def move (a : Fin n →₀ ℕ) (o j : Fin n) (r q : ℕ) : Fin n →₀ ℕ :=
  (a.update o r).update j q

lemma move_fst (a : Fin n →₀ ℕ) (h : o ≠ j) (r q : ℕ) : move a o j r q o = r := by
  rw [move, Finsupp.update_apply, ite_eq_right h, Finsupp.update_apply, ite_eq_left rfl]

lemma move_snd (a : Fin n →₀ ℕ) (o j : Fin n) (r q : ℕ) : move a o j r q j = q := by
  rw [move, Finsupp.update_apply, ite_eq_left rfl]

lemma move_ne (a : Fin n →₀ ℕ) (r q : ℕ) {i : Fin n} (h1 : i ≠ o) (h2 : i ≠ j) :
    move a o j r q i = a i := by
  rw [move, Finsupp.update_apply, ite_eq_right h2, Finsupp.update_apply, ite_eq_right h1]

lemma eq_move (h : o ≠ j) {a b : Fin n →₀ ℕ} {r q : ℕ} : move a o j r q = b ↔
    b o = r ∧ b j = q ∧ ∀ i, i ≠ o → i ≠ j → b i = a i := by
  constructor
  · rintro rfl
    exact ⟨move_fst a h r q, move_snd a o j r q, fun i h1 h2 => move_ne a r q h1 h2⟩
  · rintro ⟨h1, h2, h3⟩
    ext i
    by_cases h4 : i = o
    · subst h4; rw [move_fst a h, h1]
    · by_cases h5 : i = j
      · subst h5; rw [move_snd, h2]
      · rw [move_ne a r q h4 h5, h3 i h4 h5]

lemma mapDomain_swap (h : o ≠ j) (a : Fin n →₀ ℕ) :
    a.mapDomain (Equiv.swap o j) = move a o j (a j) (a o) := by
  have h0 : ∀ x, a.mapDomain (Equiv.swap o j) (Equiv.swap o j x) = a x := fun x =>
    Finsupp.mapDomain_apply_of_injective (Equiv.injective _) _ _
  refine ((eq_move h).2 ⟨?_, ?_, fun i h1 h2 => ?_⟩).symm
  · have h3 := h0 j
    rwa [Equiv.swap_apply_right] at h3
  · have h3 := h0 o
    rwa [Equiv.swap_apply_left] at h3
  · have h3 := h0 i
    rwa [Equiv.swap_apply_of_ne_of_ne h1 h2] at h3

/-- The exchange operator `Q_{oj}`, see `exch_spec`. -/
noncomputable def exch (o j : Fin n) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  (basisMonomials (Fin n) ℝ).constr ℝ fun a =>
    ∑ r ∈ Ico (a j) (a o), monomial (move a o j r (a o + a j - r)) (1 : ℝ) -
      ∑ r ∈ Ico (a o) (a j), monomial (move a o j r (a o + a j - r)) (1 : ℝ)

lemma exch_monomial (o j : Fin n) (a : Fin n →₀ ℕ) : exch o j (monomial a 1) =
    ∑ r ∈ Ico (a j) (a o), monomial (move a o j r (a o + a j - r)) (1 : ℝ) -
      ∑ r ∈ Ico (a o) (a j), monomial (move a o j r (a o + a j - r)) (1 : ℝ) := by
  have h : (monomial a (1 : ℝ) : MvPolynomial (Fin n) ℝ) = basisMonomials (Fin n) ℝ a := by
    rw [coe_basisMonomials]
  rw [h, exch, Module.Basis.constr_basis]

/-- Two linear maps that agree on the monomials are equal. -/
lemma linearMap_ext {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] V} (h : ∀ a, S (monomial a 1) = T (monomial a 1)) :
    S = T :=
  (basisMonomials (Fin n) ℝ).ext fun a => by rw [coe_basisMonomials]; exact h a

/-- `(x_o - x_j) Q_{oj} F = x_j (F - s_{oj} F)`. -/
theorem exch_spec (h : o ≠ j) (F : MvPolynomial (Fin n) ℝ) :
    (X o - X j) * exch o j F = X j * (F - rename (Equiv.swap o j) F) := by
  have h1 : (LinearMap.mulLeft ℝ (X o - X j)).comp (exch o j) = (LinearMap.mulLeft ℝ (X j)).comp
      (LinearMap.id - (rename (Equiv.swap o j) : MvPolynomial (Fin n) ℝ →ₐ[ℝ] _).toLinearMap) := by
    refine linearMap_ext fun a => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sub_apply,
      LinearMap.id_apply, AlgHom.toLinearMap_apply, rename_monomial]
    -- the sum telescopes
    set T : ℕ → MvPolynomial (Fin n) ℝ := fun r => monomial (move a o j r (a o + a j + 1 - r)) 1
      with hT
    have h2 : ∀ r, r ≤ a o + a j → (X o - X j) *
        monomial (move a o j r (a o + a j - r)) (1 : ℝ) = T (r + 1) - T r := fun r hr => by
      rw [sub_mul, X, X, monomial_mul_monomial, monomial_mul_monomial, one_mul, hT]
      congr 3
      · refine ((eq_move h).2 ⟨?_, ?_, fun i h3 h4 => ?_⟩).symm
        · simp [move_fst a h, add_comm]
        · simp [move_snd, h.symm]
        · simp [move_ne a _ _ h3 h4, Ne.symm h3]
      · refine ((eq_move h).2 ⟨?_, ?_, fun i h3 h4 => ?_⟩).symm
        · simp [move_fst a h, h.symm]
        · simp only [Finsupp.add_apply, Finsupp.single_eq_same, move_snd]; omega
        · simp [move_ne a _ _ h3 h4, Ne.symm h4]
    have h3 : ∀ p q, p ≤ q → q ≤ a o + a j → (X o - X j) * ∑ r ∈ Ico p q,
        monomial (move a o j r (a o + a j - r)) (1 : ℝ) = T q - T p := fun p q hpq hq => by
      rw [mul_sum, sum_congr rfl fun r hr => h2 r (by have := (mem_Ico.1 hr).2; omega),
        sum_Ico_sub _ hpq]
    have h4 : X j * (monomial a (1 : ℝ) - monomial (a.mapDomain (Equiv.swap o j)) 1) =
        T (a o) - T (a j) := by
      rw [mapDomain_swap h, mul_sub, X, monomial_mul_monomial, monomial_mul_monomial, one_mul, hT]
      congr 3
      · refine ((eq_move h).2 ⟨?_, ?_, fun i h3 h4 => ?_⟩).symm
        · simp [h.symm]
        · simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
        · simp [Ne.symm h4]
      · refine ((eq_move h).2 ⟨?_, ?_, fun i h3 h4 => ?_⟩).symm
        · simp [move_fst a h, h.symm]
        · simp only [Finsupp.add_apply, Finsupp.single_eq_same, move_snd]; omega
        · simp [move_ne a _ _ h3 h4, Ne.symm h4]
    rw [h4, exch_monomial, mul_sub]
    rcases le_total (a j) (a o) with h5 | h5
    · rw [Ico_eq_empty_of_le h5, sum_empty, mul_zero, sub_zero, h3 _ _ h5 (by omega)]
    · rw [Ico_eq_empty_of_le h5, sum_empty, mul_zero, zero_sub, h3 _ _ h5 (by omega), neg_sub]
  exact LinearMap.congr_fun h1 F

lemma X_sub_X_ne_zero (h : o ≠ j) : (X o - X j : MvPolynomial (Fin n) ℝ) ≠ 0 :=
  sub_ne_zero.2 fun h1 => h (X_injective h1)

/-- `Q_{oj}` commutes with the multiplication by a symmetric polynomial. -/
lemma exch_mul (h : o ≠ j) {g : MvPolynomial (Fin n) ℝ} (hg : g.IsSymmetric)
    (F : MvPolynomial (Fin n) ℝ) : exch o j (g * F) = g * exch o j F := by
  refine mul_left_cancel₀ (X_sub_X_ne_zero h) ?_
  rw [exch_spec h, map_mul, hg, mul_left_comm, exch_spec h]
  ring

/-- The operator `Y_o = α x_o ∂/∂x_o + ∑_{j ≠ o} Q_{oj}`. -/
noncomputable def cher (α : ℝ) (o : Fin n) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  α • (LinearMap.mulLeft ℝ (X o)).comp (pderiv o : Derivation ℝ
    (MvPolynomial (Fin n) ℝ) (MvPolynomial (Fin n) ℝ)).toLinearMap +
    ∑ j ∈ univ.erase o, exch o j

lemma cher_apply (α : ℝ) (o : Fin n) (F : MvPolynomial (Fin n) ℝ) :
    cher α o F = α • (X o * pderiv o F) + ∑ j ∈ univ.erase o, exch o j F := by
  rw [cher, LinearMap.add_apply, LinearMap.sum_apply]; rfl

/-- `Y_o (g F) = g Y_o F + α x_o ∂g/∂x_o F` for symmetric `g`. -/
lemma cher_mul (α : ℝ) (o : Fin n) {g : MvPolynomial (Fin n) ℝ} (hg : g.IsSymmetric)
    (F : MvPolynomial (Fin n) ℝ) :
    cher α o (g * F) = g * cher α o F + α • (X o * pderiv o g * F) := by
  rw [cher_apply, cher_apply, pderiv_mul, sum_congr rfl fun j hj =>
    exch_mul (ne_of_mem_erase hj).symm hg F, ← mul_sum]
  simp only [smul_eq_C_mul]
  ring

lemma pderiv_psum (o : Fin n) (k : ℕ) :
    pderiv o (psum (Fin n) ℝ (k + 1)) = C ((k : ℝ) + 1) * X o ^ k := by
  rw [psum, map_sum, sum_eq_single_of_mem o (mem_univ _) fun i _ hi => by
    rw [pderiv_pow, pderiv_X_of_ne hi, mul_zero], pderiv_pow, pderiv_X_self]
  simp

/-- `Y_o x_o^k = ∑_{l < k} x_o^l p_{k-l} + (α - 1) k x_o^k`. -/
lemma cher_X_pow (α : ℝ) (o : Fin n) (k : ℕ) : cher α o (X o ^ k) =
    ∑ l ∈ range k, X o ^ l * psum (Fin n) ℝ (k - l) + ((α - 1) * k) • X o ^ k := by
  have h1 : ∀ j ∈ univ.erase o, exch o j (X o ^ k) = ∑ l ∈ range k, X o ^ l * X j ^ (k - l) :=
    fun j hj => by
      have h := (ne_of_mem_erase hj).symm
      have ho : (Finsupp.single o k : Fin n →₀ ℕ) o = k := Finsupp.single_eq_same
      have hj : (Finsupp.single o k : Fin n →₀ ℕ) j = 0 := Finsupp.single_eq_of_ne h.symm
      rw [X_pow_eq_monomial, exch_monomial, ho, hj, Ico_eq_empty_of_le (Nat.zero_le k), sum_empty,
        sub_zero, Nat.Ico_zero_eq_range]
      refine sum_congr rfl fun l _ => ?_
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_zero]
      congr 2
      refine (eq_move h).2 ⟨?_, ?_, fun i h3 h4 => ?_⟩
      · simp [h.symm]
      · simp [h]
      · simp [Ne.symm h3, Ne.symm h4]
  have h2 : ∀ l ∈ range k, ∑ j ∈ univ.erase o, (X o ^ l * X j ^ (k - l) : MvPolynomial _ ℝ) =
      X o ^ l * psum (Fin n) ℝ (k - l) - X o ^ k := fun l hl => by
    rw [← mul_sum, eq_sub_iff_add_eq, psum, ← sum_erase_add _ _ (mem_univ o), mul_add, ← pow_add,
      Nat.add_sub_cancel' (mem_range.1 hl).le]
  rw [cher_apply, sum_congr rfl h1, sum_comm, sum_congr rfl h2, sum_sub_distrib, sum_const,
    card_range, pderiv_pow, pderiv_X_self]
  rcases k with _ | k
  · simp
  · simp only [smul_eq_C_mul, nsmul_eq_mul, Nat.add_sub_cancel, map_mul, map_sub, map_one]
    simp only [map_natCast]
    ring

/-! ### Elements of `Λ[w]` as polynomials with a marked variable -/

/-- The polynomial in `x_1, …, x_n` of an element of `Λ[w]`, with `w = x_o`. -/
noncomputable def mark (o : Fin n) : Polynomial SymF →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  Polynomial.eval₂AlgHom (toVars n) (X o) fun _ => Commute.all _ _

lemma mark_monomial (o : Fin n) (k : ℕ) (f : SymF) :
    mark o (Polynomial.monomial k f) = toVars n f * X o ^ k := Polynomial.eval₂_monomial _ _

@[simp] lemma mark_C (o : Fin n) (f : SymF) : mark o (Polynomial.C f) = toVars n f :=
  Polynomial.eval₂_C _ _

@[simp] lemma mark_X (o : Fin n) : mark o Polynomial.X = X o := Polynomial.eval₂_X _ _

/-- The Lax operator in variables. -/
theorem mark_lax (α : ℝ) (o : Fin n) (F : Polynomial SymF) :
    mark o (lax α F) = cher α o (mark o F) := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => simp only [map_add, hF, hG]
  | monomial k f =>
    induction f using MvPolynomial.induction_on with
    | C a =>
      have h1 : Polynomial.monomial k (C a : SymF) = a • Polynomial.monomial k (1 : SymF) := by
        rw [Polynomial.smul_monomial, smul_eq_C_mul, mul_one]
      rw [h1, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [mark_monomial, map_one (toVars n), one_mul, cher_X_pow, lax_monomial, map_add, map_add,
        map_sum, map_smul, mark_monomial, map_one (toVars n), one_mul,
        Derivation.map_one_eq_zero, mul_zero, map_zero, zero_add]
      congr 1
      refine sum_congr rfl fun l hl => ?_
      have := mem_range.1 hl
      rw [mark_monomial, mul_one, toVars_X, show k - l - 1 + 1 = k - l by omega, mul_comm]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      rw [mul_comm, ← Polynomial.C_mul_monomial, lax_X_mul, map_add, map_smul, map_mul, map_mul,
        map_mul, mark_C, map_pow, mark_X, hp, cher_mul α o (isSymmetric_toVars n _), toVars_X,
        pderiv_psum]
      simp only [smul_eq_C_mul, map_mul]
      ring

lemma mark_aeval (α : ℝ) (o : Fin n) (q : Polynomial ℝ) (F : Polynomial SymF) :
    mark o (Polynomial.aeval (lax α) q F) = Polynomial.aeval (cher α o) q (mark o F) := by
  induction q using Polynomial.induction_on' generalizing F with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial m a =>
    simp only [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      map_smul]
    congr 1
    induction m generalizing F with
    | zero => rfl
    | succ m ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, mark_lax]

lemma rename_mark (π : Equiv.Perm (Fin n)) (o : Fin n) (F : Polynomial SymF) :
    rename π (mark o F) = mark (π o) F := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => simp only [map_add, hF, hG]
  | monomial k f =>
    rw [mark_monomial, mark_monomial, map_mul, map_pow, rename_X, isSymmetric_toVars]

/-- The coefficient at a rearranged exponent vector is the coefficient for another marked
variable. -/
lemma coeff_mark_perm (π : Equiv.Perm (Fin n)) (o : Fin n) (F : Polynomial SymF)
    {a b : Fin n →₀ ℕ} (h : ∀ i, a i = b (π i)) : (mark o F).coeff a = (mark (π o) F).coeff b := by
  have h1 : b = a.mapDomain π := by
    ext i
    obtain ⟨j, rfl⟩ := π.surjective i
    rw [← h, Finsupp.mapDomain_apply_of_injective π.injective]
  rw [h1, ← rename_mark, coeff_rename_mapDomain _ π.injective]

/-- Setting the marked variable to zero gives the coefficient of `w^0`. -/
lemma coeff_mark_of_eq_zero {a : Fin n →₀ ℕ} (h : a o = 0) (F : Polynomial SymF) :
    (mark o F).coeff a = (toVars n (F.coeff 0)).coeff a := by
  obtain ⟨g, G, rfl⟩ := exists_eq_C_add F
  rw [map_add, map_mul, mark_C, mark_X, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_X_mul', ite_eq_right (by rw [Finsupp.mem_support_iff, not_not]; exact h), add_zero]
  simp

/-! ### Triangularity -/

lemma tail_split (h : o ≠ j) (b : Fin n → ℕ) (t : ℕ) : tail b t =
    (b o - t) + ((b j - t) + ∑ i ∈ (univ.erase o).erase j, (b i - t)) := by
  rw [tail, add_sum_erase (univ.erase o) (fun i => b i - t) (mem_erase.2 ⟨h.symm, mem_univ _⟩),
    add_sum_erase univ (fun i => b i - t) (mem_univ _)]

lemma tail_move (h : o ≠ j) (a : Fin n →₀ ℕ) (r q t : ℕ) : tail (move a o j r q) t =
    (r - t) + ((q - t) + ∑ i ∈ (univ.erase o).erase j, (a i - t)) := by
  rw [tail_split h, move_fst a h, move_snd, sum_congr rfl fun i hi => by
    rw [move_ne a r q (ne_of_mem_erase (mem_of_mem_erase hi)) (ne_of_mem_erase hi)]]

/-- The tail function does not grow when two exponents move towards each other. -/
lemma tail_move_le (h : o ≠ j) (a : Fin n →₀ ℕ) {r : ℕ} (h1 : min (a o) (a j) ≤ r)
    (h2 : r ≤ max (a o) (a j)) : Under (tail (move a o j r (a o + a j - r))) (tail a) := by
  constructor
  · rw [tail_move h, tail_split h a]; omega
  · intro t
    change (tail (move a o j r (a o + a j - r)) t : ℕ) ≤ tail a t
    rw [tail_move h, tail_split h a]; omega

/-- A set of tail functions that is closed downward for `Under`. -/
def DownClosed (p : (ℕ → ℕ) → Prop) : Prop := ∀ x y, Under x y → p y → p x

lemma downClosed_under (y : ℕ → ℕ) : DownClosed fun x => Under x y :=
  fun _ _ h1 h2 => ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

lemma downClosed_sUnder (y : ℕ → ℕ) : DownClosed fun x => SUnder x y :=
  fun _ _ h1 h2 => ⟨⟨h1.1.trans h2.1.1, h1.2.trans h2.1.2⟩, fun h3 =>
    h2.2 (le_antisymm h2.1.2 (h3 ▸ h1.2))⟩

/-- `Y_o` keeps the polynomials whose exponents belong to a downward closed set. -/
lemma cher_mem {p : (ℕ → ℕ) → Prop} (hp : DownClosed p) (α : ℝ) (o : Fin n)
    {F : MvPolynomial (Fin n) ℝ} (hF : F ∈ restrictSupport ℝ {a : Fin n →₀ ℕ | p (tail a)}) :
    cher α o F ∈ restrictSupport ℝ {a : Fin n →₀ ℕ | p (tail a)} := by
  have h1 : restrictSupport ℝ {a : Fin n →₀ ℕ | p (tail a)} ≤
      (restrictSupport ℝ {a : Fin n →₀ ℕ | p (tail a)}).comap (cher α o) := by
    conv_lhs => rw [restrictSupport_eq_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, cher_apply]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.sum_mem _ fun j hj => ?_)
    · rw [X_mul_pderiv_monomial]
      exact Submodule.smul_of_tower_mem _ _ ((monomial_mem_restrictSupport ℝ).2 (.inl ha))
    · have h := (ne_of_mem_erase hj).symm
      rw [exch_monomial]
      refine Submodule.sub_mem _ (Submodule.sum_mem _ fun r hr => ?_)
        (Submodule.sum_mem _ fun r hr => ?_) <;>
      · have := mem_Ico.1 hr
        exact (monomial_mem_restrictSupport ℝ).2 (.inl (hp _ _ (tail_move_le h a (by omega)
          (by omega)) ha))
  exact h1 hF

/-- The elements of `Λ[w]` whose exponents belong to a set of tail functions, for every number of
variables and every marked variable. -/
def suppW (p : (ℕ → ℕ) → Prop) : Submodule ℝ (Polynomial SymF) where
  carrier := {F | ∀ (n : ℕ) (o : Fin n), mark o F ∈ restrictSupport ℝ {a | p (tail a)}}
  add_mem' hF hG n o := by rw [map_add]; exact Submodule.add_mem _ (hF n o) (hG n o)
  zero_mem' n o := by rw [map_zero]; exact Submodule.zero_mem _
  smul_mem' c F hF n o := by rw [map_smul]; exact Submodule.smul_mem _ c (hF n o)

lemma mem_suppW {p : (ℕ → ℕ) → Prop} {F : Polynomial SymF} : F ∈ suppW p ↔
    ∀ (n : ℕ) (o : Fin n) (a : Fin n →₀ ℕ), (mark o F).coeff a ≠ 0 → p (tail a) :=
  forall₂_congr fun n o => by
    rw [mem_restrictSupport_iff]
    exact ⟨fun h a ha => h (mem_support_iff.2 ha), fun h a ha => h a (mem_support_iff.1 ha)⟩

/-- `L` is triangular for the dominance order. -/
lemma lax_mem_suppW {p : (ℕ → ℕ) → Prop} (hp : DownClosed p) (α : ℝ) {F : Polynomial SymF}
    (hF : F ∈ suppW p) : lax α F ∈ suppW p := fun n o => by
  rw [mark_lax]; exact cher_mem hp α o (hF n o)

lemma aeval_mem_suppW {p : (ℕ → ℕ) → Prop} (hp : DownClosed p) (α : ℝ) (q : Polynomial ℝ)
    {F : Polynomial SymF} (hF : F ∈ suppW p) : Polynomial.aeval (lax α) q F ∈ suppW p := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | monomial m a =>
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    refine Submodule.smul_mem _ _ ?_
    induction m with
    | zero => exact hF
    | succ m ih => rw [pow_succ', Module.End.mul_apply]; exact lax_mem_suppW hp α ih

lemma C_mem_suppW {p : (ℕ → ℕ) → Prop} {f : SymF} :
    Polynomial.C f ∈ suppW p ↔ ∀ κ, mCoeff κ f ≠ 0 → p (dtail κ) := by
  rw [mem_suppW]
  constructor
  · intro h κ hκ
    have h1 : tail (expF (κ.colLen 0 + 1) κ) = dtail κ := tail_expo (Nat.le_succ _)
    rw [← h1]
    exact h _ 0 _ (by rwa [mark_C, coeff_toVars f h1])
  · intro h n o a ha
    obtain ⟨κ, hκ⟩ := exists_dtail a
    rw [hκ]
    exact h κ (by rwa [mark_C, coeff_toVars f hκ] at ha)

lemma coeff_zero_mem_suppW {p : (ℕ → ℕ) → Prop} {F : Polynomial SymF} (hF : F ∈ suppW p) :
    Polynomial.C (F.coeff 0) ∈ suppW p := by
  refine C_mem_suppW.2 fun κ hκ => ?_
  have h1 : tail (expF (κ.colLen 0 + 1) κ) = dtail κ := tail_expo (Nat.le_succ _)
  rw [← h1]
  refine mem_suppW.1 hF _ (Fin.last _) _ ?_
  rwa [coeff_mark_of_eq_zero (rowLen_eq_zero le_rfl le_rfl), coeff_toVars _ h1]

/-! ### The action on the leading coefficients -/

/-- The coefficient of `Q_{oj} F` at `b`, if the exponents of `F` are not above `b`. -/
lemma coeff_exch (h : o ≠ j) (b : Fin n →₀ ℕ) {F : MvPolynomial (Fin n) ℝ}
    (hF : F ∈ restrictSupport ℝ {a : Fin n →₀ ℕ | Under (tail a) (tail b)}) :
    (exch o j F).coeff b =
      if b o < b j then F.coeff (b.mapDomain (Equiv.swap o j)) - F.coeff b else 0 := by
  classical
  -- only the first term of each sum contributes at `b`
  have h1 : ∀ (a : Fin n →₀ ℕ) (r : ℕ), Under (tail a) (tail b) →
      move a o j r (a o + a j - r) = b → min (a o) (a j) < r → r < max (a o) (a j) → False :=
    fun a r ha hr h2 h3 => by
      have h4 : (tail a (max r (a o + a j - r)) : ℕ) ≤ tail b (max r (a o + a j - r)) := ha.2 _
      rw [← hr, tail_move h, tail_split h a] at h4
      omega
  have h2 : ∀ a : Fin n →₀ ℕ, Under (tail a) (tail b) →
      (exch o j (monomial a 1)).coeff b = if b o < b j then
        (monomial a (1 : ℝ)).coeff (b.mapDomain (Equiv.swap o j)) - (monomial a (1 : ℝ)).coeff b
          else 0 := fun a ha => by
    have hsum : ∀ p q : ℕ, min (a o) (a j) = p → max (a o) (a j) = q → p < q →
        (∑ r ∈ Ico p q, monomial (move a o j r (a o + a j - r)) (1 : ℝ)).coeff b =
          if move a o j p (a o + a j - p) = b then 1 else 0 := fun p q hp hq hpq => by
      rw [coeff_sum, sum_eq_single_of_mem p (mem_Ico.2 ⟨le_rfl, hpq⟩), coeff_monomial]
      intro r hr hne
      rw [coeff_monomial]
      have h3 := mem_Ico.1 hr
      exact ite_eq_right fun h4 => h1 a r ha h4 (by omega) (by omega)
    have h7 : a o ≤ a j → b o < b j → a ≠ move b o j (b j) (b o) := fun h5 h6 h8 => by
      have h9 := move_fst b h (b j) (b o)
      have h10 := move_snd b o j (b j) (b o)
      rw [← h8] at h9 h10
      omega
    rw [exch_monomial, coeff_monomial, coeff_monomial, mapDomain_swap h, coeff_sub]
    rcases lt_trichotomy (a o) (a j) with h3 | h3 | h3
    · rw [Ico_eq_empty_of_le h3.le, sum_empty, coeff_zero', hsum _ _ (by omega) (by omega) h3]
      have h4 : move a o j (a o) (a o + a j - a o) = a :=
        (eq_move h).2 ⟨rfl, by omega, fun _ _ _ => rfl⟩
      rw [h4]
      by_cases h5 : b o < b j
      · rw [ite_eq_left h5, ite_eq_right (h7 h3.le h5)]
      · have h6 : a ≠ b := by rintro rfl; exact h5 h3
        rw [ite_eq_right h5, ite_eq_right h6, sub_zero]
    · rw [h3, Ico_self, sum_empty, coeff_zero', sub_zero]
      by_cases h5 : b o < b j
      · have h6 : a ≠ b := by rintro rfl; omega
        rw [ite_eq_left h5, ite_eq_right (h7 h3.le h5), ite_eq_right h6, sub_zero]
      · rw [ite_eq_right h5]
    · rw [Ico_eq_empty_of_le h3.le, sum_empty, coeff_zero', hsum _ _ (by omega) (by omega) h3,
        sub_zero]
      have h4 : move a o j (a j) (a o + a j - a j) = b ↔
          a = move b o j (b j) (b o) ∧ b o < b j := by
        rw [eq_move h, eq_comm (a := a), eq_move h]
        constructor
        · rintro ⟨h5, h6, h7⟩
          exact ⟨⟨by omega, by omega, fun i h8 h9 => (h7 i h8 h9).symm⟩, by omega⟩
        · rintro ⟨⟨h5, h6, h7⟩, h8⟩
          exact ⟨by omega, by omega, fun i h8 h9 => (h7 i h8 h9).symm⟩
      by_cases h5 : b o < b j
      · rw [ite_eq_left h5]
        have h6 : a ≠ b := by rintro rfl; omega
        rw [ite_eq_right h6, sub_zero]
        simp only [h4, h5, and_true]
      · rw [ite_eq_right h5, ite_eq_right fun h6 => h5 (h4.1 h6).2]
  have h3 : ∀ G : MvPolynomial (Fin n) ℝ, (exch o j G).coeff b =
      ∑ a ∈ G.support, G.coeff a * (exch o j (monomial a 1)).coeff b := fun G => by
    conv_lhs => rw [G.as_sum, map_sum, coeff_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [show monomial a (G.coeff a) = G.coeff a • (monomial a (1 : ℝ) : MvPolynomial _ ℝ) by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul, smul_eq_mul]
  have h4 : ∀ (G : MvPolynomial (Fin n) ℝ) (c : Fin n →₀ ℕ), G.coeff c =
      ∑ a ∈ G.support, G.coeff a * (monomial a (1 : ℝ)).coeff c := fun G c => by
    conv_lhs => rw [G.as_sum, coeff_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [coeff_monomial, coeff_monomial, mul_ite, mul_one, mul_zero]
  rw [h3, sum_congr rfl fun a ha => by rw [h2 a (hF ha)]]
  split_ifs with h5
  · conv_rhs => rw [h4 F, h4 F b, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => mul_sub _ _ _
  · simp

/-- The coefficient of an element of `Λ[w]` at the exponent vector `(μ₁, …, μ_n)` when the marked
variable is the one of row `i`. -/
noncomputable def lead (n : ℕ) (μ : YoungDiagram) (i : ℕ) : Polynomial SymF →ₗ[ℝ] ℝ :=
  if h : i < n then (lcoeff ℝ (expF n μ)).comp (mark ⟨i, h⟩).toLinearMap else 0

lemma lead_of_lt {i : ℕ} (h : i < n) (F : Polynomial SymF) :
    lead n μ i F = (mark ⟨i, h⟩ F).coeff (expF n μ) := by rw [lead, dite_eq_left h]; rfl

lemma mapDomain_swap_expF (i j : Fin n) (F : Polynomial SymF) :
    (mark i F).coeff ((expF n μ).mapDomain (Equiv.swap i j)) = (mark j F).coeff (expF n μ) := by
  have h := coeff_mark_perm (Equiv.swap i j) i F (a := (expF n μ).mapDomain (Equiv.swap i j))
    (b := expF n μ) fun k => by
      conv_lhs => rw [← Equiv.swap_apply_self i j k]
      exact Finsupp.mapDomain_apply_of_injective (Equiv.injective _) _ _
  rwa [Equiv.swap_apply_left] at h

/-- Rows of equal length have equal coefficients. -/
lemma lead_congr {i j : ℕ} (hi : i < n) (hj : j < n) (h : μ.rowLen i = μ.rowLen j)
    (F : Polynomial SymF) : lead n μ i F = lead n μ j F := by
  rw [lead_of_lt hi, lead_of_lt hj, ← mapDomain_swap_expF ⟨i, hi⟩ ⟨j, hj⟩]
  congr 1
  by_cases h1 : (⟨i, hi⟩ : Fin n) = ⟨j, hj⟩
  · rw [h1, Equiv.swap_self]; exact Finsupp.mapDomain_id.symm
  · rw [mapDomain_swap h1]
    exact ((eq_move h1).2 ⟨h, h.symm, fun _ _ _ => rfl⟩).symm

lemma coeff_X_mul_pderiv (o : Fin n) (F : MvPolynomial (Fin n) ℝ) (b : Fin n →₀ ℕ) :
    (X o * pderiv o F).coeff b = b o * F.coeff b := by
  classical
  rw [coeff_X_mul']
  split_ifs with h1
  · have h2 : 0 < b o := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 h1)
    have h3 : ((b - Finsupp.single o 1 : Fin n →₀ ℕ) o : ℝ) + 1 = b o := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub h2]; simp
    rw [coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h2), h3, mul_comm]
  · rw [Finsupp.mem_support_iff, not_not] at h1
    rw [h1, Nat.cast_zero, zero_mul]

/-- On the leading coefficients, `L` acts by a triangular matrix with the entries `α μ_i - i` on the
diagonal and `1` below it. -/
theorem lead_lax (α : ℝ) (h : μ.colLen 0 ≤ n) {F : Polynomial SymF}
    (hF : F ∈ suppW fun x => Under x (dtail μ)) {i : ℕ} (hi : i < n) :
    lead n μ i (lax α F) = (α * μ.rowLen i - i) * lead n μ i F + ∑ j ∈ range i, lead n μ j F := by
  have h1 : tail (expF n μ) = dtail μ := tail_expo h
  have h2 : ∀ j ∈ univ.erase (⟨i, hi⟩ : Fin n),
      (exch ⟨i, hi⟩ j (mark ⟨i, hi⟩ F)).coeff (expF n μ) =
        if (j : ℕ) < i then lead n μ j F - lead n μ i F else 0 := fun j hj => by
    have h3 := (ne_of_mem_erase hj).symm
    rw [coeff_exch h3 (expF n μ) (by rw [h1]; exact hF n _), mapDomain_swap_expF, lead_of_lt j.2,
      lead_of_lt hi]
    have h4 : (j : ℕ) ≠ i := fun h5 => h3 (Fin.ext h5.symm)
    by_cases h5 : (j : ℕ) < i
    · rw [ite_eq_left h5]
      rcases (μ.rowLen_anti _ _ h5.le).lt_or_eq with h6 | h6
      · exact ite_eq_left (show expF n μ ⟨i, hi⟩ < expF n μ j from h6)
      · have h7 := lead_congr j.2 hi h6.symm F
        rw [lead_of_lt j.2, lead_of_lt hi] at h7
        rw [ite_eq_right (show ¬ expF n μ ⟨i, hi⟩ < expF n μ j from h6.not_lt)]
        exact (sub_eq_zero.2 h7).symm
    · rw [ite_eq_right h5]
      exact ite_eq_right (show ¬ expF n μ ⟨i, hi⟩ < expF n μ j from
        not_lt.2 (μ.rowLen_anti _ _ (not_lt.1 h5)))
  have h3 : ∑ j ∈ univ.erase (⟨i, hi⟩ : Fin n), (if (j : ℕ) < i then
      lead n μ j F - lead n μ i F else 0) = ∑ j ∈ range i, (lead n μ j F - lead n μ i F) := by
    rw [sum_erase _ (by simp), Fin.sum_univ_eq_sum_range (fun j => if j < i then
      lead n μ j F - lead n μ i F else 0) n, ← sum_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [lead_of_lt hi, mark_lax, cher_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_smul, coeff_sum, sum_congr rfl h2, h3, coeff_X_mul_pderiv, sum_sub_distrib, sum_const,
    card_range, nsmul_eq_mul, smul_eq_mul, ← lead_of_lt hi, coe_expF, expo]
  ring

end JackFunctions
