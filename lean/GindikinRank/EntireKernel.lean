/-
"The Barnes--Gindikin Symbol at Fractional Rank", Theorem 12.2: the kernel
`B_{r,s}(x, y) = ∑_{λ ∈ 𝒮} P_λ(x) P_λ(y)/π_λ(s)` converges, and `B_{r,s}(x, ȳ)` is the reproducing
kernel of a Hilbert space of entire functions on `ℂⁿ`.

The Jack polynomials are those of `GindikinRank.JackPolynomials`. The series is dominated by a sum
over all sequences `(λ₁, …, λ_n)` that factors into `n` exponential series; the paper sums over the
partitions of each `m` instead. The space is given as `ℓ²(𝒮)`, where the sequence `(c_λ √π_λ(s))`
stands for the function `∑ c_λ P_λ`, and `jackSpace_range` identifies the functions.
-/
import GindikinRank.JackPolynomials
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Ring.InfiniteSum

namespace GindikinRank

open Finset Filter Topology

variable {r D s : ℝ} {n : ℕ}

/-! ### Convergence -/

/-- The set `𝒮` of the partitions with at most `n` rows and `π_λ(s) > 0`. -/
abbrev Modes (r D s : ℝ) (n : ℕ) : Type :=
  {μ : YoungDiagram // μ.colLen 0 ≤ n ∧ 0 < pivot r D μ s}

lemma summable_pi_prod {w : ℕ → ℝ} (h0 : ∀ q, 0 ≤ w q) (hw : Summable w) (n : ℕ) :
    Summable fun v : Fin n → ℕ => ∏ i, w (v i) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    have h1 : Summable fun p : ℕ × (Fin n → ℕ) => w p.1 * ∏ i, w (p.2 i) :=
      Summable.mul_of_nonneg (f := w) (g := fun v : Fin n → ℕ => ∏ i, w (v i)) hw ih h0
        fun v => prod_nonneg fun i _ => h0 _
    refine (h1.comp_injective (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).symm.injective).congr
      fun v => ?_
    rw [Fin.prod_univ_succ]
    rfl

lemma summable_weight (A : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun q : ℕ => ((q : ℝ) + 1) ^ A * R ^ q / q.factorial := by
  refine Summable.of_nonneg_of_le (fun q => by positivity) (fun q => ?_)
    ((Real.summable_pow_div_factorial (Real.exp 1 * R)).mul_left (A.factorial * Real.exp 1))
  have h1 : ((q : ℝ) + 1) ^ A ≤ A.factorial * (Real.exp 1 * Real.exp 1 ^ q) := by
    have h2 := Real.pow_div_factorial_le_exp (x := (q : ℝ) + 1) (by positivity) A
    rw [div_le_iff₀ (by positivity)] at h2
    refine h2.trans (le_of_eq ?_)
    rw [Real.exp_add, ← Real.exp_nat_mul, mul_one]; ring
  calc ((q : ℝ) + 1) ^ A * R ^ q / q.factorial
      ≤ A.factorial * (Real.exp 1 * Real.exp 1 ^ q) * R ^ q / q.factorial := by gcongr
    _ = _ := by rw [mul_pow]; ring

lemma add_one_le_prod (f : ℕ → ℕ) (n : ℕ) :
    ((∑ i ∈ range n, f i : ℕ) : ℝ) + 1 ≤ ∏ i ∈ range n, ((f i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, prod_range_succ]
    have h1 : (0 : ℝ) ≤ (∑ i ∈ range n, f i : ℕ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ f n := Nat.cast_nonneg _
    push_cast at ih h1 ⊢
    nlinarith

/-- The majorant `(m + 1)^A R^m/∏ λ_i!` is summable over the partitions with at most `n` rows. -/
lemma summable_majorant (n A : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ n} =>
      ((μ.1.card : ℝ) + 1) ^ A * R ^ μ.1.card / ∏ i ∈ range n, ((μ.1.rowLen i).factorial : ℝ) := by
  have h1 := summable_pi_prod (fun q => by positivity) (summable_weight A hR) n
  have hinj : Function.Injective fun (μ : {μ : YoungDiagram // μ.colLen 0 ≤ n}) (i : Fin n) =>
      μ.1.rowLen i := fun μ ν h =>
    Subtype.ext (ext_rowLen μ.2 ν.2 fun i hi => congrFun h ⟨i, hi⟩)
  refine Summable.of_nonneg_of_le (fun μ => by positivity) (fun μ => ?_) (h1.comp_injective hinj)
  have h2 := sum_rowLen μ.2
  have h3 := add_one_le_prod (fun i => μ.1.rowLen i) n
  rw [h2] at h3
  rw [Function.comp, Fin.prod_univ_eq_prod_range (fun i => ((μ.1.rowLen i : ℝ) + 1) ^ A *
    R ^ μ.1.rowLen i / (μ.1.rowLen i).factorial) n, prod_div_distrib, prod_mul_distrib,
    prod_pow_eq_pow_sum, h2, prod_pow]
  gcongr

/-- For `|x_i| ≤ ρ` the squares `|P_μ(x)|²/π_μ(s)` have a summable majorant. -/
lemma exists_majorant (hD : 0 < D) (r s : ℝ) (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ M : YoungDiagram → ℝ, (∀ μ, 0 ≤ M μ) ∧
      (∀ (μ : YoungDiagram) (x : Fin n → ℂ), (∀ i, ‖x i‖ ≤ ρ) → ‖jack D n μ x‖ ≤ M μ) ∧
      Summable fun μ : Modes r D s n => M μ.1 ^ 2 / pivot r D μ.1 s := by
  obtain ⟨C₀, A, hC₀, hA⟩ := exists_jack_le hD n
  obtain ⟨C, A', hC, hA'⟩ := inv_pivot_le hD r s n
  refine ⟨fun μ => C₀ * ((μ.card : ℝ) + 1) ^ A * ρ ^ μ.card, fun μ => by positivity,
    fun μ x hx => hA μ ρ x hρ hx, ?_⟩
  have h1 := (summable_majorant n (A * 2 + A') (R := ρ ^ 2) (by positivity)).mul_left (C₀ ^ 2 * C)
  have hinj : Function.Injective fun μ : Modes r D s n =>
      (⟨μ.1, μ.2.1⟩ : {μ : YoungDiagram // μ.colLen 0 ≤ n}) := fun μ ν h =>
    Subtype.ext (Subtype.mk.inj h)
  refine Summable.of_nonneg_of_le (fun μ => div_nonneg (sq_nonneg _) μ.2.2.le) (fun μ => ?_)
    (h1.comp_injective hinj)
  have h2 := hA' μ.1 μ.2.1 μ.2.2
  calc (C₀ * ((μ.1.card : ℝ) + 1) ^ A * ρ ^ μ.1.card) ^ 2 / pivot r D μ.1 s
      = (C₀ * ((μ.1.card : ℝ) + 1) ^ A * ρ ^ μ.1.card) ^ 2 * (1 / pivot r D μ.1 s) := by ring
    _ ≤ (C₀ * ((μ.1.card : ℝ) + 1) ^ A * ρ ^ μ.1.card) ^ 2 * (C * ((μ.1.card : ℝ) + 1) ^ A' /
          ∏ i ∈ range n, ((μ.1.rowLen i).factorial : ℝ)) := by
        push_cast at h2; gcongr
    _ = _ := by
        simp only [Function.comp]
        rw [pow_add, pow_mul, mul_pow, mul_pow, ← pow_mul ρ, ← pow_mul ρ, mul_comm 2 μ.1.card]
        ring

/-- The terms of the kernel, `P_μ(x) P_μ(y)/π_μ(s)`. -/
noncomputable def kernelTerm (r D s : ℝ) (n : ℕ) (μ : YoungDiagram) (x y : Fin n → ℂ) : ℂ :=
  jack D n μ x * jack D n μ y / (pivot r D μ s : ℝ)

/-- The kernel `B_{r,s}` of Theorem 12.2. -/
noncomputable def entireKernel (r D s : ℝ) (n : ℕ) (x y : Fin n → ℂ) : ℂ :=
  ∑' μ : Modes r D s n, kernelTerm r D s n μ.1 x y

/-- Theorem 12.2, convergence: the series of `B_{r,s}` converges absolutely, with a majorant that is
uniform on every polydisc, and locally uniformly on `ℂⁿ × ℂⁿ`. -/
theorem entireKernel_converges (hD : 0 < D) (r s : ℝ) (n : ℕ) :
    (∀ ρ : ℝ, ∃ u : Modes r D s n → ℝ, Summable u ∧ ∀ (μ : Modes r D s n) (x y : Fin n → ℂ),
      (∀ i, ‖x i‖ ≤ ρ) → (∀ i, ‖y i‖ ≤ ρ) → ‖kernelTerm r D s n μ.1 x y‖ ≤ u μ) ∧
    TendstoLocallyUniformly
      (fun (F : Finset (Modes r D s n)) (p : (Fin n → ℂ) × (Fin n → ℂ)) =>
        ∑ μ ∈ F, kernelTerm r D s n μ.1 p.1 p.2)
      (fun p => entireKernel r D s n p.1 p.2) atTop := by
  have h1 : ∀ ρ : ℝ, ∃ u : Modes r D s n → ℝ, Summable u ∧
      ∀ (μ : Modes r D s n) (x y : Fin n → ℂ), (∀ i, ‖x i‖ ≤ ρ) → (∀ i, ‖y i‖ ≤ ρ) →
        ‖kernelTerm r D s n μ.1 x y‖ ≤ u μ := fun ρ => by
    obtain ⟨M, hM0, hM, hs⟩ := exists_majorant hD r s n (abs_nonneg ρ)
    refine ⟨_, hs, fun μ x y hx hy => ?_⟩
    have hp := μ.2.2
    rw [kernelTerm, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le, sq]
    have e1 := hM μ.1 x fun i => (hx i).trans (le_abs_self ρ)
    have e2 := hM μ.1 y fun i => (hy i).trans (le_abs_self ρ)
    have := hM0 μ.1
    gcongr
  refine ⟨h1, ?_⟩
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨ρ, hρ⟩ := hK.isBounded.exists_norm_le
  obtain ⟨u, hu, h2⟩ := h1 ρ
  refine tendstoUniformlyOn_tsum hu fun μ p hp => h2 μ p.1 p.2 (fun i => ?_) fun i => ?_
  · exact (norm_le_pi_norm p.1 i).trans ((norm_fst_le p).trans (hρ p hp))
  · exact (norm_le_pi_norm p.2 i).trans ((norm_snd_le p).trans (hρ p hp))

/-! ### The Hilbert space -/

/-- The Hilbert space of Theorem 12.2 as a space of sequences: the entry of `f` at `μ` is
`c_μ √π_μ(s)`, where `c_μ` are the coefficients of the function `∑ c_μ P_μ`. -/
abbrev JackSpace (r D s : ℝ) (n : ℕ) : Type := lp (fun _ : Modes r D s n => ℂ) 2

/-- `P_μ(x)/√π_μ(s)`. -/
noncomputable def unitJack (r D s : ℝ) (n : ℕ) (x : Fin n → ℂ) (μ : Modes r D s n) : ℂ :=
  jack D n μ.1 x / (Real.sqrt (pivot r D μ.1 s) : ℝ)

lemma norm_unitJack_sq (x : Fin n → ℂ) (μ : Modes r D s n) :
    ‖unitJack r D s n x μ‖ ^ 2 = ‖jack D n μ.1 x‖ ^ 2 / pivot r D μ.1 s := by
  rw [unitJack, norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt μ.2.2.le]

lemma summable_unitJack (hD : 0 < D) (x : Fin n → ℂ) :
    Summable fun μ : Modes r D s n => ‖unitJack r D s n x μ‖ ^ 2 := by
  obtain ⟨M, hM0, hM, hs⟩ := exists_majorant hD r s n (norm_nonneg x)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun μ => ?_) hs
  rw [norm_unitJack_sq]
  have := hM μ.1 x (norm_le_pi_norm x)
  have := μ.2.2
  gcongr

lemma memlp_two_iff {ι : Type*} {f : ι → ℂ} :
    Memℓp f 2 ↔ Summable fun i => ‖f i‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

/-- The vector that represents the evaluation at `x`. -/
noncomputable def evalVec (hD : 0 < D) (r s : ℝ) (n : ℕ) (x : Fin n → ℂ) : JackSpace r D s n :=
  ⟨fun μ => starRingEnd ℂ (unitJack r D s n x μ), memlp_two_iff.2 (by
    simpa using summable_unitJack hD x)⟩

lemma hasSum_evalVec (hD : 0 < D) (x : Fin n → ℂ) (f : JackSpace r D s n) :
    HasSum (fun μ => f μ * unitJack r D s n x μ) (inner ℂ (evalVec hD r s n x) f) := by
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (evalVec hD r s n x) f
  simpa [evalVec] using h1

/-- A power series that vanishes on the unit disc has zero coefficients. -/
lemma coeff_eq_zero {a : ℕ → ℂ} (ha : Summable fun j => ‖a j‖)
    (h : ∀ t : ℂ, ‖t‖ ≤ 1 → HasSum (fun j => t ^ j * a j) 0) (m : ℕ) : a m = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    set G : ℂ → ℂ := fun t => ∑' j, t ^ j * a (j + m) with hG
    have ha' : Summable fun j => ‖a (j + m)‖ := (summable_nat_add_iff m).2 ha
    have h1 : ContinuousOn G (Metric.closedBall 0 1) := by
      refine continuousOn_tsum (fun j => by fun_prop) ha' fun j t ht => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 ht))
    have h2 : ∀ t : ℂ, ‖t‖ ≤ 1 → t ≠ 0 → G t = 0 := fun t ht ht0 => by
      have h3 := (hasSum_nat_add_iff' m).2 (h t ht)
      rw [sum_eq_zero fun j hj => by rw [ih j (mem_range.1 hj), mul_zero], sub_zero] at h3
      have h4 := h3.mul_left (t ^ m)⁻¹
      rw [mul_zero] at h4
      refine (h4.congr_fun fun j => ?_).tsum_eq
      rw [pow_add]; field_simp
    have h3 : G 0 = a m := by
      simp only [hG]
      rw [tsum_eq_single 0 fun j hj => by rw [zero_pow hj, zero_mul]]
      simp
    have h4 : Tendsto G (𝓝[≠] 0) (𝓝 (G 0)) :=
      ((h1 0 (by simp)).continuousAt (Metric.closedBall_mem_nhds 0 one_pos)).tendsto.mono_left
        nhdsWithin_le_nhds
    have h5 : Tendsto G (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)] with t ht ht'
      exact (h2 t (mem_closedBall_zero_iff.1 ht') ht).symm
    rw [← h3]
    exact tendsto_nhds_unique h4 h5

lemma jack_independent' (hD : 0 < D) {ι : Type*} [Fintype ι] {e : ι → YoungDiagram}
    (he : Function.Injective e) (hn : ∀ i, (e i).colLen 0 ≤ n) (c : ι → ℂ)
    (h : ∀ x, ∑ i, c i * jack D n (e i) x = 0) (i : ι) : c i = 0 := by
  have h1 := jack_independent hD n (univ.map ⟨e, he⟩) (Function.extend e c 0)
    (fun μ hμ => by
      obtain ⟨i, -, rfl⟩ := mem_map.1 hμ
      exact hn i)
    (fun x => by
      rw [sum_map, ← h x]
      exact sum_congr rfl fun i _ => by
        rw [Function.Embedding.coeFn_mk, he.extend_apply])
    (e i) (mem_map.2 ⟨i, mem_univ i, rfl⟩)
  rwa [he.extend_apply] at h1

/-- The coefficients of `∑ c_μ P_μ` are determined by the function. -/
lemma evalVec_total (hD : 0 < D) (f : JackSpace r D s n)
    (h : ∀ x, inner ℂ (evalVec hD r s n x) f = 0) : f = 0 := by
  ext μ₀
  set deg : Modes r D s n → ℕ := fun μ => μ.1.card with hdeg
  have hfin : Finite {μ : Modes r D s n // deg μ = μ₀.1.card} := by
    have h1 := (finite_card_le μ₀.1.card).to_subtype
    exact Finite.of_injective
      (fun μ => (⟨μ.1.1, μ.2.le⟩ : {μ : YoungDiagram | μ.card ≤ μ₀.1.card}))
      fun μ ν hμν => Subtype.ext (Subtype.ext (Subtype.mk.inj hμν))
  have key : ∀ x : Fin n → ℂ,
      ∑' μ : {μ : Modes r D s n // deg μ = μ₀.1.card}, f μ.1 * unitJack r D s n x μ.1 = 0 := by
    intro x
    have hs : Summable fun μ => ‖f μ * unitJack r D s n x μ‖ :=
      (hasSum_evalVec hD x f).summable.norm
    set e := Equiv.sigmaFiberEquiv deg with he
    have hs' : Summable fun p : (j : ℕ) × {μ // deg μ = j} =>
        ‖f p.2.1 * unitJack r D s n x p.2.1‖ := e.summable_iff.2 hs
    refine coeff_eq_zero (a := fun j => ∑' μ : {μ // deg μ = j}, f μ.1 * unitJack r D s n x μ.1)
      ?_ ?_ μ₀.1.card
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hs'.sigma
      exact norm_tsum_le_tsum_norm (hs'.sigma_factor j)
    · intro t _
      have h1 := hasSum_evalVec hD (fun i => t * x i) f
      rw [h] at h1
      have h2 := e.hasSum_iff.2 h1
      have h3 := h2.sigma fun j => (h2.summable.sigma_factor j).hasSum
      refine h3.congr_fun fun j => ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun μ => ?_
      have h4 : e ⟨j, μ⟩ = μ.1 := rfl
      have h5 : μ.1.1.card = j := μ.2
      simp only [Function.comp, h4]
      rw [unitJack, unitJack, jack_smul hD, h5]
      ring
  have := Fintype.ofFinite {μ : Modes r D s n // deg μ = μ₀.1.card}
  have h2 := jack_independent' hD (e := fun μ : {μ : Modes r D s n // deg μ = μ₀.1.card} => μ.1.1)
    (fun μ ν hμν => Subtype.ext (Subtype.ext hμν)) (fun μ => μ.1.2.1)
    (fun μ => f μ.1 / (Real.sqrt (pivot r D μ.1.1 s) : ℝ)) (fun x => by
      rw [← key x, tsum_fintype]
      exact sum_congr rfl fun μ _ => by rw [unitJack]; ring) ⟨μ₀, rfl⟩
  have h3 : ((Real.sqrt (pivot r D μ₀.1 s) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 μ₀.2.2).ne'
  simpa [h3] using h2

/-- The space of Theorem 12.2 as a reproducing kernel Hilbert space: the sequence `f` is the
function `x ↦ ∑ f_μ P_μ(x)/√π_μ(s)`. -/
noncomputable instance [hD : Fact (0 < D)] : RKHS ℂ (JackSpace r D s n) (Fin n → ℂ) ℂ where
  coeCLM := ContinuousLinearMap.pi fun x => innerSL ℂ (evalVec hD.out r s n x)
  coeCLM_injective := by
    refine (injective_iff_map_eq_zero _).2 fun f hf => evalVec_total hD.out f fun x => ?_
    exact congrFun hf x

section Space

variable [hD : Fact (0 < D)]

/-- The function on `ℂⁿ` given by an element of the space. -/
noncomputable def toFun (f : JackSpace r D s n) : (Fin n → ℂ) → ℂ := RKHS.coeCLM ℂ f

lemma toFun_apply (f : JackSpace r D s n) (x : Fin n → ℂ) :
    toFun f x = inner ℂ (evalVec hD.out r s n x) f := rfl

omit hD in
lemma sqrt_pivot_ne_zero (μ : Modes r D s n) : ((Real.sqrt (pivot r D μ.1 s) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 μ.2.2).ne'

/-- Theorem 12.2, the space: its functions are the sums `∑ c_μ P_μ` over `𝒮` with
`∑ |c_μ|² π_μ(s) < ∞`. -/
theorem jackSpace_range : Set.range (toFun : JackSpace r D s n → (Fin n → ℂ) → ℂ) =
    {g | ∃ c : Modes r D s n → ℂ, (Summable fun μ => ‖c μ‖ ^ 2 * pivot r D μ.1 s) ∧
      ∀ x, HasSum (fun μ => c μ * jack D n μ.1 x) (g x)} := by
  ext g
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun μ => f μ / (Real.sqrt (pivot r D μ.1 s) : ℝ), ?_, fun x => ?_⟩
    · refine (memlp_two_iff.1 (lp.memℓp f)).congr fun μ => ?_
      have := μ.2.2
      rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt this.le, div_mul_cancel₀ _ this.ne']
    · refine (hasSum_evalVec hD.out x f).congr_fun fun μ => ?_
      rw [unitJack]; ring
  · rintro ⟨c, hc, hg⟩
    have h1 : Memℓp (fun μ : Modes r D s n => c μ * (Real.sqrt (pivot r D μ.1 s) : ℝ)) 2 := by
      refine memlp_two_iff.2 (hc.congr fun μ => ?_)
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt μ.2.2.le]
    refine ⟨⟨_, h1⟩, funext fun x => (hasSum_evalVec hD.out x ⟨_, h1⟩).unique
      ((hg x).congr_fun fun μ => ?_)⟩
    have := sqrt_pivot_ne_zero μ
    change c μ * (Real.sqrt (pivot r D μ.1 s) : ℝ) * unitJack r D s n x μ = _
    rw [unitJack]; field_simp

/-- Theorem 12.2, the norm: `‖f‖² = ∑ |c_μ|² π_μ(s)` for `f = ∑ c_μ P_μ`, and the coefficients are
determined by the function. -/
theorem jackSpace_norm (f : JackSpace r D s n) {c : Modes r D s n → ℂ}
    (hc : Summable fun μ => ‖c μ‖ ^ 2 * pivot r D μ.1 s)
    (hf : ∀ x, HasSum (fun μ => c μ * jack D n μ.1 x) (toFun f x)) :
    (∀ μ, c μ = f μ / (Real.sqrt (pivot r D μ.1 s) : ℝ)) ∧
      ‖f‖ ^ 2 = ∑' μ, ‖c μ‖ ^ 2 * pivot r D μ.1 s := by
  have h1 : Memℓp (fun μ : Modes r D s n => c μ * (Real.sqrt (pivot r D μ.1 s) : ℝ)) 2 := by
    refine memlp_two_iff.2 (hc.congr fun μ => ?_)
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt μ.2.2.le]
  have h2 : f = ⟨_, h1⟩ := by
    refine RKHS.coeCLM_injective (𝕜 := ℂ) (funext fun x => ?_)
    refine (hf x).unique ((hasSum_evalVec hD.out x ⟨_, h1⟩).congr_fun fun μ => ?_)
    have := sqrt_pivot_ne_zero μ
    change _ = c μ * (Real.sqrt (pivot r D μ.1 s) : ℝ) * unitJack r D s n x μ
    rw [unitJack]; field_simp
  have h3 : ∀ μ, f μ = c μ * (Real.sqrt (pivot r D μ.1 s) : ℝ) := fun μ => by rw [h2]
  refine ⟨fun μ => by rw [h3, mul_div_cancel_right₀ _ (sqrt_pivot_ne_zero μ)], ?_⟩
  have h4 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  norm_num at h4
  rw [h4]
  refine tsum_congr fun μ => ?_
  rw [h3, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt μ.2.2.le]

lemma kerFun_eq (y : Fin n → ℂ) (v : ℂ) :
    RKHS.kerFun (JackSpace r D s n) y v = v • evalVec hD.out r s n y := by
  refine ext_inner_right ℂ fun f => ?_
  rw [RKHS.kerFun_inner, inner_smul_left]
  simp only [RCLike.inner_apply', ← toFun_apply]
  rfl

omit hD in
lemma conj_unitJack_mul (x y : Fin n → ℂ) (μ : Modes r D s n) :
    starRingEnd ℂ (unitJack r D s n y μ) * unitJack r D s n x μ =
      kernelTerm r D s n μ.1 x fun i => starRingEnd ℂ (y i) := by
  have h5 := sqrt_pivot_ne_zero μ
  have h6 : ((pivot r D μ.1 s : ℝ) : ℂ) = (Real.sqrt (pivot r D μ.1 s) : ℝ) *
      (Real.sqrt (pivot r D μ.1 s) : ℝ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt μ.2.2.le]
  rw [unitJack, unitJack, kernelTerm, h6, jack_conj, map_div₀, Complex.conj_ofReal]
  field_simp

/-- Theorem 12.2, reproduction: `(x, y) ↦ B_{r,s}(x, ȳ)` is the reproducing kernel of the space. -/
theorem jackSpace_kernel (x y : Fin n → ℂ) : RKHS.kernel (JackSpace r D s n) x y =
    entireKernel r D s n x (fun i => starRingEnd ℂ (y i)) • ContinuousLinearMap.id ℂ ℂ := by
  refine ContinuousLinearMap.ext_ring ?_
  rw [← RKHS.kerFun_apply, kerFun_eq, one_smul]
  change toFun _ x = _
  rw [toFun_apply]
  refine (hasSum_evalVec hD.out x _).unique ?_
  have h1 := (entireKernel_converges hD.out r s n).1 (max ‖x‖ ‖y‖)
  obtain ⟨u, hu, h2⟩ := h1
  have h3 : Summable fun μ : Modes r D s n =>
      kernelTerm r D s n μ.1 x fun i => starRingEnd ℂ (y i) :=
    Summable.of_norm_bounded hu fun μ => h2 μ x _
      (fun i => (norm_le_pi_norm x i).trans (le_max_left _ _))
      fun i => by
        rw [RCLike.norm_conj]; exact (norm_le_pi_norm y i).trans (le_max_right _ _)
  have h4 : (entireKernel r D s n x (fun i => starRingEnd ℂ (y i)) •
      ContinuousLinearMap.id ℂ ℂ) 1 = entireKernel r D s n x fun i => starRingEnd ℂ (y i) := by
    simp
  rw [h4]
  refine h3.hasSum.congr_fun fun μ => ?_
  exact conj_unitJack_mul x y μ

/-! ### The functions are entire -/

omit hD in
/-- A series of differentiable functions with summable bounds for the derivatives. -/
lemma differentiableAt_tsum {ι : Type*} {g : ι → (Fin n → ℂ) → ℂ} {u : ι → ℝ} {x₀ : Fin n → ℂ}
    (hu : Summable u) (hg : ∀ i, Differentiable ℂ (g i))
    (hb : ∀ i, ∀ x ∈ Metric.ball x₀ 1, ‖fderiv ℂ (g i) x‖ ≤ u i) (h0 : Summable fun i => g i x₀) :
    DifferentiableAt ℂ (fun x => ∑' i, g i x) x₀ :=
  (hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun i x _ => (hg i x).hasFDerivAt) hb (Metric.mem_ball_self one_pos) h0
      (Metric.mem_ball_self one_pos)).differentiableAt

lemma norm_fderiv_jack_le (D : ℝ) (n : ℕ) (μ : YoungDiagram) {ρ M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : Fin n → ℂ, (∀ i, ‖x i‖ ≤ ρ + 1) → ‖jack D n μ x‖ ≤ M) {x : Fin n → ℂ}
    (hx : ‖x‖ ≤ ρ) : ‖fderiv ℂ (jack D n μ) x‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hM0 fun v hv => ?_
  have h1 : HasDerivAt (fun t : ℂ => jack D n μ (x + t • v)) (fderiv ℂ (jack D n μ) x v) 0 := by
    have h2 : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
    have h3 : HasFDerivAt (jack D n μ) (fderiv ℂ (jack D n μ) x) (x + (0 : ℂ) • v) := by
      rw [zero_smul, add_zero]; exact (differentiable_jack D n μ x).hasFDerivAt
    exact h3.comp_hasDerivAt (0 : ℂ) h2
  rw [← h1.deriv]
  have h4 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun t : ℂ =>
    jack D n μ (x + t • v)) (c := 0) (R := 1) (C := M) one_pos ?_ fun t ht => ?_
  · simpa using h4
  · refine Differentiable.diffContOnCl ((differentiable_jack D n μ).comp ?_)
    fun_prop
  · refine hM _ fun i => (norm_le_pi_norm _ i).trans ((norm_add_le _ _).trans ?_)
    rw [norm_smul, hv, mem_sphere_zero_iff_norm.1 ht, one_mul]
    gcongr

/-- Theorem 12.2: the functions of the space are entire on `ℂⁿ`. -/
theorem jackSpace_differentiable (f : JackSpace r D s n) :
    Differentiable ℂ (toFun f) := by
  intro x₀
  obtain ⟨M, hM0, hM, hs⟩ := exists_majorant hD.out r s n (ρ := ‖x₀‖ + 1 + 1) (by positivity)
  have hf := memlp_two_iff.1 (lp.memℓp f)
  set c : Modes r D s n → ℂ := fun μ => f μ / (Real.sqrt (pivot r D μ.1 s) : ℝ) with hc
  have h1 : ∀ x, HasSum (fun μ => c μ * jack D n μ.1 x) (toFun f x) := fun x =>
    (hasSum_evalVec hD.out x f).congr_fun fun μ => by rw [unitJack, hc]; ring
  have h2 : toFun f = fun x => ∑' μ, c μ * jack D n μ.1 x :=
    funext fun x => (h1 x).tsum_eq.symm
  rw [h2]
  have h3 : ∀ μ : Modes r D s n, ‖c μ‖ * M μ.1 ≤ ‖f μ‖ ^ 2 + M μ.1 ^ 2 / pivot r D μ.1 s := by
    intro μ
    have hp := μ.2.2
    have e1 : ‖c μ‖ * M μ.1 = ‖f μ‖ * (M μ.1 / Real.sqrt (pivot r D μ.1 s)) := by
      rw [hc, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; ring
    have e2 : M μ.1 ^ 2 / pivot r D μ.1 s = (M μ.1 / Real.sqrt (pivot r D μ.1 s)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hp.le]
    rw [e1, e2]
    nlinarith [sq_nonneg (‖f μ‖ - M μ.1 / Real.sqrt (pivot r D μ.1 s)), sq_nonneg ‖f μ‖,
      sq_nonneg (M μ.1 / Real.sqrt (pivot r D μ.1 s))]
  refine differentiableAt_tsum (hf.add hs)
    (fun μ => (differentiable_jack D n μ.1).const_mul (c μ)) (fun μ x hx => ?_) (h1 x₀).summable
  refine le_trans ?_ (h3 μ)
  have h4 : ‖x‖ ≤ ‖x₀‖ + 1 := by
    have h5 := norm_add_le x₀ (x - x₀)
    rw [add_sub_cancel] at h5
    have h6 := mem_ball_iff_norm.1 hx
    linarith
  rw [fderiv_const_mul (differentiable_jack D n μ.1 x), norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_fderiv_jack_le D n μ.1 (hM0 _) (hM μ.1) h4) (norm_nonneg _)

/-- Theorem 12.2: the functions of the space are symmetric. -/
theorem jackSpace_symmetric (f : JackSpace r D s n) (e : Equiv.Perm (Fin n)) (x : Fin n → ℂ) :
    toFun f (x ∘ e) = toFun f x := by
  refine (hasSum_evalVec hD.out (x ∘ e) f).unique ((hasSum_evalVec hD.out x f).congr_fun
    fun μ => ?_)
  rw [unitJack, unitJack, jack_comp_perm hD.out]

/-! ### The finite-dimensional subspaces -/

/-- The kernel `B_{N,r,s}` of Definition 8.6 in `n` variables. -/
noncomputable def truncKernel (r D s : ℝ) (n N : ℕ) (x y : Fin n → ℂ) : ℂ :=
  ∑ μ ∈ (finite_card_le N).toFinset, kernelTerm r D s n μ x y

/-- The elements of the space of degree at most `N`. -/
def lowDegree (r D s : ℝ) (n N : ℕ) : Submodule ℂ (JackSpace r D s n) where
  carrier := {f | ∀ μ : Modes r D s n, N < μ.1.card → f μ = 0}
  add_mem' := fun {f g} hf hg μ hμ => by
    rw [lp.coeFn_add, Pi.add_apply, hf μ hμ, hg μ hμ, add_zero]
  zero_mem' := fun μ _ => by rw [lp.coeFn_zero, Pi.zero_apply]
  smul_mem' := fun c f hf μ hμ => by
    rw [lp.coeFn_smul, Pi.smul_apply, hf μ hμ, smul_zero]

/-- Theorem 12.2, last part: if the pivots up to degree `N` are positive, then `B_{N,r,s}(x, ȳ)`
reproduces the subspace of the elements of degree at most `N`. -/
theorem truncKernel_reproducing {N : ℕ} (hpos : ∀ μ : YoungDiagram, μ.card ≤ N → 0 < pivot r D μ s)
    (y : Fin n → ℂ) : ∃ K ∈ lowDegree r D s n N,
      (∀ x, toFun K x = truncKernel r D s n N x fun i => starRingEnd ℂ (y i)) ∧
        ∀ f ∈ lowDegree r D s n N, inner ℂ K f = toFun f y := by
  classical
  set k : Modes r D s n → ℂ := fun μ =>
    if μ.1.card ≤ N then starRingEnd ℂ (unitJack r D s n y μ) else 0 with hk
  have hmem : Memℓp k 2 := by
    refine memlp_two_iff.2 (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun μ => ?_)
      (summable_unitJack hD.out y))
    simp only [hk]
    split_ifs
    · rw [RCLike.norm_conj]
    · simp
  refine ⟨⟨k, hmem⟩, fun μ hμ => ite_eq_right (not_le.2 hμ), fun x => ?_, fun f hf => ?_⟩
  · set F : YoungDiagram → ℂ := fun μ =>
      if μ.card ≤ N then kernelTerm r D s n μ x fun i => starRingEnd ℂ (y i) else 0 with hF
    have h1 : HasSum F (truncKernel r D s n N x fun i => starRingEnd ℂ (y i)) := by
      rw [truncKernel, sum_congr rfl fun μ hμ => (ite_eq_left
        (show μ.card ≤ N from (finite_card_le N).mem_toFinset.1 hμ)).symm]
      refine hasSum_sum_of_ne_finset_zero fun μ hμ => ite_eq_right fun h => hμ ?_
      exact (finite_card_le N).mem_toFinset.2 h
    have h2 : Function.Injective fun μ : Modes r D s n => μ.1 := Subtype.val_injective
    rw [← h2.hasSum_iff fun μ hμ => ?_] at h1
    · refine (hasSum_evalVec hD.out x _).unique (h1.congr_fun fun μ => ?_)
      change k μ * _ = _
      simp only [hk, hF, Function.comp]
      split_ifs
      · exact conj_unitJack_mul x y μ
      · rw [zero_mul]
    · simp only [hF]
      split_ifs with h
      · have h3 : n < μ.colLen 0 := by
          by_contra! h4
          exact hμ ⟨⟨μ, h4, hpos μ h⟩, rfl⟩
        rw [kernelTerm, jack_eq_zero hD.out h3, zero_mul, zero_div]
      · rfl
  · refine (lp.hasSum_inner (𝕜 := ℂ) _ f).unique ((hasSum_evalVec hD.out y f).congr_fun
      fun μ => ?_)
    change inner ℂ (k μ) (f μ) = _
    simp only [hk]
    split_ifs with h
    · simp
    · rw [hf μ (not_le.1 h)]; simp

/-- In this case the subspace consists of the combinations of the `P_μ` with `|μ| ≤ N` and at most
`n` rows. -/
theorem lowDegree_eq_span {N : ℕ} (hpos : ∀ μ : YoungDiagram, μ.card ≤ N → 0 < pivot r D μ s) :
    (toFun : JackSpace r D s n → (Fin n → ℂ) → ℂ) '' (lowDegree r D s n N) =
      Submodule.span ℂ {g | ∃ μ : YoungDiagram, μ.card ≤ N ∧ μ.colLen 0 ≤ n ∧ g = jack D n μ} := by
  classical
  have hfin : {μ : Modes r D s n | μ.1.card ≤ N}.Finite :=
    (finite_card_le N).preimage Subtype.val_injective.injOn
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨f, hf, rfl⟩
    have h1 : toFun f = ∑ μ ∈ hfin.toFinset, (f μ / (Real.sqrt (pivot r D μ.1 s) : ℝ) : ℂ) •
        jack D n μ.1 := by
      ext x
      rw [Finset.sum_apply]
      refine (hasSum_evalVec hD.out x f).unique ?_
      have h2 := hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s := hfin.toFinset)
        (f := fun μ => f μ * unitJack r D s n x μ) fun μ hμ => by
          rw [hf μ (not_le.1 fun h => hμ (hfin.mem_toFinset.2 h)), zero_mul]
      convert h2 using 1
      refine sum_congr rfl fun μ _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, unitJack]; ring
    rw [h1]
    exact Submodule.sum_mem _ fun μ hμ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨μ.1, hfin.mem_toFinset.1 hμ, μ.2.1, rfl⟩)
  · set L : JackSpace r D s n →ₗ[ℂ] (Fin n → ℂ) → ℂ := (RKHS.coeCLM ℂ).toLinearMap
    have h0 : Submodule.span ℂ {g | ∃ μ : YoungDiagram, μ.card ≤ N ∧ μ.colLen 0 ≤ n ∧
        g = jack D n μ} ≤ (lowDegree r D s n N).map L := Submodule.span_le.2 ?_
    · exact h0
    rintro _ ⟨μ, h1, h2, rfl⟩
    set μ' : Modes r D s n := ⟨μ, h2, hpos μ h1⟩
    refine ⟨lp.single 2 μ' ((Real.sqrt (pivot r D μ s) : ℝ) : ℂ), fun ν hν => ?_, ?_⟩
    · rw [lp.coeFn_single, Pi.single_eq_of_ne]
      rintro rfl
      exact absurd h1 (not_le.2 hν)
    · ext x
      refine (hasSum_evalVec hD.out x _).unique ?_
      have h3 := hasSum_ite_eq μ' (jack D n μ x)
      refine h3.congr_fun fun ν => ?_
      rw [lp.coeFn_single]
      split_ifs with h
      · subst h
        have := sqrt_pivot_ne_zero μ'
        rw [Pi.single_eq_same, unitJack]
        field_simp
        rfl
      · rw [Pi.single_eq_of_ne h, zero_mul]

end Space

end GindikinRank
