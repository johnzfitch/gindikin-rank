# The Barnes--Gindikin Symbol at Fractional Rank: Continuation Without a Determinant Carrier, Positivity Without a Cone: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is `gindikin-rank.tex` at the top of this repository. `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Notation of Part II

The cell `(i, j)` of the paper, counted from 1, is `(i - 1, j - 1)` here. Its root is `ξ_{ij} = (i-1)D - (j-1)`, with `D = d/2`. `F_{λ,D}(x) = ∏ (x - ξ_c)`, `H_λ(D)` is the hook product, `π_λ(s) = F_{λ,D}(rD) F_{λ,D}(s)/(D^{|λ|} H_λ(D))`, `W_N(r,d) = {s : π_λ(s) ≥ 0 for |λ| ≤ N}`, `W_∞` is the intersection of the `W_N`, and `Λ_D` is the set of all roots. `area` is `ij` for a cell, and `rect (i, j)` is the rectangle with the corner `(i, j)`.

```lean
-- Cells.lean
def root (D : ℝ) (c : ℕ × ℕ) : ℝ := c.1 * D - c.2

def cellPoly (D : ℝ) (μ : YoungDiagram) (x : ℝ) : ℝ := ∏ c ∈ μ.cells, (x - root D c)

def arm (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ := μ.rowLen c.1 - (c.2 + 1)

def leg (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ := μ.colLen c.2 - (c.1 + 1)

noncomputable def hook (D : ℝ) (μ : YoungDiagram) : ℝ :=
  ∏ c ∈ μ.cells, ((arm μ c : ℝ) / D + leg μ c + 1)

noncomputable def pivot (r D : ℝ) (μ : YoungDiagram) (s : ℝ) : ℝ :=
  cellPoly D μ (r * D) * cellPoly D μ s / (D ^ μ.card * hook D μ)

def locus (r D : ℝ) (N : ℕ) : Set ℝ := {s | ∀ μ : YoungDiagram, μ.card ≤ N → 0 ≤ pivot r D μ s}

def locusInf (r D : ℝ) : Set ℝ := {s | ∀ μ : YoungDiagram, 0 ≤ pivot r D μ s}

def contentSet (D : ℝ) : Set ℝ := Set.range (root D)

def area (c : ℕ × ℕ) : ℕ := (c.1 + 1) * (c.2 + 1)

def rect (c : ℕ × ℕ) : YoungDiagram where
  cells := Finset.Iic c
  isLowerSet := by simpa using isLowerSet_Iic c

lemma locus_anti (r D : ℝ) : Antitone (locus r D)
```

## Definition 2.1, Barnes double zeta

`ζ_h(z, a) = ∑ (a+m+nh)^{-z}` for `Re a > 0`, `Re z > 2`, eq. (3), continued in `z`; `F_h(a) = ∂_z ζ_h(z, a)|_{z=0}`, eq. (4). In Lean `doubleZeta` is an explicit formula for the continuation to `Re z > -1`. `doubleZeta_hasSum` says that it is the sum for `Re z > 2`, and `doubleZeta_unique` that no other meromorphic function on `Re z > -1` has this property. `doubleZetaC` is the continuation to `ℂ`, with the same two properties. `doubleZetaS` is the continuation in `a`, for fixed `z`, to the slit plane `ℂ ∖ (-∞, 0]`; it is analytic in `a` there, equal to `ζ_h(z, a)` for `Re a > 0`, and unique. The definitions `Good`, `fn`, `zeta`, `logGamma` are in the namespace `Kernel`.

```lean
-- DoubleZeta.lean
noncomputable def doubleZeta (h : ℝ) (z a : ℂ) : ℂ := (kernelTwo h).zeta z a

theorem doubleZeta_hasSum (hh : 0 < h) (ha : 0 < a.re) (hz : 2 < z.re) :
    HasSum (fun p : ℕ × ℕ => (a + p.1 + p.2 * h) ^ (-z)) (doubleZeta h z a)

theorem doubleZeta_unique (hh : 0 < h) (ha : 0 < a.re) {f : ℂ → ℂ}
    (hf : MeromorphicOn f {z | -1 < z.re})
    (hs : ∀ z : ℂ, 2 < z.re →
      HasSum (fun p : ℕ × ℕ => (a + p.1 + p.2 * h) ^ (-z)) (f z)) (hz : -1 < z.re) :
    f =ᶠ[𝓝[≠] z] fun z => doubleZeta h z a

lemma hasDerivAt_doubleZeta (hh : 0 < h) (ha : 0 < a.re) :
    HasDerivAt (fun z => doubleZeta h z a) (barnesF h a) 0

noncomputable def barnesF (h : ℝ) (a : ℂ) : ℂ := deriv (fun z => doubleZeta h z a) 0

theorem differentiableOn_barnesF (hh : 0 < h) :
    DifferentiableOn ℂ (barnesF h) {a | 0 < a.re}
```

```lean
-- Laplace.lean
noncomputable def damp (κ : ℝ → ℂ) (a : ℂ) (t : ℝ) : ℂ := κ t * exp (-(a * t))
```

```lean
-- Kernel.lean
def Cont (f : ℂ → ℂ) : Prop := ∃ W : ℂ → ℂ, DifferentiableOn ℂ W {z | -1 < z.re} ∧
  ∀ z, -1 < z.re → z ≠ 1 → z ≠ 2 → W z = (z - 1) * (z - 2) * f z

structure Kernel where
  /-- The coefficient of `t⁻²`. -/
  c₂ : ℂ
  /-- The coefficient of `t⁻¹`. -/
  c₁ : ℂ
  /-- The constant coefficient. -/
  c₀ : ℂ
  /-- The remainder divided by `t`. -/
  κ : ℝ → ℂ

structure Good (c : ℝ) : Prop where
  cont : ContinuousOn K.κ (Ioi 0)
  bdd : ∃ M, ∀ t ∈ Ioi (0 : ℝ), ‖K.κ t‖ ≤ M * Real.exp (c * t)
  nonneg : 0 ≤ c

noncomputable def fn (t : ℝ) : ℂ := K.c₂ / t ^ 2 + K.c₁ / t + K.c₀ + t * K.κ t

noncomputable def zeta (z a : ℂ) : ℂ :=
  K.c₂ * (a ^ (2 - z) / ((z - 1) * (z - 2))) + K.c₁ * (a ^ (1 - z) / (z - 1)) + K.c₀ * a ^ (-z) +
    mellin (damp K.κ a) (z + 1) * (Gamma z)⁻¹

noncomputable def logGamma (a : ℂ) : ℂ :=
  K.c₂ * (a ^ 2 * (3 / 4 - log a / 2)) + K.c₁ * (a * log a - a) - K.c₀ * log a +
    mellin (damp K.κ a) 1
```

```lean
-- DoubleZeta.lean
noncomputable def remTwo (h t : ℝ) : ℝ :=
  h ^ 2 * geoW (h * t) + geoW t / h + (geoV t + h * geoV (h * t)) / 2 +
    h * (t * geoV t) * geoV (h * t)

noncomputable def kernelTwo (h : ℝ) : Kernel where
  c₂ := 1 / h
  c₁ := (1 + h) / (2 * h)
  c₀ := (h ^ 2 + 3 * h + 1) / (12 * h)
  κ t := remTwo h t
```

```lean
-- ZetaContinuation.lean
noncomputable def gammaRatio : ℕ → ℂ → ℂ
  | 0, z => 1 / ((z - 1) * (z - 2))
  | 1, z => 1 / (z - 1)
  | m + 2, z => (ascPochhammer ℂ m).eval z

noncomputable def kapN (h : ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  (genE h 0 t - ∑ m ∈ Finset.range N, coeffE h 0 m * (t : ℂ) ^ m) / (t : ℂ) ^ N

noncomputable def zetaN (h : ℝ) (N : ℕ) (z a : ℂ) : ℂ :=
  ∑ m ∈ Finset.range N, coeffE h 0 m * gammaRatio m z * a ^ (2 - m - z) +
    mellin (damp (kapN h N) a) (z + N - 2) * (Gamma z)⁻¹

noncomputable def doubleZetaC (h : ℝ) (z a : ℂ) : ℂ := zetaN h (⌈|z.re|⌉₊ + 3) z a

theorem doubleZetaC_eq (hh : 0 < h) (ha : 0 < a.re) (hz : -1 < z.re) :
    doubleZetaC h z a = doubleZeta h z a

theorem doubleZetaC_hasSum (hh : 0 < h) (ha : 0 < a.re) (hz : 2 < z.re) :
    HasSum (fun p : ℕ × ℕ => (a + p.1 + p.2 * h) ^ (-z)) (doubleZetaC h z a)

theorem doubleZetaC_differentiableAt (hh : 0 < h) (ha : 0 < a.re) (h1 : z ≠ 1) (h2 : z ≠ 2) :
    DifferentiableAt ℂ (fun z => doubleZetaC h z a) z

theorem doubleZetaC_meromorphic (hh : 0 < h) (ha : 0 < a.re) :
    MeromorphicOn (fun z => doubleZetaC h z a) univ

theorem doubleZetaC_unique (hh : 0 < h) (ha : 0 < a.re) {f : ℂ → ℂ} (hf : MeromorphicOn f univ)
    (hs : ∀ z : ℂ, 2 < z.re →
      HasSum (fun p : ℕ × ℕ => (a + p.1 + p.2 * h) ^ (-z)) (f z)) (z : ℂ) :
    f =ᶠ[𝓝[≠] z] fun z => doubleZetaC h z a

noncomputable def kapS (h : ℝ) (N : ℕ) (z w : ℂ) : ℂ :=
  (genE h 0 w - ∑ m ∈ Finset.range N, coeffE h 0 m * w ^ m) / w ^ N * w ^ (z + N - 3)

noncomputable def doubleZetaS (h : ℝ) (z a : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (⌈|z.re|⌉₊ + 3), coeffE h 0 m * gammaRatio m z * a ^ (2 - m - z) +
    slitInt (kapS h (⌈|z.re|⌉₊ + 3) z) a * (Gamma z)⁻¹

theorem doubleZetaS_eq (hh : 0 < h) (z : ℂ) (ha : 0 < a.re) :
    doubleZetaS h z a = doubleZetaC h z a

theorem doubleZetaS_differentiableAt (hh : 0 < h) (z : ℂ) (ha : a ∈ slitPlane) :
    DifferentiableAt ℂ (doubleZetaS h z) a

theorem doubleZetaS_unique (hh : 0 < h) (z : ℂ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f slitPlane)
    (hs : ∀ a : ℂ, 0 < a.re → f a = doubleZetaC h z a) : EqOn f (doubleZetaS h z) slitPlane
```

```lean
-- Elementary.lean
noncomputable def geo (t : ℝ) : ℝ := (1 - exp (-t))⁻¹

noncomputable def geoV (t : ℝ) : ℝ := (geo t - 1 / t - 1 / 2) / t

noncomputable def geoW (t : ℝ) : ℝ := (geoV t - 1 / 12) / t
```

## Definition 2.2, the Barnes--Gindikin symbol

`B_h(a) = exp F_h(a)`, eq. (7), with its meromorphic continuation; the cone exponent `A_h(r) = r/2 + h r(r-1)/2`, eq. (8); the symbol `𝒢_h(r,s) = (2π)^{A_h(r)} B_h(s+h-rh)/B_h(s+h)`, eq. (9); its logarithm, eq. (10); the regularized interval, eq. (6). `barnesE` is the entire function `1/B_h`.

```lean
-- BarnesFactor.lean
def OffLattice (h : ℝ) (a : ℂ) : Prop := ∀ m n : ℕ, a ≠ -(m + n * h)

noncomputable def barnesEN (h : ℝ) (N : ℕ) (a : ℂ) : ℂ :=
  exp (-barnesF h (a + N * h)) *
    ∏ k ∈ Finset.range N, (Real.sqrt (2 * Real.pi) : ℂ) * (Gamma (a + k * h))⁻¹

noncomputable def barnesE (h : ℝ) (a : ℂ) : ℂ := barnesEN h (⌊|a.re| / h⌋₊ + 1) a

noncomputable def barnesB (h : ℝ) (a : ℂ) : ℂ := (barnesE h a)⁻¹

theorem barnesB_eq_exp (hh : 0 < h) (ha : 0 < a.re) : barnesB h a = exp (barnesF h a)

theorem meromorphic_barnesB (hh : 0 < h) (a : ℂ) : MeromorphicAt (barnesB h) a

theorem barnesB_unique (hh : 0 < h) {f : ℂ → ℂ} (hf : ∀ a, MeromorphicAt f a)
    (h1 : ∀ a : ℂ, 0 < a.re → f a = exp (barnesF h a)) (a : ℂ) : f =ᶠ[𝓝[≠] a] barnesB h

theorem barnesB_ne_zero (hh : 0 < h) (ha : OffLattice h a) : barnesB h a ≠ 0
```

```lean
-- Symbol.lean
noncomputable def coneExp (h : ℝ) (r : ℂ) : ℂ := r / 2 + h * r * (r - 1) / 2

noncomputable def symbol (h : ℝ) (r s : ℂ) : ℂ :=
  (2 * Real.pi : ℂ) ^ coneExp h r * (barnesB h (s + h - r * h) / barnesB h (s + h))

theorem symbol_eq_exp (hh : 0 < h) (h1 : 0 < (s + h - r * h).re) (h2 : 0 < (s + h).re) :
    symbol h r s = exp (barnesF h (s + h - r * h) - barnesF h (s + h) +
      coneExp h r * Real.log (2 * Real.pi))

noncomputable def regInterval (h : ℝ) (r s : ℂ) : ℂ :=
  barnesF h (s + h - r * h) - barnesF h (s + h) + r / 2 * Real.log (2 * Real.pi)

theorem symbol_meromorphic (hh : 0 < h) : ∃ P Q : ℂ × ℂ → ℂ, Differentiable ℂ P ∧
    Differentiable ℂ Q ∧ Dense {p | Q p ≠ 0} ∧ ∀ r s, symbol h r s = P (r, s) / Q (r, s)

theorem symbol_meromorphic_snd (hh : 0 < h) (r s : ℂ) : MeromorphicAt (symbol h r) s
```

## Theorem 3.1, integer specialization

`𝒢_h(N,s) = (2π)^{hN(N-1)/2} ∏_{j<N} Γ(s-jh)`, eq. (11), and `𝒢_h(0,s) = 1`; the regularized interval at `r = N` is `∑_{j<N} log Γ(s-jh)`, eqs. (12) to (14). `hurwitz` is `ζ_H(z, a)`, the sum `∑ (a+m)^{-z}` for `Re z > 2`, and `lerch` is `∂_z ζ_H(z,a)|_{z=0}`. `lerch_formula` is the Lerch formula, eq. (5). `IsLogGamma` describes the branch of `log Γ` on `Re a > 0` that is real for real `a`.

```lean
-- Symbol.lean
theorem symbol_nat (hh : 0 < h) (N : ℕ) (h1 : OffLattice h (s + h - N * h)) :
    symbol h N s =
      (2 * Real.pi : ℂ) ^ (h * N * (N - 1) / 2 : ℂ) * ∏ j ∈ range N, Gamma (s - j * h)

theorem symbol_nat_meromorphic (hh : 0 < h) (N : ℕ) :
    symbol h N =ᶠ[codiscrete ℂ] fun s =>
      (2 * Real.pi : ℂ) ^ (h * N * (N - 1) / 2 : ℂ) * ∏ j ∈ range N, Gamma (s - j * h)

theorem symbol_zero (hh : 0 < h) (h1 : OffLattice h (s + h)) : symbol h 0 s = 1

theorem regInterval_nat (hh : 0 < h) (N : ℕ) {x : ℝ} (hx : 0 < x + h - N * h) :
    regInterval h N x = ∑ j ∈ range N, (Real.log (Real.Gamma (x - j * h)) : ℂ)

theorem regInterval_nat_complex (hh : 0 < h) {L : ℂ → ℂ} (hL : IsLogGamma L) (N : ℕ)
    (hs : 0 < s.re + h - N * h) :
    regInterval h N s = ∑ j ∈ range N, L (s - j * h)
```

```lean
-- DoubleZeta.lean
theorem doubleZeta_sub_h (hh : 0 < h) (ha : 0 < a.re) (hz : -1 < z.re) (h1 : z ≠ 1)
    (h2 : z ≠ 2) : doubleZeta h z a - doubleZeta h z (a + h) = hurwitz z a

theorem doubleZeta_sub_nat_mul_h (hh : 0 < h) (ha : 0 < a.re) (hz : -1 < z.re) (h1 : z ≠ 1)
    (h2 : z ≠ 2) (N : ℕ) : doubleZeta h z a - doubleZeta h z (a + N * h) =
      ∑ k ∈ Finset.range N, hurwitz z (a + k * h)

theorem barnesF_sub_h (hh : 0 < h) (ha : 0 < a.re) :
    barnesF h a - barnesF h (a + h) = lerch a

theorem barnesF_sub_nat_mul_h (hh : 0 < h) (ha : 0 < a.re) {L : ℂ → ℂ} (hL : IsLogGamma L)
    (N : ℕ) : barnesF h a - barnesF h (a + N * h) =
      ∑ k ∈ Finset.range N, (L (a + k * h) - Real.log (2 * Real.pi) / 2)
```

```lean
-- Lerch.lean
noncomputable def kernelOne : Kernel where
  c₂ := 0
  c₁ := 1
  c₀ := 1 / 2
  κ t := geoV t

noncomputable def hurwitz (z a : ℂ) : ℂ := kernelOne.zeta z a

theorem hurwitz_hasSum (ha : 0 < a.re) (hz : 2 < z.re) :
    HasSum (fun m : ℕ => (a + m) ^ (-z)) (hurwitz z a)

theorem hurwitz_zero (a : ℂ) : hurwitz 0 a = 1 / 2 - a

noncomputable def lerch (a : ℂ) : ℂ := kernelOne.logGamma a

theorem hasDerivAt_hurwitz (ha : 0 < a.re) : HasDerivAt (fun z => hurwitz z a) (lerch a) 0

noncomputable def lerchTail (x : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), geoV t * Real.exp (-(x * t))

noncomputable def lerchReal (x : ℝ) : ℝ :=
  x * Real.log x - x - Real.log x / 2 + lerchTail x

theorem lerch_formula_real {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => hurwitz z x)
      ((Real.log (Real.Gamma x) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) 0

theorem exp_lerch (ha : 0 < a.re) :
    exp (lerch a) = Gamma a / (Real.sqrt (2 * Real.pi) : ℂ)

structure IsLogGamma (L : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ L {a | 0 < a.re}
  ofReal : ∀ x : ℝ, 0 < x → L x = Real.log (Real.Gamma x)

theorem isLogGamma_lerch : IsLogGamma fun a => lerch a + Real.log (2 * Real.pi) / 2 where
  differentiableOn

theorem IsLogGamma.exp_eq {L : ℂ → ℂ} (hL : IsLogGamma L) (ha : 0 < a.re) :
    exp (L a) = Gamma a

theorem lerch_formula {L : ℂ → ℂ} (hL : IsLogGamma L) (ha : 0 < a.re) :
    HasDerivAt (fun z => hurwitz z a) (L a - Real.log (2 * Real.pi) / 2) 0
```

## Theorem 4.1, rank cocycle

`𝒢_h(r+q,s) = (2π)^{hrq} 𝒢_h(r,s) 𝒢_h(q,s-rh)`, eq. (15), and `𝒢_h(-r,s) 𝒢_h(r,s+rh) = (2π)^{hr²}`, eq. (16).

```lean
-- Symbol.lean
theorem symbol_cocycle (hh : 0 < h) (h1 : OffLattice h (s + h - r * h)) :
    symbol h (r + q) s =
      (2 * Real.pi : ℂ) ^ (h * r * q) * symbol h r s * symbol h q (s - r * h)

theorem symbol_reflection (hh : 0 < h) (h1 : OffLattice h (s + h))
    (h2 : OffLattice h (s + h + r * h)) :
    symbol h (-r) s * symbol h r (s + r * h) = (2 * Real.pi : ℂ) ^ (h * r ^ 2)

theorem coneExp_add (h : ℝ) (r q : ℂ) :
    coneExp h (r + q) = coneExp h r + coneExp h q + h * r * q
```

## Theorem 4.2, rank and spectral shifts

`𝒢_h(r,s+1)/𝒢_h(r,s) = R_{r,h}(s) = h^r Γ(s/h+1)/Γ(s/h+1-r)`, eq. (19); `𝒢_h(r+1,s)/𝒢_h(r,s) = (2π)^{hr} Γ(s-rh)`, eq. (20); `R_{r+1,h}(s)/R_{r,h}(s) = s - rh`.

```lean
-- ShiftQuotient.lean
noncomputable def shiftQ (h : ℝ) (r s : ℂ) : ℂ :=
  (h : ℂ) ^ r * Complex.Gamma (s / h + 1) / Complex.Gamma (s / h + 1 - r)
```

```lean
-- Symbol.lean
theorem symbol_spectral_shift (hh : 0 < h) (h1 : OffLattice h (s + h - r * h))
    (h2 : OffLattice h (s + h)) : symbol h r (s + 1) / symbol h r s = shiftQ h r s

theorem symbol_spectral_shift_meromorphic (hh : 0 < h) (r : ℂ) :
    (fun s => symbol h r (s + 1)) =ᶠ[codiscrete ℂ] fun s => shiftQ h r s * symbol h r s

theorem symbol_rank_shift (hh : 0 < h) (h1 : OffLattice h (s - r * h)) (h2 : OffLattice h (s + h)) :
    symbol h (r + 1) s / symbol h r s = (2 * Real.pi : ℂ) ^ (h * r) * Gamma (s - r * h)

theorem shiftQ_compat (hh : 0 < h) (h1 : ∀ m : ℕ, s / h + 1 ≠ -m)
    (h2 : ∀ m : ℕ, s / h - r ≠ -m) : shiftQ h (r + 1) s / shiftQ h r s = s - r * h
```

```lean
-- DoubleZeta.lean
theorem doubleZeta_sub_one (hh : 0 < h) (ha : 0 < a.re) (hz : -1 < z.re) (h1 : z ≠ 1)
    (h2 : z ≠ 2) :
    doubleZeta h z a - doubleZeta h z (a + 1) = (h : ℂ) ^ (-z) * hurwitz z (a / h)

theorem barnesF_sub_one (hh : 0 < h) (ha : 0 < a.re) :
    barnesF h a - barnesF h (a + 1) = lerch (a / h) + (a / h - 1 / 2) * Real.log h
```

## Theorem 4.3, duality h ↦ 1/h

`Q_h(a) = ζ_h(0,a)`; `F_h(a) = F_{1/h}(a/h) - log h · Q_h(a)`, eq. (23); and the formula (24) for `𝒢_h` in terms of `𝒢_{1/h}`. The last three theorems are eqs. (14), (22), (23) in exponential form, for all complex `a`.

```lean
-- DoubleZeta.lean
noncomputable def barnesQ (h : ℝ) (a : ℂ) : ℂ :=
  a ^ 2 / (2 * h) - (1 + h) * a / (2 * h) + (h ^ 2 + 3 * h + 1) / (12 * h)

theorem doubleZeta_zero (h : ℝ) (a : ℂ) : doubleZeta h 0 a = barnesQ h a

theorem doubleZeta_inv (hh : 0 < h) (ha : 0 < a.re) (hz : -1 < z.re) (h1 : z ≠ 1) (h2 : z ≠ 2) :
    doubleZeta h z a = (h : ℂ) ^ (-z) * doubleZeta h⁻¹ z (a / h)

theorem barnesF_duality (hh : 0 < h) (ha : 0 < a.re) :
    barnesF h a = barnesF h⁻¹ (a / h) - Real.log h * barnesQ h a
```

```lean
-- Symbol.lean
theorem symbol_duality (hh : 0 < h) (r s : ℂ) :
    symbol h r s = (2 * Real.pi : ℂ) ^ ((1 - h) * r : ℂ) *
      (h : ℂ) ^ (r * s + r * (h - 1) / 2 - h * r ^ 2 / 2 : ℂ) *
      symbol h⁻¹ (h * r) (s / h + 1 - 1 / h)
```

```lean
-- BarnesFactor.lean
theorem barnesE_step_h (hh : 0 < h) (a : ℂ) :
    barnesE h a = (Real.sqrt (2 * Real.pi) : ℂ) * (Gamma a)⁻¹ * barnesE h (a + h)

theorem barnesE_step_one (hh : 0 < h) (a : ℂ) :
    barnesE h a = (Real.sqrt (2 * Real.pi) : ℂ) * (Gamma (a / h))⁻¹ * (h : ℂ) ^ (1 / 2 - a / h) *
      barnesE h (a + 1)

theorem barnesE_duality (hh : 0 < h) (a : ℂ) :
    barnesE h a = (h : ℂ) ^ barnesQ h a * barnesE h⁻¹ (a / h)
```

## Remark 4.1

A profile of period `1/q` at the step `h = p/q` is carried to a profile of period `1/p` at the step `1/h`, and the deformations correspond under eq. (24).

```lean
-- Remarks.lean
def dualProfile (h : ℝ) (ψ : ℂ → ℂ) (u : ℂ) : ℂ := ψ (h * u - h + 1)

theorem cob_duality {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {ψ : ℂ → ℂ}
    (hψ : ∀ s, ψ (s + 1 / q) = ψ s) :
    (∀ u, dualProfile ((p : ℝ) / q) ψ (u + 1 / p) = dualProfile ((p : ℝ) / q) ψ u) ∧
      ∀ r s, cob ((p : ℝ) / q) ψ r s = cob ((p : ℝ) / q)⁻¹ (dualProfile ((p : ℝ) / q) ψ)
        (r * ((p : ℝ) / q : ℝ)) (s / ((p : ℝ) / q : ℝ) + 1 - 1 / ((p : ℝ) / q : ℝ))
```

## Theorem 5.1, termination of the shift quotient

`R_{r,h}` is a rational function of `s` if and only if `r ∈ ℤ`, and a polynomial if and only if `r ∈ ℤ_{≥0}`; the explicit products (25); for `r ∉ ℤ` infinitely many zeros and poles.

```lean
-- ShiftQuotient.lean
def IsRational (f : ℂ → ℂ) : Prop :=
  ∃ p q : ℂ[X], q ≠ 0 ∧ f =ᶠ[codiscrete ℂ] fun s => p.eval s / q.eval s

def IsPolynomial (f : ℂ → ℂ) : Prop := ∃ p : ℂ[X], f =ᶠ[codiscrete ℂ] fun s => p.eval s

theorem shiftQ_rational_iff (hh : 0 < h) : IsRational (shiftQ h r) ↔ ∃ n : ℤ, r = n

theorem shiftQ_polynomial_iff (hh : 0 < h) : IsPolynomial (shiftQ h r) ↔ ∃ N : ℕ, r = N

theorem shiftQ_nat (hh : 0 < h) (N : ℕ) (hs : ∀ m : ℕ, s ≠ -((m + 1) * h)) :
    shiftQ h N s = ∏ j ∈ range N, (s - j * h)

theorem shiftQ_neg_nat (hh : 0 < h) (N : ℕ) (hs : ∀ m : ℕ, s ≠ -((m + 1) * h)) :
    shiftQ h (-N) s = 1 / ∏ k ∈ range N, (s + (k + 1) * h)

theorem shiftQ_nat_eq (hh : 0 < h) (N : ℕ) :
    shiftQ h N =ᶠ[codiscrete ℂ] fun s => (shiftPoly h N).eval s

theorem shiftQ_neg_nat_eq (hh : 0 < h) (N : ℕ) :
    shiftQ h (-N) =ᶠ[codiscrete ℂ] fun s => 1 / ∏ k ∈ range N, (s + (k + 1) * h)

theorem shiftQ_infinite (hh : 0 < h) (hr : ∀ n : ℤ, r ≠ n) :
    {z | meromorphicOrderAt (shiftQ h r) z < 0}.Infinite ∧
      {z | 0 < meromorphicOrderAt (shiftQ h r) z}.Infinite
```

## Eq. (26), the b-functions of the determinants of rank 1, 2 and 3

The `b`-function of the determinant of a simple Euclidean Jordan algebra of rank `N` and multiplicity `d` is `∏_{j<N} (s+1+jd/2)`. The paper cites this. It is proved here for rank 1, for rank 2 and every `d ≥ 1` (`spinDet`), for `J₃(ℂ)` (`hermPoly`, and `detPoly` for the generic `3 × 3` matrix) and for the Albert algebra (`albertPoly`, the determinant `x₀x₁x₂ - ∑ x_i n(a_i) + t((a₀a₁)a₂)` over the split octonions of Proposition 6.4), with the value `(s+1)(s+5)(s+9)` that the paper quotes from Kimura. The case `J₃(ℍ)` is under Proposition 6.4. `quadraticForm_bFunction` is the statement for all nondegenerate quadratic forms in `m ≠ 2` variables, with the value `(s+1)(s+m/2)`. It follows from `IsWeightedQuadric.bFunction_eq`, the case of forms with the derivatives `∂_k q = w_k x_{k*}`, `w_k² = c`, which contains the sums of squares. The polynomial `detBPoly h N` is defined under Proposition 6.1, and `bFunction` under Corollary 6.2.

```lean
-- QuadricRoots.lean
structure IsWeightedQuadric {κ : Type*} [Fintype κ] (q : MvPolynomial κ ℂ) (τ : κ → κ)
    (w : κ → ℂ) (c : ℂ) : Prop where
  pderiv_eq : ∀ k, MvPolynomial.pderiv k q = MvPolynomial.C (w k) * MvPolynomial.X (τ k)
  invol : ∀ k, τ (τ k) = k
  symm : ∀ k, w (τ k) = w k
  sq : ∀ k, w k ^ 2 = c
  euler : ∑ k, MvPolynomial.X k * MvPolynomial.pderiv k q = 2 * q

theorem IsWeightedQuadric.bFunction_eq {κ : Type*} [Fintype κ] [Nonempty κ] {q : MvPolynomial κ ℂ}
    {τ : κ → κ} {w : κ → ℂ} {c : ℂ} (hq : IsWeightedQuadric q τ w c) (hc : c ≠ 0)
    (hm : Fintype.card κ ≠ 2) : bernsteinIdeal q =
      Ideal.span {(X + 1) * (X + C (Fintype.card κ / 2 : ℂ))} ∧
      bFunction q = (X + 1) * (X + C (Fintype.card κ / 2 : ℂ))

noncomputable def spinDet (d : ℕ) : MvPolynomial (Fin (d + 2)) ℂ :=
  MvPolynomial.X 0 ^ 2 - ∑ i : Fin (d + 1), MvPolynomial.X i.succ ^ 2

theorem spinDet_bFunction {d : ℕ} (hd : 1 ≤ d) :
    bFunction (spinDet d) = (X + 1) * (X + C (1 + d / 2 : ℂ)) ∧
      bFunction (spinDet d) = detBPoly (d / 2) 2
```

```lean
-- QuadraticForms.lean
theorem quadraticForm_bFunction {ι : Type*} [Fintype ι] [Nonempty ι]
    {Q : QuadraticForm ℂ (ι → ℂ)} (hQ : (QuadraticMap.associated (R := ℂ) Q).SeparatingLeft)
    {q : MvPolynomial ι ℂ} (hq : ∀ x, MvPolynomial.eval x q = Q x) (hm : Fintype.card ι ≠ 2) :
    bernsteinIdeal q = Ideal.span {(X + 1) * (X + C (Fintype.card ι / 2 : ℂ))} ∧
      bFunction q = (X + 1) * (X + C (Fintype.card ι / 2 : ℂ))

theorem variable_bFunction {ι : Type*} (i : ι) :
    bFunction (MvPolynomial.X i : MvPolynomial ι ℂ) = X + 1 ∧
      ∀ h : ℝ, bFunction (MvPolynomial.X i : MvPolynomial ι ℂ) = detBPoly h 1
```

```lean
-- HermitianCubic.lean
noncomputable def detPoly : MvPolynomial (Fin 3 × Fin 3) ℂ :=
  (Matrix.of fun i j => MvPolynomial.X (i, j) : Matrix (Fin 3) (Fin 3) _).det

theorem detPoly_bFunction : bernsteinIdeal detPoly = Ideal.span {(X + 1) * (X + 2) * (X + 3)} ∧
    bFunction detPoly = (X + 1) * (X + 2) * (X + 3)

noncomputable def hermMatrix {R : Type*} [CommRing R] [Algebra ℂ R] (x u v : Fin 3 → R) :
    Matrix (Fin 3) (Fin 3) R :=
  !![x 0, u 2 + Complex.I • v 2, u 1 - Complex.I • v 1;
    u 2 - Complex.I • v 2, x 1, u 0 + Complex.I • v 0;
    u 1 + Complex.I • v 1, u 0 - Complex.I • v 0, x 2]

noncomputable def hermPoly : MvPolynomial (Fin 3 ⊕ Fin 3 ⊕ Fin 3) ℂ :=
  (hermMatrix (fun i => MvPolynomial.X (.inl i)) (fun i => MvPolynomial.X (.inr (.inl i)))
    fun i => MvPolynomial.X (.inr (.inr i))).det

lemma hermMatrix_isHermitian (x u v : Fin 3 → ℝ) :
    (hermMatrix (fun i => (x i : ℂ)) (fun i => (u i : ℂ)) fun i => (v i : ℂ)).IsHermitian

theorem hermPoly_bFunction : bFunction hermPoly = (X + 1) * (X + 2) * (X + 3) ∧
    bFunction hermPoly = detBPoly 1 3
```

```lean
-- AlbertTerms.lean
def octNorm (x : Quat R × Quat R) : R := x.1.det - x.2.det

def octTrace (x : Quat R × Quat R) : R := x.1.trace

def octConj (x : Quat R × Quat R) : Quat R × Quat R := (x.1.adjugate, -x.2)

theorem octMul_conj (x : Quat R × Quat R) : octMul x (octConj x) = (octNorm x • 1, 0) ∧
    x + octConj x = (octTrace x • 1, 0)

def albertCubic (x : Fin 3 → R) (a : Fin 3 → Quat R × Quat R) : R :=
  x 0 * x 1 * x 2 - ∑ i, x i * octNorm (a i) + octTrace (octMul (octMul (a 0) (a 1)) (a 2))

abbrev AlbertIdx := Fin 3 ⊕ Fin 3 × Fin 2 × Fin 2 × Fin 2

def octOf {R : Type*} (f : Fin 2 × Fin 2 × Fin 2 → R) : Quat R × Quat R :=
  (Matrix.of fun j k => f (0, j, k), Matrix.of fun j k => f (1, j, k))

noncomputable def albertPoly : MvPolynomial AlbertIdx ℂ :=
  albertCubic (fun i => MvPolynomial.X (.inl i))
    fun i => octOf fun p => MvPolynomial.X (.inr (i, p))

theorem albertPoly_isDualCubic :
    IsDualCubic albertPoly (derivTerms albertCode albertTerms) 5
```

```lean
-- AlbertCubic.lean
theorem albertPoly_bFunction :
    bernsteinIdeal albertPoly = Ideal.span {(X + 1) * (X + 5) * (X + 9)} ∧
      bFunction albertPoly = (X + 1) * (X + 5) * (X + 9)

theorem albertPoly_compat : bFunction albertPoly = detBPoly 4 3 ∧
    (fun u => (bFunction albertPoly).eval u) =ᶠ[Filter.codiscrete ℂ]
      fun u => (-1) ^ 3 * shiftQ 4 3 (-1 * u + -1)
```

## Proposition 6.1, polynomial Bernstein quotients

If `b(u) = c R_{r,h}(au+β)` with a nonzero polynomial `b` and `a, c ≠ 0`, eq. (28), then `r = N ∈ ℤ_{≥0}` and `deg b = N`. For `b(s) = ∏_{j<N} (s+1+jh)`, eq. (26), one has `b(s) = (-1)^N R_{N,h}(-s-1)`, eq. (27), so that the condition holds for every `N`.

```lean
-- ShiftQuotient.lean
theorem bernstein_quotient (hh : 0 < h) {b : ℂ[X]} {a c β : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
    (H : (fun u => b.eval u) =ᶠ[codiscrete ℂ] fun u => c * shiftQ h r (a * u + β)) :
    ∃ N : ℕ, r = N ∧ b.natDegree = N

noncomputable def detBPoly (h : ℝ) (N : ℕ) : ℂ[X] := ∏ j ∈ range N, (X + C (1 + (j : ℂ) * h))

theorem detBPoly_eq (hh : 0 < h) (N : ℕ) :
    (fun s => (detBPoly h N).eval s) =ᶠ[codiscrete ℂ]
      fun s => (-1) ^ N * shiftQ h N (-1 * s + -1)

theorem detBPoly_eval_three (s : ℂ) :
    (detBPoly 4 3).eval s = (s + 1) * (s + 5) * (s + 9) ∧
      (detBPoly 3 3).eval s = (s + 1) * (s + 4) * (s + 7)
```

## Corollary 6.2

If the Bernstein--Sato polynomial `b_f` of a polynomial `f` is compatible with the shift quotient in the sense of eq. (28) for some `r`, then `r` is a nonnegative integer and `deg b_f = r`. The definition of `b_f`: the monic generator of the ideal of all `b(σ)` with `P(x,∂,σ) f^{σ+1} = b(σ) f^σ` for some operator `P`.

```lean
-- Bernstein.lean
abbrev PolyS (ι : Type*) := MvPolynomial ι ℂ[X]

abbrev FracS (ι : Type*) := FractionRing (PolyS ι)

noncomputable def dFrac (i : ι) : Derivation ℂ[X] (FracS ι) (FracS ι) :=
  extD (MvPolynomial.pderiv i)

noncomputable def nabla (f : MvPolynomial ι ℂ) (i : ι) : Module.End ℂ[X] (FracS ι) :=
  (dFrac i).toLinearMap +
    LinearMap.mulLeft ℂ[X] (algebraMap ℂ[X] (FracS ι) X * (dFrac i (toFrac f) / toFrac f))

noncomputable def diffOps (f : MvPolynomial ι ℂ) : Subalgebra ℂ[X] (Module.End ℂ[X] (FracS ι)) :=
  Algebra.adjoin ℂ[X]
    (Set.range (fun i => LinearMap.mulLeft ℂ[X]
      (algebraMap (PolyS ι) (FracS ι) (MvPolynomial.X i))) ∪ Set.range (nabla f))

def IsBernstein (f : MvPolynomial ι ℂ) (b : ℂ[X]) : Prop :=
  ∃ P ∈ diffOps f, P (toFrac f) = algebraMap ℂ[X] (FracS ι) b

noncomputable def bernsteinIdeal (f : MvPolynomial ι ℂ) : Ideal ℂ[X] where
  carrier := {b | IsBernstein f b}
  add_mem' := by
    rintro a b ⟨P, hP, h1⟩ ⟨Q, hQ, h2⟩
    exact ⟨P + Q, add_mem hP hQ, by rw [LinearMap.add_apply, h1, h2, map_add]⟩
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  smul_mem' := by
    rintro c b ⟨P, hP, h1⟩
    exact ⟨c • P, Subalgebra.smul_mem _ hP c, by
      rw [LinearMap.smul_apply, h1, Algebra.smul_def, smul_eq_mul, map_mul]⟩

noncomputable def monicGenerator (I : Ideal ℂ[X]) : ℂ[X] :=
  normalize (Submodule.IsPrincipal.generator I)

noncomputable def bFunction (f : MvPolynomial ι ℂ) : ℂ[X] := monicGenerator (bernsteinIdeal f)

theorem carrier_rank {h : ℝ} (hh : 0 < h) (f : MvPolynomial ι ℂ) {r a c β : ℂ} (ha : a ≠ 0)
    (hc : c ≠ 0) (H : (fun u => (bFunction f).eval u) =ᶠ[Filter.codiscrete ℂ]
      fun u => c * shiftQ h r (a * u + β)) : ∃ N : ℕ, r = N ∧ (bFunction f).natDegree = N

noncomputable def dualHom (d : Derivation R A A) : A →+* TrivSqZeroExt K K where
  toFun a := .inl (algebraMap A K a) + .inr (algebraMap A K (d a))
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by
    ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [mul_comm]

-- assumes [IsDomain A]
noncomputable def dualLift (d : Derivation R A A) : K →+* TrivSqZeroExt K K :=
  IsLocalization.lift (M := nonZeroDivisors A) (dualHom_isUnit d)

-- assumes [IsDomain A]
noncomputable def extD (d : Derivation R A A) : Derivation R K K :=
  Derivation.mk'
    { toFun := fun x => (dualLift d x).snd
      map_add' := fun x y => by simp
      map_smul' := fun r x => by
        rw [Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, dualLift_fst, dualLift_fst,
          IsScalarTower.algebraMap_apply R A K, dualLift_algebraMap]
        simp [dualHom, Algebra.smul_def, IsScalarTower.algebraMap_apply R A K] }
    fun x y => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_mul, TrivSqZeroExt.snd_mul, dualLift_fst, dualLift_fst]
      simp [mul_comm]

noncomputable def toFrac (f : MvPolynomial ι ℂ) : FracS ι :=
  algebraMap (PolyS ι) (FracS ι) (MvPolynomial.map C f)

noncomputable def fracMap (hφ : Function.Injective φ) : FracS κ →ₐ[ℂ[X]] FracS ι :=
  IsFractionRing.liftAlgHom (comp_injective hφ)
```

## Lemma 6.3, irrelevant variables

A polynomial in `x` has the same Bernstein ideal and the same `b`-function when it is read as a polynomial in `(x, y)`.

```lean
-- IrrelevantVariables.lean
theorem bernsteinIdeal_irrelevant {m n : Type*} (g : MvPolynomial m ℂ) :
    bernsteinIdeal (MvPolynomial.rename (Sum.inl : m → m ⊕ n) g) = bernsteinIdeal g

theorem bFunction_irrelevant {m n : Type*} (g : MvPolynomial m ℂ) :
    bFunction (MvPolynomial.rename (Sum.inl : m → m ⊕ n) g) = bFunction g
```

## Proposition 6.4, the sextonionic cubic

`f = g ∘ π` for the determinantal cubics of `J₃(𝕊)` and `J₃(ℍ)` over `ℂ`, and `b_f(σ) = b_g(σ) = (σ+1)(σ+3)(σ+5)`, eq. (29). It is not `(σ+1)(σ+4)(σ+7)`. The paper takes `b_g` from the literature. Here `(σ+1)(σ+3)(σ+5)` is in the Bernstein ideal because `g` is its own dual (`IsDualCubic`), and `-1`, `-5`, `-3` are roots of every element of the ideal by `eval_neg_one` and the two theorems `eval_neg`. Remark 6.1: the radical of the polarized form of `f` is `A₃(ℍ^⊥)`, of dimension 21 - 15 = 6.

```lean
-- SextonionCubic.lean
abbrev Quat (R : Type*) := Matrix (Fin 2) (Fin 2) R

def octMul (x y : Quat R × Quat R) : Quat R × Quat R :=
  (x.1 * y.1 + y.2.adjugate * x.2, y.2 * x.1 + x.2 * y.1.adjugate)

theorem octNorm_mul (x y : Quat R × Quat R) :
    (octMul x y).1.det - (octMul x y).2.det =
      (x.1.det - x.2.det) * (y.1.det - y.2.det)

abbrev Sext (R : Type*) := Quat R × (Fin 2 → R)

def sextMul (x y : Sext R) : Sext R := (x.1 * y.1, y.2 ᵥ* x.1 + x.2 ᵥ* y.1.adjugate)

def sextNorm (x : Sext R) : R := x.1.det

def sextToOct (x : Sext R) : Quat R × Quat R := (x.1, Matrix.of ![x.2, 0])

theorem sextToOct_mul (x y : Sext R) :
    sextToOct (sextMul x y) = octMul (sextToOct x) (sextToOct y)

theorem sextNorm_mul (x y : Sext R) : sextNorm (sextMul x y) = sextNorm x * sextNorm y

theorem sext_perp (x : Sext R) :
    (∀ a : Quat R, sextNorm (x + (a, 0)) - sextNorm x - sextNorm (a, 0) = 0) ↔ x.1 = 0

theorem sext_radical (u v : Fin 2 → R) : sextMul (0, u) (0, v) = 0

def quatCubic (x : Fin 3 → R) (a : Fin 3 → Quat R) : R :=
  x 0 * x 1 * x 2 - ∑ i, x i * (a i).det + (a 0 * a 1 * a 2).trace

def sextCubic (x : Fin 3 → R) (a : Fin 3 → Sext R) : R :=
  x 0 * x 1 * x 2 - ∑ i, x i * sextNorm (a i) + sextTrace (sextMul (sextMul (a 0) (a 1)) (a 2))

noncomputable def quatPoly : MvPolynomial QuatIdx ℂ :=
  quatCubic (fun i => MvPolynomial.X (.inl i))
    fun i => Matrix.of fun j k => MvPolynomial.X (.inr (i, j, k))

noncomputable def sextPoly : MvPolynomial SextIdx ℂ :=
  sextCubic (fun i => MvPolynomial.X (.inl (.inl i)))
    fun i => (Matrix.of fun j k => MvPolynomial.X (.inl (.inr (i, j, k))),
      fun j => MvPolynomial.X (.inr (i, j)))

theorem card_idx : Fintype.card QuatIdx = 15 ∧ Fintype.card SextIdx = 21

theorem sextCubic_eq (x : Fin 3 → R) (a : Fin 3 → Sext R) :
    sextCubic x a = quatCubic x fun i => (a i).1

theorem sextPoly_eval (x : SextIdx → ℂ) :
    MvPolynomial.eval x sextPoly = MvPolynomial.eval (sextQuot x) quatPoly

theorem sextPoly_bFunction : bFunction sextPoly = bFunction quatPoly

def polarCubic {M : Type*} [AddCommGroup M] (N : M → R) (u v w : M) : R :=
  N (u + v + w) - N (u + v) - N (u + w) - N (v + w) + N u + N v + N w

theorem sextCubic_radical (x : Fin 3 → R) (a : Fin 3 → Sext R) :
    (∀ v w : (Fin 3 → R) × (Fin 3 → Sext R),
      polarCubic (fun p => sextCubic p.1 p.2) (x, a) v w = 0) ↔
        x = 0 ∧ ∀ i, (a i).1 = 0

abbrev QuatIdx := Fin 3 ⊕ Fin 3 × Fin 2 × Fin 2

abbrev SextIdx := QuatIdx ⊕ Fin 3 × Fin 2

def sextQuot : (SextIdx → ℂ) →ₗ[ℂ] (QuatIdx → ℂ) := LinearMap.funLeft ℂ ℂ Sum.inl

def sextTrace (x : Sext R) : R := x.1.trace
```

```lean
-- LinearQuotient.lean
theorem bernsteinIdeal_comp_surjective {ι κ : Type*} [Finite ι] [Finite κ]
    (π : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (hπ : Function.Surjective π)
    {c : ℂ} (hc : c ≠ 0) {f : MvPolynomial ι ℂ} {g : MvPolynomial κ ℂ}
    (hfg : ∀ x, MvPolynomial.eval x f = c * MvPolynomial.eval (π x) g) :
    bernsteinIdeal f = bernsteinIdeal g

theorem bFunction_comp_surjective {ι κ : Type*} [Finite ι] [Finite κ]
    (π : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (hπ : Function.Surjective π)
    {c : ℂ} (hc : c ≠ 0) {f : MvPolynomial ι ℂ} {g : MvPolynomial κ ℂ}
    (hfg : ∀ x, MvPolynomial.eval x f = c * MvPolynomial.eval (π x) g) :
    bFunction f = bFunction g
```

```lean
-- BernsteinRoots.lean
noncomputable def apolar (q : MvPolynomial ι R) : MvPolynomial ι R →ₗ[R] R :=
  (MvPolynomial.basisMonomials ι R).constr R fun a => (expFactorial a : R) * q.coeff a

theorem eval_eq_zero_of_ideals {σ₀ : ℂ} (I : ℕ → Ideal (MvPolynomial ι ℂ))
    (h1 : ∀ n, ∀ p ∈ I n, p * f ∈ I (n + 1))
    (h2 : ∀ n i, ∀ p ∈ I n, f * MvPolynomial.pderiv i p +
      MvPolynomial.C (σ₀ - n) * (p * MvPolynomial.pderiv i f) ∈ I (n + 1))
    (h3 : f ∈ I 0) (h4 : ∀ n, f ^ n ∉ I n) {b : ℂ[X]} (hb : b ∈ bernsteinIdeal f) :
    b.eval σ₀ = 0

theorem eval_neg_one (hf : f ≠ 0) (hf' : ¬ IsUnit f) {b : ℂ[X]} (hb : b ∈ bernsteinIdeal f) :
    b.eval (-1) = 0
```

```lean
-- DualCubic.lean
structure IsDualCubic [Fintype ι] (f : MvPolynomial ι ℂ) (T : ι → List (ℤ × ι × ι)) (c : ℕ) :
    Prop where
  pderiv_eq : ∀ i, MvPolynomial.pderiv i f =
    ((T i).map fun t => t.1 • (MvPolynomial.X t.2.1 * MvPolynomial.X t.2.2)).sum
  second : ∀ i, ((T i).map fun t =>
    t.1 • MvPolynomial.pderiv t.2.1 (MvPolynomial.pderiv t.2.2 f)).sum = c • MvPolynomial.X i
  adjoint : ∀ i, ((T i).map fun t => t.1 • (MvPolynomial.pderiv t.2.1 f *
    MvPolynomial.pderiv t.2.2 f)).sum = MvPolynomial.X i * f
  euler : ∑ i, MvPolynomial.X i * MvPolynomial.pderiv i f = 3 * f

-- assumes hf : IsDualCubic f T c
theorem IsDualCubic.mem_bernsteinIdeal {e : ℕ} (he : Fintype.card ι = 3 * e) (h0 : f ≠ 0) :
    (X + 1) * (X + C (c : ℂ)) * (X + C (e : ℂ)) ∈ bernsteinIdeal f

-- assumes hf : IsDualCubic f T c
theorem IsDualCubic.eval_neg {e : ℕ} (he : Fintype.card ι = 3 * e) (hc : 0 < c) (he0 : 0 < e)
    {b : ℂ[X]} (hb : b ∈ bernsteinIdeal f) : b.eval (-(e : ℂ)) = 0
```

```lean
-- LocalQuadric.lean
noncomputable def coeffDer (d : Derivation ℂ A A) :
    Derivation ℂ (MvPolynomial κ A) (MvPolynomial κ A) :=
  Derivation.mk'
    { toFun := AddMonoidAlgebra.map (d : A →+ A)
      map_add' := fun p q => by
        ext a; simp [AddMonoidAlgebra.coeff_map]
      map_smul' := fun c p => by
        ext a; simp [AddMonoidAlgebra.coeff_map] }
    fun p q => by
      classical
      refine MvPolynomial.ext _ _ fun a => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, MvPolynomial.coeff_mul, AddMonoidAlgebra.coeff_map,
        Finsupp.mapRange_apply, AddMonoidHom.coe_ofClass, map_sum, Derivation.leibniz,
        Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_equiv (Equiv.prodComm _ _) (fun x => by simp [add_comm]) fun x _ => rfl

structure IsDualQuadric {κ : Type*} [Fintype κ] (q : MvPolynomial κ ℂ) (τ : κ → κ) (ε : κ → ℤ) :
    Prop where
  pderiv_eq : ∀ k, MvPolynomial.pderiv k q = ε k • MvPolynomial.X (τ k)
  invol : ∀ k, τ (τ k) = k
  sign : ∀ k, ε k * ε (τ k) = 1
  euler : ∑ k, MvPolynomial.X k * MvPolynomial.pderiv k q = 2 * q

theorem IsDualQuadric.eval_neg (hq : IsDualQuadric q τ ε) [IsDomain A] {ι : Type*}
    {f : MvPolynomial ι ℂ} (ψ : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial κ A) {t : A} (ht : t ≠ 0)
    (hψ : ψ f = MvPolynomial.C t * MvPolynomial.map (algebraMap ℂ A) q) {e : ℕ}
    (he : Fintype.card κ = 2 * e) (he0 : 0 < e)
    (hδ : ∀ i, ∃ (d : Derivation ℂ A A) (c : κ → MvPolynomial κ A), ∀ k,
      MvPolynomial.C t * ψ (MvPolynomial.pderiv i (MvPolynomial.X k)) =
        coeffDer d (ψ (MvPolynomial.X k)) +
          ∑ l, c l * MvPolynomial.pderiv l (ψ (MvPolynomial.X k)))
    {b : ℂ[X]} (hb : b ∈ bernsteinIdeal f) : b.eval (-(e : ℂ)) = 0
```

```lean
-- QuaternionicCubic.lean
theorem quatPoly_isDualCubic : IsDualCubic quatPoly quatTerms 3 where
  pderiv_eq

noncomputable def quatLocal : MvPolynomial QuatIdx ℂ →ₐ[ℂ] MvPolynomial QuadIdx Coeffs :=
  MvPolynomial.aeval fun i =>
    (quatActive i).elim 0 MvPolynomial.X + MvPolynomial.C (quatShift i)

lemma quatLocal_quatPoly : quatLocal quatPoly = MvPolynomial.C varT *
    MvPolynomial.map (algebraMap ℂ Coeffs) quadForm

theorem quatPoly_bernsteinIdeal : bernsteinIdeal quatPoly =
    Ideal.span {(X + 1) * (X + 3) * (X + 5)}

theorem quatPoly_bFunction : bFunction quatPoly = (X + 1) * (X + 3) * (X + 5)

theorem quatPoly_compat : bFunction quatPoly = detBPoly 2 3 ∧
    (fun u => (bFunction quatPoly).eval u) =ᶠ[Filter.codiscrete ℂ]
      fun u => (-1) ^ 3 * shiftQ 2 3 (-1 * u + -1)

theorem sextPoly_bFunction_eq : bFunction sextPoly = bFunction quatPoly ∧
    bFunction quatPoly = (X + 1) * (X + 3) * (X + 5)

theorem sextPoly_bFunction_ne : bFunction sextPoly ≠ detBPoly 3 3
```

## Lemma 7.1, additive cocycles

An entire `E` with `E(r+q,s) = E(r,s) + E(q,s-rh)`, `E(0,s) = 0`, eq. (31), is `φ(s) - φ(s-rh)` with an entire `φ`, unique up to a constant.

```lean
-- Cocycle.lean
structure IsAddCocycle (h : ℝ) (E : ℂ → ℂ → ℂ) : Prop where
  add : ∀ r q s, E (r + q) s = E r s + E q (s - r * h)
  zero : ∀ s, E 0 s = 0

theorem add_cocycle_classification (hh : h ≠ 0) (hE : Differentiable ℂ (uncurry E))
    (hc : IsAddCocycle h E) :
    ∃ φ : ℂ → ℂ, Differentiable ℂ φ ∧ (∀ r s, E r s = φ s - φ (s - r * h)) ∧
      ∀ φ' : ℂ → ℂ, (∀ r s, E r s = φ' s - φ' (s - r * h)) → ∃ c, ∀ s, φ' s = φ s + c
```

## Lemma 7.2, multiplicative cocycles

An entire `H` with `H(r+q,s) = H(r,s) H(q,s-rh)`, `H(0,s) = 1`, eq. (32), is `e^E` with an entire `E` that satisfies eq. (31).

```lean
-- Cocycle.lean
structure IsMulCocycle (h : ℝ) (H : ℂ → ℂ → ℂ) : Prop where
  mul : ∀ r q s, H (r + q) s = H r s * H q (s - r * h)
  one : ∀ s, H 0 s = 1

theorem mul_cocycle_log (hh : 0 < h) (hH : Differentiable ℂ (uncurry H)) (hc : IsMulCocycle h H) :
    ∃ E : ℂ → ℂ → ℂ, Differentiable ℂ (uncurry E) ∧ IsAddCocycle h E ∧
      ∀ r s, H r s = exp (E r s)
```

## Theorem 7.3, complete fixed-step entire ambiguity

The entire deformations of `𝒢_h` that keep the rank cocycle and the two unit-shift equations are `e^E` with `E(r,s) = 2πikr + ψ(s) - ψ(s-rh)`, `ψ` of the periods 1 and `h`, eqs. (33), (34); the converse; `k = 0` for exact logarithmic lifts; the periods for rational and irrational `h`. The first theorems are for the symbol, those of `Ambiguity.lean` for any `G` with nonzero values on a dense set.

```lean
-- SymbolAmbiguity.lean
theorem symbol_ambiguity (hh : 0 < h) {H : ℂ → ℂ → ℂ} (hH : Differentiable ℂ (uncurry H))
    (h0 : ∃ r s, H r s ≠ 0)
    (hc : ∀ r q s, symbol h (r + q) s ≠ 0 → symbol h r s ≠ 0 → symbol h q (s - r * h) ≠ 0 →
      symbol h (r + q) s * H (r + q) s = (2 * Real.pi : ℂ) ^ (h * r * q) *
        (symbol h r s * H r s) * (symbol h q (s - r * h) * H q (s - r * h)))
    (hs : SameUnitShifts (symbol h) fun r s => symbol h r s * H r s) :
    ∃ (k : ℤ) (ψ : ℂ → ℂ), Differentiable ℂ ψ ∧ Periodic ψ 1 ∧ Periodic ψ h ∧
      ∀ r s, H r s = exp (ambExp h k ψ r s)

theorem symbol_ambiguity_converse (hh : 0 < h) (k : ℤ) {ψ : ℂ → ℂ} (h1 : Periodic ψ 1)
    (h2 : Periodic ψ h) {G' : ℂ → ℂ → ℂ}
    (hG' : ∀ r s, G' r s = symbol h r s * exp (ambExp h k ψ r s)) :
    (∀ r q s, OffLattice h (s + h - r * h) →
      G' (r + q) s = (2 * Real.pi : ℂ) ^ (h * r * q) * G' r s * G' q (s - r * h)) ∧
    (∀ r s, OffLattice h (s + h) → OffLattice h (s + h + r * h) →
      G' (-r) s * G' r (s + r * h) = (2 * Real.pi : ℂ) ^ (h * r ^ 2)) ∧
    SameUnitShifts (symbol h) G' ∧ ∀ (N : ℤ) (s : ℂ), G' N s = symbol h N s

theorem symbol_ambiguity_irrational (hh : 0 < h) (hi : Irrational h) {E : ℂ → ℂ → ℂ}
    (hE : Differentiable ℂ (uncurry E)) (hc : IsAddCocycle h E)
    (hs : SameUnitShifts (symbol h) fun r s => symbol h r s * exp (E r s)) :
    ∃ k : ℤ, ∀ r s, E r s = 2 * Real.pi * I * k * r
```

```lean
-- Ambiguity.lean
def regularSet (G : ℂ → ℂ → ℂ) : Set (ℂ × ℂ) :=
  {p | G p.1 p.2 ≠ 0 ∧ G p.1 (p.2 + 1) ≠ 0 ∧ G (p.1 + 1) p.2 ≠ 0}

def SameUnitShifts (G G' : ℂ → ℂ → ℂ) : Prop :=
  (∀ r s, G r s ≠ 0 → G r (s + 1) ≠ 0 → G' r (s + 1) / G' r s = G r (s + 1) / G r s) ∧
    ∀ r s, G r s ≠ 0 → G (r + 1) s ≠ 0 → G' (r + 1) s / G' r s = G (r + 1) s / G r s

theorem isMulCocycle_of_deformation {c : ℂ → ℂ → ℂ} (hH : Continuous (uncurry H))
    (h0 : ∃ r s, H r s ≠ 0)
    (hd : Dense {p : ℂ × ℂ × ℂ | G (p.1 + p.2.1) p.2.2 ≠ 0 ∧ G p.1 p.2.2 ≠ 0 ∧
      G p.2.1 (p.2.2 - p.1 * h) ≠ 0})
    (h1 : ∀ r q s, G (r + q) s ≠ 0 → G r s ≠ 0 → G q (s - r * h) ≠ 0 →
      G (r + q) s = c r q * G r s * G q (s - r * h))
    (h2 : ∀ r q s, G (r + q) s ≠ 0 → G r s ≠ 0 → G q (s - r * h) ≠ 0 →
      G (r + q) s * H (r + q) s =
        c r q * (G r s * H r s) * (G q (s - r * h) * H q (s - r * h))) :
    IsMulCocycle h H

noncomputable def ambExp (h : ℝ) (k : ℤ) (ψ : ℂ → ℂ) (r s : ℂ) : ℂ :=
  2 * Real.pi * I * k * r + ψ s - ψ (s - r * h)

theorem ambiguity (hh : 0 < h) (hE : Differentiable ℂ (uncurry E)) (hc : IsAddCocycle h E)
    (hd : Dense (regularSet G)) (hs : SameUnitShifts G fun r s => G r s * exp (E r s)) :
    ∃ (k : ℤ) (ψ : ℂ → ℂ), Differentiable ℂ ψ ∧ Periodic ψ 1 ∧ Periodic ψ h ∧
      ∀ r s, E r s = ambExp h k ψ r s

theorem ambiguity_mul (hh : 0 < h) (hH : Differentiable ℂ (uncurry H)) (hc : IsMulCocycle h H)
    (hd : Dense (regularSet G)) (hs : SameUnitShifts G fun r s => G r s * H r s) :
    ∃ (k : ℤ) (ψ : ℂ → ℂ), Differentiable ℂ ψ ∧ Periodic ψ 1 ∧ Periodic ψ h ∧
      ∀ r s, H r s = exp (ambExp h k ψ r s)

theorem ambExp_spec (h1 : Periodic ψ 1) (hh : Periodic ψ h) :
    IsAddCocycle h (ambExp h k ψ) ∧
      (∀ r s, exp (ambExp h k ψ (-r) s) * exp (ambExp h k ψ r (s + r * h)) = 1) ∧
      (∀ r s, exp (ambExp h k ψ r (s + 1)) = exp (ambExp h k ψ r s)) ∧
      (∀ r s, exp (ambExp h k ψ (r + 1) s) = exp (ambExp h k ψ r s)) ∧
      ∀ (N : ℤ) (s : ℂ), exp (ambExp h k ψ N s) = 1

theorem ambiguity_converse (h1 : Periodic ψ 1) (hh : Periodic ψ h)
    (hG' : ∀ r s, G' r s = G r s * exp (ambExp h k ψ r s)) :
    (∀ c r q s, G (r + q) s = c * G r s * G q (s - r * h) →
        G' (r + q) s = c * G' r s * G' q (s - r * h)) ∧
      (∀ c r s, G (-r) s * G r (s + r * h) = c → G' (-r) s * G' r (s + r * h) = c) ∧
      SameUnitShifts G G' ∧ ∀ (N : ℤ) (s : ℂ), G' N s = G N s

theorem ambiguity_exact_lift (hh : Periodic ψ h) (h1 : ∀ r s, ambExp h k ψ (r + 1) s =
    ambExp h k ψ r s) : k = 0

theorem periods_iff_rat {p q : ℕ} (hq : 0 < q) (hpq : p.Coprime q) :
    (Periodic ψ 1 ∧ Periodic ψ ((p : ℂ) / q)) ↔ Periodic ψ (1 / q : ℂ)

theorem periods_irrational (hh : Irrational h) (hψ : Differentiable ℂ ψ) (h1 : Periodic ψ 1)
    (h2 : Periodic ψ h) (s : ℂ) : ψ s = ψ 0

theorem ambiguity_irrational (hh : 0 < h) (hh' : Irrational h)
    (hE : Differentiable ℂ (uncurry E)) (hc : IsAddCocycle h E) (hd : Dense (regularSet G))
    (hs : SameUnitShifts G fun r s => G r s * exp (E r s)) :
    ∃ k : ℤ, ∀ r s, E r s = 2 * Real.pi * I * k * r

theorem ambiguity_irrational_exact (hh : 0 < h) (hh' : Irrational h)
    (hE : Differentiable ℂ (uncurry E)) (hc : IsAddCocycle h E)
    (h1 : ∀ r s, E r (s + 1) = E r s) (h2 : ∀ r s, E (r + 1) s = E r s) (r s : ℂ) :
    E r s = 0
```

## Proposition 7.4, character indices

The deformed pair satisfies eq. (24) if and only if eq. (38) holds, if and only if `k_h = h k_{1/h}`, eq. (39); for `h = p/q` the pairs are `(pm, qm)`, eq. (40); for irrational `h` both are 0.

```lean
-- SymbolAmbiguity.lean
theorem symbol_char_couple (hh : 0 < h) {k k' : ℤ} :
    (∀ r s, symbol h r s * exp (2 * Real.pi * I * k * r) =
      (2 * Real.pi : ℂ) ^ ((1 - h) * r : ℂ) *
        (h : ℂ) ^ (r * s + r * (h - 1) / 2 - h * r ^ 2 / 2 : ℂ) *
        (symbol h⁻¹ (h * r) (s / h + 1 - 1 / h) * exp (2 * Real.pi * I * k' * (h * r)))) ↔
      (k : ℝ) = h * k'
```

```lean
-- Characters.lean
theorem char_compat_iff :
    (∀ r : ℂ, exp (2 * Real.pi * I * k * r) = exp (2 * Real.pi * I * k' * (h * r))) ↔
      (k : ℝ) = h * k'

theorem char_couple {G G' c : ℂ → ℂ → ℂ}
    (hG : ∀ r s, G r s = c r s * G' (h * r) (s / h + 1 - 1 / h))
    (hd : Dense {p : ℂ × ℂ | G p.1 p.2 ≠ 0}) :
    (∀ r s, G r s * exp (2 * Real.pi * I * k * r) =
      c r s * (G' (h * r) (s / h + 1 - 1 / h) * exp (2 * Real.pi * I * k' * (h * r)))) ↔
      (k : ℝ) = h * k'

theorem char_lattice {p q : ℕ} (hq : 0 < q) (hpq : p.Coprime q) :
    (k : ℝ) = (p : ℝ) / q * k' ↔ ∃ m : ℤ, k = p * m ∧ k' = q * m

theorem char_irrational (hh : Irrational h) : (k : ℝ) = h * k' ↔ k = 0 ∧ k' = 0
```

## Proposition 7.5, fundamental coboundaries

The factorization (41), the identity (42), the common zero set `r ∈ p⁻¹ℤ`, the growth `2πp|sin θ|` along rays, eq. (43), its failure as a limit on the real rays, the exponential type `2πp`, the type `2π|n|p` of the `n`-th Fourier mode, and a periodic profile of infinite type.

```lean
-- Coboundaries.lean
noncomputable def logNorm (z : ℂ) : EReal := ENNReal.log ‖z‖ₑ

noncomputable def rayGrowth (f : ℂ → ℂ) (θ : ℝ) : EReal :=
  limsup (fun R : ℝ => logNorm (f (R * exp (θ * I))) / (R : EReal)) atTop

noncomputable def expType (f : ℂ → ℂ) : EReal :=
  limsup (fun r : ℂ => logNorm (f r) / (‖r‖ : EReal)) (Bornology.cobounded ℂ)

def cob (h : ℝ) (ψ : ℂ → ℂ) (r s : ℂ) : ℂ := ψ s - ψ (s - r * h)

noncomputable def cosCob (p q : ℕ) : ℂ → ℂ → ℂ :=
  cob ((p : ℝ) / q) fun s => cos (2 * Real.pi * q * s)

noncomputable def sinCob (p q : ℕ) : ℂ → ℂ → ℂ :=
  cob ((p : ℝ) / q) fun s => sin (2 * Real.pi * q * s)

noncomputable def modeCob (n : ℤ) (p q : ℕ) : ℂ → ℂ → ℂ :=
  cob ((p : ℝ) / q) fun s => exp (2 * Real.pi * I * n * q * s)

theorem cob_factor (q : ℕ) (h : ℝ) (r s : ℂ) :
    cob h (fun s => cos (2 * Real.pi * q * s)) r s =
        -2 * sin (Real.pi * q * r * h) * sin (Real.pi * q * (2 * s - r * h)) ∧
      cob h (fun s => sin (2 * Real.pi * q * s)) r s =
        2 * sin (Real.pi * q * r * h) * cos (Real.pi * q * (2 * s - r * h))

theorem cob_invariant (q : ℕ) (h : ℝ) (r s : ℂ) :
    cob h (fun s => cos (2 * Real.pi * q * s)) r s ^ 2 +
      cob h (fun s => sin (2 * Real.pi * q * s)) r s ^ 2 = 4 * sin (Real.pi * q * r * h) ^ 2

theorem cob_eq_zero_iff (hp : 0 < p) (hq : 0 < q) (r : ℂ) :
    ((∀ s, cosCob p q r s = 0) ↔ ∃ m : ℤ, r = m / p) ∧
      ((∀ s, sinCob p q r s = 0) ↔ ∃ m : ℤ, r = m / p)

theorem cob_rayGrowth (hp : 0 < p) (hq : 0 < q) (s : ℂ) (θ : ℝ) :
    rayGrowth (fun r => cosCob p q r s) θ = ((2 * Real.pi * p * |Real.sin θ| : ℝ) : EReal) ∧
      rayGrowth (fun r => sinCob p q r s) θ = ((2 * Real.pi * p * |Real.sin θ| : ℝ) : EReal)

theorem cob_ray_tendsto (hp : 0 < p) (hq : 0 < q) (s : ℂ) {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    Tendsto (fun R : ℝ => logNorm (cosCob p q (R * exp (θ * I)) s) / (R : EReal)) atTop
        (𝓝 ((2 * Real.pi * p * |Real.sin θ| : ℝ) : EReal)) ∧
      Tendsto (fun R : ℝ => logNorm (sinCob p q (R * exp (θ * I)) s) / (R : EReal)) atTop
        (𝓝 ((2 * Real.pi * p * |Real.sin θ| : ℝ) : EReal))

theorem cob_ray_real (hp : 0 < p) (hq : 0 < q) (s : ℂ) {θ : ℝ} (hθ : Real.sin θ = 0) :
    ((∃ C : ℝ, ∀ R : ℝ, ‖cosCob p q (R * exp (θ * I)) s‖ ≤ C) ∧
      (∀ n : ℕ, cosCob p q ((n / p : ℝ) * exp (θ * I)) s = 0) ∧
      ¬ ∃ l : EReal, Tendsto (fun R : ℝ => logNorm (cosCob p q (R * exp (θ * I)) s) /
        (R : EReal)) atTop (𝓝 l)) ∧
    (∃ C : ℝ, ∀ R : ℝ, ‖sinCob p q (R * exp (θ * I)) s‖ ≤ C) ∧
      (∀ n : ℕ, sinCob p q ((n / p : ℝ) * exp (θ * I)) s = 0) ∧
      ¬ ∃ l : EReal, Tendsto (fun R : ℝ => logNorm (sinCob p q (R * exp (θ * I)) s) /
        (R : EReal)) atTop (𝓝 l)

theorem cob_expType (hp : 0 < p) (hq : 0 < q) (s : ℂ) :
    expType (fun r => cosCob p q r s) = ((2 * Real.pi * p : ℝ) : EReal) ∧
      expType (fun r => sinCob p q r s) = ((2 * Real.pi * p : ℝ) : EReal)

theorem modeCob_expType (hp : 0 < p) (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) (s : ℂ) :
    expType (fun r => modeCob n p q r s) = ((2 * Real.pi * |(n : ℝ)| * p : ℝ) : EReal)

theorem exp_exp_expType (hp : 0 < p) (hq : 0 < q) (s : ℂ) :
    Differentiable ℂ (fun s : ℂ => exp (exp (2 * Real.pi * I * q * s))) ∧
      Function.Periodic (fun s : ℂ => exp (exp (2 * Real.pi * I * q * s))) (1 / q) ∧
      expType (fun r => cob ((p : ℝ) / q) (fun s => exp (exp (2 * Real.pi * I * q * s))) r s) =
        ⊤
```

## Remark 7.1, the rate near the real axis

The bound (44) for `log |E_φ|`, with equality up to `O(1)` away from the zeros of the two factors, and the slope of the envelope, 0 below `R₂ = 2 Im s/(h sin θ)` and `2πqh sin θ` above.

```lean
-- Remarks.lean
noncomputable def envelope (q : ℕ) (h b θ R : ℝ) : ℝ :=
  Real.pi * q * (h * R * Real.sin θ + |2 * b - h * R * Real.sin θ|)

theorem cob_envelope {q : ℕ} (hq : 0 < q) {h θ : ℝ} (hh : 0 < h) (hθ : 0 < Real.sin θ) (s : ℂ) :
    let r : ℝ → ℂ := fun R => R * exp (θ * I)
    let E₁ := cob h (fun s => cos (2 * Real.pi * q * s))
    let E₂ := cob h (fun s => sin (2 * Real.pi * q * s))
    (∀ R, 0 ≤ R → ‖E₁ (r R) s‖ ≤ 2 * Real.exp (envelope q h s.im θ R) ∧
      ‖E₂ (r R) s‖ ≤ 2 * Real.exp (envelope q h s.im θ R)) ∧
    ∀ δ > 0, ∃ c > 0, ∀ R, δ ≤ h * R * Real.sin θ → δ ≤ |2 * s.im - h * R * Real.sin θ| →
      c * Real.exp (envelope q h s.im θ R) ≤ ‖E₁ (r R) s‖ ∧
        c * Real.exp (envelope q h s.im θ R) ≤ ‖E₂ (r R) s‖

theorem envelope_slope (q : ℕ) {h b θ : ℝ} (hh : 0 < h) (hθ : 0 < Real.sin θ) (R : ℝ) :
    (R ≤ 2 * b / (h * Real.sin θ) → envelope q h b θ R = 2 * Real.pi * q * b) ∧
      (2 * b / (h * Real.sin θ) ≤ R →
        envelope q h b θ R = 2 * Real.pi * q * h * Real.sin θ * R - 2 * Real.pi * q * b)
```

## Lemma 7.6, the Barnes remainder

`E_M(0,a) = 0`; `∂_z E_M(0,a)` continues holomorphically to `ℂ ∖ (-∞,0]` and is `O(|a|^{-M-1})` uniformly on `|arg a| ≤ π - δ`. `zetaRem` is `E_M`, and `gamma_ratios` is eq. (50).

```lean
-- SectorRemainder.lean
noncomputable def zetaMain (h : ℝ) (M : ℕ) (z a : ℂ) : ℂ :=
  1 / h * (1 / ((z - 1) * (z - 2))) * a ^ (-z + 2) + (1 + h) / (2 * h) * (1 / (z - 1)) *
    a ^ (-z + 1) + (h ^ 2 + 3 * h + 1) / (12 * h) * a ^ (-z) +
      ∑ n ∈ Icc 1 M, coeffC h n * (ascPochhammer ℂ n).eval z * a ^ (-z - n)

noncomputable def zetaRem (h : ℝ) (M : ℕ) (z a : ℂ) : ℂ := doubleZeta h z a - zetaMain h M z a

noncomputable def stirlingMain (h : ℝ) (M : ℕ) (a : ℂ) : ℂ :=
  -(a ^ 2 * log a) / (2 * h) + 3 * a ^ 2 / (4 * h) + (1 + h) * a * (log a - 1) / (2 * h) -
    (h ^ 2 + 3 * h + 1) * log a / (12 * h) +
      ∑ n ∈ Icc 1 M, coeffC h n * (n - 1).factorial / a ^ n

theorem gamma_ratios (hz : ∀ m : ℤ, z ≠ m) :
    Gamma (z - 2) / Gamma z = 1 / ((z - 1) * (z - 2)) ∧ Gamma (z - 1) / Gamma z = 1 / (z - 1) ∧
      ∀ n : ℕ, Gamma (z + n) / Gamma z = (ascPochhammer ℂ n).eval z

theorem zetaRem_zero (hh : 0 < h) (M : ℕ) (a : ℂ) : zetaRem h M 0 a = 0

theorem deriv_zetaRem (hh : 0 < h) (M : ℕ) (ha : 0 < a.re) :
    deriv (fun z => zetaRem h M z a) 0 = barnesF h a - stirlingMain h M a

theorem sector_remainder (hh : 0 < h) (M : ℕ) : ∃ ρ : ℂ → ℂ, DifferentiableOn ℂ ρ slitPlane ∧
    (∀ a : ℂ, 0 < a.re → ρ a = deriv (fun z => zetaRem h M z a) 0) ∧
    ∀ δ > 0, ∃ C R : ℝ, 0 < R ∧ ∀ a : ℂ, R ≤ ‖a‖ → |arg a| ≤ Real.pi - δ →
      ‖ρ a‖ ≤ C / ‖a‖ ^ (M + 1)
```

```lean
-- Expansion.lean
noncomputable def bern (j : ℕ) : ℂ := ((bernoulli' j / j.factorial : ℚ) : ℂ)

noncomputable def phiFun (z : ℂ) : ℂ := z / (1 - exp (-z))

noncomputable def genE (h : ℝ) (β z : ℂ) : ℂ :=
  (h : ℂ)⁻¹ * (phiFun z * phiFun (h * z) * exp (-(β * z)))

noncomputable def coeffA (h : ℝ) (m : ℕ) : ℂ :=
  ∑ p ∈ antidiagonal m, bern p.1 * (bern p.2 * (h : ℂ) ^ p.2)

noncomputable def coeffE (h : ℝ) (β : ℂ) (m : ℕ) : ℂ :=
  (h : ℂ)⁻¹ * ∑ p ∈ antidiagonal m, coeffA h p.1 * ((-β) ^ p.2 / p.2.factorial)
```

```lean
-- Asymptotics.lean
noncomputable def coeffC (h : ℝ) (n : ℕ) : ℂ :=
  1 / h * ∑ p ∈ antidiagonal (n + 2), (bernoulli' p.1 : ℚ) * (bernoulli' p.2 : ℚ) * (h : ℂ) ^ p.2 /
    (p.1.factorial * p.2.factorial)
```

```lean
-- SlitPlane.lean
noncomputable def kapE (h : ℝ) (β z : ℂ) : ℂ :=
  (genE h β z - (coeffE h β 0 + coeffE h β 1 * z + coeffE h β 2 * z ^ 2)) / z ^ 3

noncomputable def mainE (h : ℝ) (β s : ℂ) : ℂ :=
  coeffE h β 0 * (s ^ 2 * (3 / 4 - log s / 2)) + coeffE h β 1 * (s * log s - s) -
    coeffE h β 2 * log s

noncomputable def barnesFs (h : ℝ) (a : ℂ) : ℂ := mainE h 0 a + slitInt (kapE h 0) a

theorem barnesFs_eq (hh : 0 < h) (ha : 0 < a.re) : barnesFs h a = barnesF h a

theorem differentiableAt_barnesFs (hh : 0 < h) (ha : a ∈ slitPlane) :
    DifferentiableAt ℂ (barnesFs h) a

theorem exp_barnesFs (hh : 0 < h) (ha : a ∈ slitPlane) : exp (barnesFs h a) = barnesB h a
```

```lean
-- Rotation.lean
structure RayBound (κ : ℂ → ℂ) (c : ℝ) : Prop where
  diff : DifferentiableOn ℂ κ {z | 0 < z.re}
  bound : ∀ σ : ℝ, 0 < σ → ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 0 < z.re → σ * ‖z‖ ≤ z.re →
    ‖κ z‖ ≤ M * Real.exp (c * ‖z‖)
  nonneg : 0 ≤ c

noncomputable def rayInt (κ : ℂ → ℂ) (w a : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), κ (w * t) * w * exp (-(a * w * t))

noncomputable def halfDir (a : ℂ) : ℂ := exp (-(arg a / 2 : ℝ) * I)

def slitRegion (c : ℝ) : Set ℂ := {a | a ∈ slitPlane ∧ c < ‖a‖ * Real.cos (arg a / 2)}

noncomputable def slitInt (κ : ℂ → ℂ) (a : ℂ) : ℂ := rayInt κ (halfDir a) a

theorem slitInt_eq_mellin (hκ : RayBound κ c) (ha : c < a.re) :
    slitInt κ a = mellin (damp (fun t => κ t) a) 1

theorem differentiableAt_slitInt (hκ : RayBound κ c) (ha : a ∈ slitRegion c) :
    DifferentiableAt ℂ (slitInt κ) a
```

## Proposition 7.7, rank growth

The Laurent coefficients `c_n(h)` of the kernel; the expansion (45) of `F_h(a)`, uniform on `|arg a| ≤ π - δ`; the expansion of `log 𝒢_h(r,s)` for `a_r = s+h-rh → ∞`; and `log |𝒢_h(x+iT,s)| = (h/2)T² log T + (h/2)(log(h/2π) - 3/2)T² + O(T log T)`, eq. (46). The last formula needs that `s + h` is not on the lattice `-(ℤ_{≥0} + hℤ_{≥0})`.

```lean
-- Asymptotics.lean
lemma coeffC_zero (hh : 0 < h) : coeffC h 0 = (h ^ 2 + 3 * h + 1) / (12 * h)

theorem kernel_laurent (hh : 0 < h) (M : ℕ) :
    (fun t : ℂ => 1 / ((1 - exp (-t)) * (1 - exp (-(h * t)))) - (1 / h / t ^ 2 +
      (1 + h) / (2 * h) / t + (h ^ 2 + 3 * h + 1) / (12 * h) +
        ∑ n ∈ Icc 1 M, coeffC h n * t ^ n)) =O[𝓝[≠] 0] fun t => t ^ (M + 1)

theorem barnesFs_expansion (hh : 0 < h) (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C R : ℝ, 0 < R ∧ ∀ a : ℂ, R ≤ ‖a‖ → |arg a| ≤ Real.pi - δ →
      ‖barnesFs h a - (-(a ^ 2 * log a) / (2 * h) + 3 * a ^ 2 / (4 * h) +
        (1 + h) * a * (log a - 1) / (2 * h) - (h ^ 2 + 3 * h + 1) * log a / (12 * h) +
        ∑ n ∈ Icc 1 M, coeffC h n * (n - 1).factorial / a ^ n)‖ ≤ C / ‖a‖ ^ (M + 1)

theorem symbolLog_rank_expansion (hh : 0 < h) (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C R : ℝ, 0 < R ∧ ∀ s : ℂ, s + h ∈ slitPlane → ∀ r a : ℂ, a = s + h - r * h → R ≤ ‖a‖ →
      |arg a| ≤ Real.pi - δ → exp (symbolLog h r s) = symbol h r s ∧
      ‖symbolLog h r s - (coneExp h r * Real.log (2 * Real.pi) - barnesFs h (s + h) +
        (-(a ^ 2 * log a) / (2 * h) + 3 * a ^ 2 / (4 * h) +
          (1 + h) * a * (log a - 1) / (2 * h) - (h ^ 2 + 3 * h + 1) * log a / (12 * h) +
          ∑ n ∈ Icc 1 M, coeffC h n * (n - 1).factorial / a ^ n))‖ ≤ C / ‖a‖ ^ (M + 1)

theorem symbol_rank_growth (hh : 0 < h) (x : ℝ) (hs : OffLattice h (s + h)) :
    (fun T : ℝ => Real.log ‖symbol h (x + T * I) s‖ - (h / 2 * T ^ 2 * Real.log T +
      h / 2 * (Real.log (h / (2 * Real.pi)) - 3 / 2) * T ^ 2)) =O[atTop]
        fun T => T * Real.log T

theorem symbol_rank_growth_fails (hh : 0 < h) (x : ℝ) (hs : ¬ OffLattice h (s + h)) :
    ¬ (fun T : ℝ => Real.log ‖symbol h (x + T * I) s‖ - (h / 2 * T ^ 2 * Real.log T +
      h / 2 * (Real.log (h / (2 * Real.pi)) - 3 / 2) * T ^ 2)) =O[atTop]
        fun T => T * Real.log T
```

```lean
-- Symbol.lean
theorem symbol_eq_zero (hh : 0 < h) (h1 : ¬ OffLattice h (s + h)) (r : ℂ) : symbol h r s = 0
```

```lean
-- Expansion.lean
theorem genE_expansion {h : ℝ} (hh : 0 < h) {σ B : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B) {N : ℕ}
    (hN : 2 ≤ N) : ∃ M : ℝ, 0 ≤ M ∧ ∀ β : ℂ, ‖β‖ ≤ B → ∀ z : ℂ, 0 < z.re → σ * ‖z‖ ≤ z.re →
      ‖genE h β z - ∑ m ∈ range N, coeffE h β m * z ^ m‖ ≤
        M * ‖z‖ ^ N * Real.exp (B * ‖z‖)
```

## Remark 7.2, no log-convexity in the rank

`log 𝒢₁(2,10) - 2 log 𝒢₁(1,10) + log 𝒢₁(0,10) = log(2π/9) < 0`, eq. (51).

```lean
-- SymbolAmbiguity.lean
theorem symbol_not_logConvex : ∃ g₀ g₁ g₂ : ℝ, 0 < g₀ ∧ 0 < g₁ ∧ 0 < g₂ ∧
    symbol 1 0 10 = g₀ ∧ symbol 1 1 10 = g₁ ∧ symbol 1 2 10 = g₂ ∧
    Real.log g₂ - 2 * Real.log g₁ + Real.log g₀ = Real.log (2 * Real.pi / 9) ∧
    Real.log (2 * Real.pi / 9) < 0
```

## Proposition 7.8, spectral asymptotics

The expansion (53) of `log 𝒢_h(r,s)` for `s → ∞`, uniform for `r` in a compact set and `|arg s| ≤ π - δ`, with the coefficients `S_m(r;h)`, eq. (52).

```lean
-- BernoulliCoefficients.lean
noncomputable def coeffS (m : ℕ) (r : ℂ) (h : ℝ) : ℂ :=
  ∑ k ∈ range (m + 1), (m.choose k : ℂ) * (bernoulli (m - k) : ℚ) * (-h : ℂ) ^ k *
    (Polynomial.aeval r (Polynomial.bernoulli (k + 1)) - (bernoulli (k + 1) : ℚ)) / (k + 1)

noncomputable def bernDiff (r : ℂ) : ℂ⟦X⟧ :=
  mk fun n => Polynomial.aeval r ((1 / n.factorial : ℚ) • Polynomial.bernoulli n) -
    ((bernoulli n / n.factorial : ℚ) : ℂ)

noncomputable def serE (h : ℝ) (β : ℂ) : ℂ⟦X⟧ :=
  C (h : ℂ)⁻¹ * (bernoulli'PowerSeries ℂ * rescale (h : ℂ) (bernoulli'PowerSeries ℂ) *
    rescale (-β) (exp ℂ))

theorem coeffE_sub {h : ℝ} (hh : 0 < h) (r : ℂ) (m : ℕ) :
    coeffE h (h - r * h) (m + 1) - coeffE h h (m + 1) =
      (-1) ^ m * coeffS m r h / m.factorial
```

```lean
-- Asymptotics.lean
noncomputable def symbolLog (h : ℝ) (r s : ℂ) : ℂ :=
  barnesFs h (s + h - r * h) - barnesFs h (s + h) + coneExp h r * Real.log (2 * Real.pi)

theorem exp_symbolLog (hh : 0 < h) (h1 : s + h - r * h ∈ slitPlane) (h2 : s + h ∈ slitPlane) :
    exp (symbolLog h r s) = symbol h r s

theorem symbolLog_expansion (hh : 0 < h) {K : Set ℂ} (hK : IsCompact K) (M : ℕ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ C R : ℝ, 0 < R ∧ ∀ r ∈ K, ∀ s : ℂ, R ≤ ‖s‖ → |arg s| ≤ Real.pi - δ →
      (s + h - r * h ∈ slitPlane ∧ s + h ∈ slitPlane) ∧
      ‖symbolLog h r s - (r * s * (log s - 1) + coneExp h r * log (2 * Real.pi / s) +
        ∑ n ∈ Icc 1 M, (-1) ^ (n + 1) * coeffS (n + 1) r h / (n * (n + 1) * s ^ n))‖ ≤
          C / ‖s‖ ^ (M + 1)
```

## Corollary 7.9, uniqueness under ratio normalization

A meromorphic function with the shift quotient (19) of `𝒢_h` in `s`, whose ratio to `𝒢_h` tends to 1 for `s → ∞` in a sector that contains the positive real ray, is `𝒢_h`.

```lean
-- SymbolAmbiguity.lean
theorem symbol_ratio_unique (hh : 0 < h) (r : ℂ) {F : ℂ → ℂ} {S : Set ℂ}
    (hS : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ S) (hF : ∀ z, MeromorphicAt F z)
    (h1 : (fun s => F (s + 1)) =ᶠ[codiscrete ℂ] fun s => shiftQ h r s * F s)
    (h2 : Tendsto (fun s => F s / symbol h r s) (Bornology.cobounded ℂ ⊓
      𝓟 {s ∈ S | AnalyticAt ℂ F s ∧ AnalyticAt ℂ (symbol h r) s ∧ symbol h r s ≠ 0}) (𝓝 1)) :
    F =ᶠ[codiscrete ℂ] symbol h r
```

```lean
-- Characters.lean
theorem ratio_unique {F G R : ℂ → ℂ} {S : Set ℂ} (hS : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ S)
    (hF : ∀ z, MeromorphicAt F z) (hG : ∀ z, MeromorphicAt G z)
    (hG0 : ∀ᶠ s in codiscrete ℂ, G s ≠ 0)
    (h1 : (fun s => F (s + 1)) =ᶠ[codiscrete ℂ] fun s => R s * F s)
    (h2 : (fun s => G (s + 1)) =ᶠ[codiscrete ℂ] fun s => R s * G s)
    (h3 : Tendsto (fun s => F s / G s)
      (Bornology.cobounded ℂ ⊓ 𝓟 {s ∈ S | AnalyticAt ℂ F s ∧ AnalyticAt ℂ G s ∧ G s ≠ 0}) (𝓝 1)) :
    F =ᶠ[codiscrete ℂ] G
```

## Definition 8.1, the formal Jack--Riesz pairing

The form `⟨∑ a_λ P_λ, ∑ b_λ P_λ⟩ = ∑ a_λ b_λ π_λ(s)`, eq. (56). It is positive semidefinite if and only if `s ∈ W_N`, eq. (57), and its kernel is spanned by the `P_λ` with `π_λ(s) = 0`. `rankPoly_eq` and `sign_pivot` are eqs. (58) and (59). The space is any real space with a basis indexed by the `λ` with `|λ| ≤ N`; `jackBasis` is the basis of Jack polynomials in `n ≥ N` variables.

```lean
-- Pairing.lean
abbrev Diag (N : ℕ) : Type := {μ : YoungDiagram // μ.card ≤ N}

noncomputable def pairing (r D s : ℝ) : LinearMap.BilinForm ℝ V :=
  ∑ μ : Diag N, pivot r D μ.1 s • (P.coord μ).smulRight (P.coord μ)

theorem pairing_nonneg_iff : (∀ v, 0 ≤ pairing P r D s v v) ↔ s ∈ locus r D N

theorem pairing_pos_iff :
    (∀ v, v ≠ 0 → 0 < pairing P r D s v v) ↔
      ∀ μ : YoungDiagram, μ.card ≤ N → 0 < pivot r D μ s

theorem ker_pairing : LinearMap.ker (pairing P r D s) =
    Submodule.span ℝ (P '' {μ | pivot r D μ.1 s = 0})

theorem sign_pivot (hD : 0 < D) (r s : ℝ) (μ : YoungDiagram) : SignType.sign (pivot r D μ s) =
    SignType.sign (cellPoly D μ (r * D)) * SignType.sign (cellPoly D μ s)
```

```lean
-- JackPolynomials.lean
noncomputable def jackBasis (hD : 0 < D) {N : ℕ} (hN : N ≤ n) : Module.Basis (Diag N) ℝ
    (Submodule.span ℝ (Set.range fun μ : Diag N => jackPoly D n μ.1)) :=
  Module.Basis.span (linearIndependent_jackPoly hD Subtype.val_injective fun μ =>
    (colLen_le_card μ.1).trans (μ.2.trans hN))
```

```lean
-- RankNull.lean
lemma rankPoly_eq (hD : 0 < D) (μ : YoungDiagram) (r : ℝ) :
    rankPoly D μ r = (D ^ μ.card)⁻¹ * cellPoly D μ (r * D)
```

## Proposition 8.2, the Gram determinant

The Gram matrix is diagonal with the entries `π_λ(s)`, and `det G_N = C_{N,D} ∏ (rD-ξ_{ij})^{m_N(i,j)} (s-ξ_{ij})^{m_N(i,j)}` with `C_{N,D} > 0`, eqs. (60), (61).

```lean
-- Pairing.lean
noncomputable def gram (r D s : ℝ) : Matrix (Diag N) (Diag N) ℝ :=
  LinearMap.BilinForm.toMatrix P (pairing P r D s)

theorem gram_eq_diagonal : gram P r D s = Matrix.diagonal fun μ : Diag N => pivot r D μ.1 s

theorem posSemidef_gram_iff : (gram P r D s).PosSemidef ↔ s ∈ locus r D N

noncomputable def cellMult (N : ℕ) (c : ℕ × ℕ) : ℕ :=
  (univ.filter fun μ : Diag N => c ∈ μ.1).card

noncomputable def allCells (N : ℕ) : Finset (ℕ × ℕ) :=
  univ.biUnion fun μ : Diag N => μ.1.cells

noncomputable def gramConst (N : ℕ) (D : ℝ) : ℝ := ∏ μ : Diag N, 1 / (D ^ μ.1.card * hook D μ.1)

theorem gramConst_pos (hD : 0 < D) (N : ℕ) : 0 < gramConst N D

theorem det_gram (r D s : ℝ) : (gram P r D s).det = gramConst N D *
    ∏ c ∈ allCells N, (r * D - root D c) ^ cellMult N c * (s - root D c) ^ cellMult N c
```

## Proposition 8.3, Jack z-measure weights

`F_{λ,D}(x) = (x)_{λ,D}`, `D^n H_λ(D) = H'(λ,D)`, and the two formulas (65) for `π_λ(s)`; the signs of the pivots and of the weights differ by the sign of `(rs)_n`.

```lean
-- Pairing.lean
def genPoch (θ : ℝ) (μ : YoungDiagram) (z : ℝ) : ℝ :=
  ∏ c ∈ μ.cells, (z + c.2 - c.1 * θ)

def hookBO (θ : ℝ) (μ : YoungDiagram) : ℝ := ∏ c ∈ μ.cells, ((arm μ c : ℝ) + leg μ c * θ + 1)

def hookBO' (θ : ℝ) (μ : YoungDiagram) : ℝ := ∏ c ∈ μ.cells, ((arm μ c : ℝ) + leg μ c * θ + θ)

noncomputable def rising (t : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval t

noncomputable def zWeight (z z' θ : ℝ) (μ : YoungDiagram) : ℝ :=
  μ.card.factorial * genPoch θ μ z * genPoch θ μ z' /
    (rising (z * z' / θ) μ.card * hookBO θ μ * hookBO' θ μ)

theorem cellPoly_eq_genPoch (D : ℝ) (μ : YoungDiagram) (x : ℝ) :
    cellPoly D μ x = genPoch D μ x

theorem pow_mul_hook (hD : 0 < D) (μ : YoungDiagram) : D ^ μ.card * hook D μ = hookBO' D μ

theorem hookBO_pos (hD : 0 < D) (μ : YoungDiagram) : 0 < hookBO D μ ∧ 0 < hookBO' D μ

theorem pivot_eq_genPoch (hD : 0 < D) (r s : ℝ) (μ : YoungDiagram) :
    pivot r D μ s = genPoch D μ (r * D) * genPoch D μ s / hookBO' D μ

theorem pivot_eq_zWeight (hD : 0 < D) (r s : ℝ) (μ : YoungDiagram)
    (h : rising (r * s) μ.card ≠ 0) : pivot r D μ s =
      rising (r * s) μ.card * hookBO D μ / μ.card.factorial * zWeight (r * D) s D μ

theorem sign_pivot_eq_zWeight (hD : 0 < D) (r s : ℝ) (μ : YoungDiagram)
    (h : rising (r * s) μ.card ≠ 0) : SignType.sign (pivot r D μ s) =
      SignType.sign (rising (r * s) μ.card) * SignType.sign (zWeight (r * D) s D μ)
```

## Section 8.2, the factor between the pivots and the weights

The pivots are the weights of the Jack `z`-measures up to the factor `(rs)_n H(λ,D)/n!` of eq. (65), whose sign depends only on the degree `n = |λ|` (`sign_pivot_eq_zWeight`, under Proposition 8.3). The factor itself depends on `λ`: the hook product `H(λ,D)`, eq. (63), is not constant on the partitions of 4 for any `D > 0`.

```lean
-- WeightFactor.lean
theorem hookBO_not_const (hD : 0 < D) :
    ¬ ∃ K : ℝ, ∀ μ : YoungDiagram, μ.card = 4 → hookBO D μ = K

theorem pivot_ne_const_mul_zWeight (hD : 0 < D) {r s : ℝ} (h : ∀ μ, 0 < pivot r D μ s) :
    ¬ ∃ K : ℕ → ℝ, ∀ μ, pivot r D μ s = K μ.card * zWeight (r * D) s D μ
```

## Section 8.2, the parameters with positive z-measure weights

The classification of Borodin and Olshanski, which the paper cites: all weights `M^{(n)}_{z,z',θ}(λ)` are positive in the principal series, where `z' = z̄` and `z ∉ ℤ_{≤0} + ℤ_{≥0}θ`, and, for rational `θ`, in the complementary series, where `z` and `z'` are real and lie strictly between the same two consecutive points of `ℤ + ℤθ`. In Lean the set `ℤ_{≤0} + ℤ_{≥0}θ` is `contentSet θ`, and `t = zz'/θ` is none of `0, -1, -2, …`, so that the weights are defined. `pivot_pos_iff_content` is the slice `z = rD`, `z' = s` of the paper. The weights `zWeightC` are defined under the equations for complex `r` and `s`.

```lean
-- ComplementarySeries.lean
def IsPos (w : ℂ) : Prop := ∃ x : ℝ, 0 < x ∧ w = x

theorem zWeightC_pos_iff (hθ : 0 < θ) (ht : ∀ n : ℕ, z * z' / θ ≠ -n) :
    (∀ μ, IsPos (zWeightC z z' θ μ)) ↔
      (z' = starRingEnd ℂ z ∧ ∀ ξ ∈ contentSet θ, z ≠ ξ) ∨
        ∃ x y : ℝ, z = x ∧ z' = y ∧ ∀ ξ ∈ contentSet θ, ξ ∉ Set.uIcc x y

theorem zWeightC_pos_iff_rat {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (ht : ∀ n : ℕ, z * z' / ((a : ℝ) / b : ℝ) ≠ -n) :
    (∀ μ, IsPos (zWeightC z z' ((a : ℝ) / b) μ)) ↔
      (z' = starRingEnd ℂ z ∧ ∀ m : ℤ, z ≠ ((m : ℝ) / b : ℝ)) ∨
        ∃ (x y : ℝ) (m : ℤ), z = x ∧ z' = y ∧ x ∈ Set.Ioo ((m : ℝ) / b) ((m + 1 : ℝ) / b) ∧
          y ∈ Set.Ioo ((m : ℝ) / b) ((m + 1 : ℝ) / b)

theorem zWeightC_pos_iff_irrational (hθ : 0 < θ) (hirr : Irrational θ)
    (ht : ∀ n : ℕ, z * z' / θ ≠ -n) :
    (∀ μ, IsPos (zWeightC z z' θ μ)) ↔
      z' = starRingEnd ℂ z ∧ ∀ ξ ∈ contentSet θ, z ≠ ξ

theorem pivot_pos_iff_content {r D s : ℝ} (hD : 0 < D) :
    (∀ μ, 0 < pivot r D μ s) ↔ ∀ ξ ∈ contentSet D, ξ ∉ Set.uIcc (r * D) s
```

## Remark 8.1, the two-point cell kernel

`Π_{λ,D}(x,y)`, eq. (67), of which `π_λ(s)` is a slice; positivity in a chamber; `Π(x, x̄) ≥ 0`, eq. (68); conjugation, eq. (69).

```lean
-- Remarks.lean
noncomputable def twoPoint (D : ℝ) (μ : YoungDiagram) (x y : ℝ) : ℝ :=
  cellPoly D μ x * cellPoly D μ y / (D ^ μ.card * hook D μ)

lemma pivot_eq_twoPoint (r D : ℝ) (μ : YoungDiagram) (s : ℝ) :
    pivot r D μ s = twoPoint D μ (r * D) s

theorem twoPoint_chamber (hD : 0 < D) {x y : ℝ} (h : ∀ ξ ∈ contentSet D, ξ ∉ Set.uIoo x y)
    (μ : YoungDiagram) : 0 ≤ twoPoint D μ x y ∧
      (x ∉ contentSet D → y ∉ contentSet D → 0 < twoPoint D μ x y)

noncomputable def cellPolyC (D : ℝ) (μ : YoungDiagram) (z : ℂ) : ℂ := ∏ c ∈ μ.cells, (z - root D c)

theorem twoPoint_conj (hD : 0 < D) (μ : YoungDiagram) (z : ℂ) :
    cellPolyC D μ z * cellPolyC D μ (starRingEnd ℂ z) / (D ^ μ.card * hook D μ : ℝ) =
        ((‖cellPolyC D μ z‖ ^ 2 / (D ^ μ.card * hook D μ) : ℝ) : ℂ) ∧
      0 ≤ ‖cellPolyC D μ z‖ ^ 2 / (D ^ μ.card * hook D μ)

theorem twoPoint_transpose (hD : 0 < D) (μ : YoungDiagram) (x y : ℝ) :
    twoPoint (1 / D) μ.transpose (-x / D) (-y / D) =
        hook D μ / hook (1 / D) μ.transpose * twoPoint D μ x y ∧
      0 < hook D μ / hook (1 / D) μ.transpose
```

## Theorem 8.4, chamber positivity

If no point of `Λ_D` lies strictly between `rD ∉ Λ_D` and `s`, all pivots are nonnegative, and positive if also `s ∉ Λ_D`; the closed chamber of `rD` lies in `W_∞`; for `D = a/b` the content set is `b⁻¹ℤ`, and the interval (71) lies in `W_∞`.

```lean
-- Ladder.lean
theorem chamber (hD : 0 < D) (h : ∀ ξ ∈ contentSet D, ξ ∉ Set.uIoo (r * D) s) (μ : YoungDiagram) :
    0 ≤ pivot r D μ s

theorem chamber_pos (hD : 0 < D) (hr : r * D ∉ contentSet D)
    (h : ∀ ξ ∈ contentSet D, ξ ∉ Set.uIoo (r * D) s) (hs : s ∉ contentSet D) (μ : YoungDiagram) :
    0 < pivot r D μ s

def cellChamber (r D : ℝ) : Set ℝ := connectedComponentIn (contentSet D)ᶜ (r * D)

theorem closure_cellChamber_subset (hD : 0 < D) (hr : r * D ∉ contentSet D) :
    closure (cellChamber r D) ⊆ locusInf r D

theorem pivot_pos_of_mem_cellChamber (hD : 0 < D) (hr : r * D ∉ contentSet D)
    (hs : s ∈ cellChamber r D) (μ : YoungDiagram) : 0 < pivot r D μ s

theorem chamber_rat (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (r : ℝ) :
    Set.Icc ((⌊a * r⌋ : ℝ) / b) ((⌊a * r⌋ + 1 : ℝ) / b) ⊆ locusInf r ((a : ℝ) / b)

theorem chamber_rat_pos (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (har : ¬ ∃ m : ℤ, a * r = m)
    (hs : s ∈ Set.Ioo ((⌊a * r⌋ : ℝ) / b) ((⌊a * r⌋ + 1 : ℝ) / b)) (μ : YoungDiagram) :
    0 < pivot r ((a : ℝ) / b) μ s

theorem two_chambers_rat (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) {m : ℤ} (hm : a * r = m) :
    Set.Icc (r * ((a : ℝ) / b) - 1 / b) (r * ((a : ℝ) / b) + 1 / b) ⊆
      locusInf r ((a : ℝ) / b)
```

```lean
-- Content.lean
theorem contentSet_rat (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    contentSet ((a : ℝ) / b) = Set.range fun m : ℤ => (m : ℝ) / b
```

## Theorem 8.5, integer rank

`W_N(R,d) = {jD : 0 ≤ j < R-1} ∪ [(R-1)D, ∞)` for `N ≥ R`, and the same for `W_∞`, eq. (73).

```lean
-- Ladder.lean
theorem locus_int (hD : 0 < D) (hR : 0 < R) (hN : R ≤ N) : locus (R : ℝ) D N =
    {s : ℝ | ∃ j : ℕ, j + 1 < R ∧ s = j * D} ∪ Set.Ici (((R : ℝ) - 1) * D)

theorem locusInf_int (hD : 0 < D) (hR : 0 < R) : locusInf (R : ℝ) D =
    {s : ℝ | ∃ j : ℕ, j + 1 < R ∧ s = j * D} ∪ Set.Ici (((R : ℝ) - 1) * D)
```

## Definition 8.6, the reproducing kernel of the model

`B_{N,r,s}(x,y) = v_N(x)ᵀ G_N⁻¹ v_N(y) = ∑ P_λ(x) P_λ(y)/π_λ(s)`, eq. (74), and its reproducing property.

```lean
-- Pairing.lean
noncomputable def modelKernel (r D s : ℝ) (x y : X) : ℝ :=
  open scoped Classical in
  ∑ μ : Diag N with pivot r D μ.1 s ≠ 0, (Q μ : X → ℝ) x * (Q μ : X → ℝ) y / pivot r D μ.1 s

theorem modelKernel_eq_gram_inv (h : ∀ μ : Diag N, pivot r D μ.1 s ≠ 0) (x y : X) :
    modelKernel Q r D s x y =
      (fun μ => (Q μ : X → ℝ) x) ⬝ᵥ ((gram Q r D s)⁻¹.mulVec fun μ => (Q μ : X → ℝ) y)

theorem modelKernel_reproducing (y : X) : ∃ k : W,
    (∀ x, (k : X → ℝ) x = modelKernel Q r D s x y) ∧
    ∀ f ∈ Submodule.span ℝ (Q '' {μ | pivot r D μ.1 s ≠ 0}),
      pairing Q r D s f k = (f : X → ℝ) y
```

```lean
-- EntireKernel.lean
noncomputable def truncKernel (r D s : ℝ) (n N : ℕ) (x y : Fin n → ℂ) : ℂ :=
  ∑ μ ∈ (finite_card_le N).toFinset, kernelTerm r D s n μ x y
```

## Remark 8.2, a single entry constrains nothing

The matrix with the rows `(1,2)`, `(2,1)` has positive diagonal and the eigenvalue -1. For the moment form on the span of 1 and `x`: `det G(s) = Γ(s)Γ(s+1)`, `v(x)ᵀG(s)⁻¹v(x) = ((x-s)²+s)/Γ(s+1)`, and the logarithm of this at `x = 1` is not concave on `[1/2, 1]`, where `-log Γ` is concave.

```lean
-- Remarks.lean
theorem single_entry_example : (∀ i, 0 < !![(1 : ℝ), 2; 2, 1] i i) ∧
    !![(1 : ℝ), 2; 2, 1].mulVec ![1, -1] = (-1 : ℝ) • ![1, -1]

noncomputable def momentGram (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => Real.Gamma (s + a.1 + b.1)

theorem momentGram_det {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (momentGram s).det = Real.Gamma s * Real.Gamma (s + 1) ∧
      ![1, x] ⬝ᵥ ((momentGram s)⁻¹).mulVec ![1, x] =
        ((x - s) ^ 2 + s) / Real.Gamma (s + 1)

theorem concaveOn_surrogate :
    ConcaveOn ℝ (Set.Icc (1 / 2 : ℝ) 1) fun s => -Real.log (Real.Gamma s)

theorem not_concaveOn_moment : ¬ ConcaveOn ℝ (Set.Icc (1 / 2 : ℝ) 1)
    fun s => Real.log (((1 - s) ^ 2 + s) / Real.Gamma (s + 1))
```

## Proposition 8.7, discrete Wallach points

`F_{λ,D}(jD) = 0` if and only if `ℓ(λ) > j`, eq. (75). At `s = jD` the null space contains the span of the `P_λ` with `ℓ(λ) > j`, with equality if `rD ∉ Λ_D`, or if `r > 0` and `j ≤ ⌈r⌉`; then the quotient has the basis `P_λ`, `ℓ(λ) ≤ j`, it is the span of the Jack polynomials in `j` variables, and the kernel is the sum over these `λ`.

```lean
-- Pairing.lean
theorem collapse_iff (hD : 0 < D) (μ : YoungDiagram) (j : ℕ) :
    cellPoly D μ (j * D) = 0 ↔ j < μ.colLen 0

theorem collapse_null_iff (hD : 0 < D) {j : ℕ}
    (h : r * D ∉ contentSet D ∨ (0 < r ∧ j ≤ ⌈r⌉₊)) :
    pivot r D μ (j * D) = 0 ↔ j < μ.colLen 0

theorem collapse_span_le (hD : 0 < D) (j : ℕ) :
    Submodule.span ℝ (P '' {μ | j < μ.1.colLen 0}) ≤ LinearMap.ker (pairing P r D (j * D))

theorem collapse_ker (hD : 0 < D) {j : ℕ} (h : r * D ∉ contentSet D ∨ (0 < r ∧ j ≤ ⌈r⌉₊)) :
    LinearMap.ker (pairing P r D (j * D)) =
      Submodule.span ℝ (P '' {μ | j < μ.1.colLen 0})

theorem collapse_quotient_basis (hD : 0 < D) {j : ℕ}
    (h : r * D ∉ contentSet D ∨ (0 < r ∧ j ≤ ⌈r⌉₊)) :
    ∃ B : Module.Basis {μ : Diag N // μ.1.colLen 0 ≤ j} ℝ
      (V ⧸ LinearMap.ker (pairing P r D (j * D))),
    ∀ μ, B μ = Submodule.Quotient.mk (P μ.1)

theorem collapse_kernel (hD : 0 < D) {j : ℕ} (h : r * D ∉ contentSet D ∨ (0 < r ∧ j ≤ ⌈r⌉₊))
    (x y : X) : modelKernel Q r D (j * D) x y = ∑ μ : Diag N with μ.1.colLen 0 ≤ j,
      (Q μ : X → ℝ) x * (Q μ : X → ℝ) y / pivot r D μ.1 (j * D)
```

```lean
-- JackPolynomials.lean
theorem collapse_jack {N j : ℕ} {r : ℝ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : Module.Basis (Diag N) ℝ V) (hD : 0 < D)
    (h : r * D ∉ contentSet D ∨ (0 < r ∧ j ≤ ⌈r⌉₊)) :
    LinearMap.ker (P.constr ℝ fun μ : Diag N => jackPoly D j μ.1) =
      LinearMap.ker (pairing P r D (j * D))
```

## Theorem 9.1, the initial locus at positive fractional rank

`N_er ≥ k+2`, and `W_N = W_pre` for `k+1 ≤ N < N_er`, eqs. (78), (79).

```lean
-- Ladder.lean
def Wpre (r D : ℝ) : Set ℝ :=
  {s : ℝ | ∃ j : ℕ, j < ⌊r⌋₊ ∧ s = j * D} ∪ Set.Icc (⌊r⌋₊ * D) (⌈r⌉₊ * D)

noncomputable def Ner (r D : ℝ) : ℕ∞ :=
  ⨅ μ : {μ : YoungDiagram // ∃ s ∈ Set.Icc (⌊r⌋₊ * D) (⌈r⌉₊ * D), pivot r D μ s < 0},
    (μ.1.card : ℕ∞)

theorem Ner_ge (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    ((⌈r⌉₊ + 2 : ℕ) : ℕ∞) ≤ Ner r D

theorem locus_eq_Wpre (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) (h1 : ⌈r⌉₊ + 1 ≤ N)
    (h2 : (N : ℕ∞) < Ner r D) : locus r D N = Wpre r D

theorem locus_subset_Wpre (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hN : ⌈r⌉₊ + 1 ≤ N) : locus r D N ⊆ Wpre r D
```

## Proposition 9.2, the cap

`W_M(r,d) ⊆ [0, D⌈r⌉]` for `M ≥ ⌈r⌉+1`, and the same for `W_∞`, eq. (80).

```lean
-- Ladder.lean
theorem locus_subset_cap (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) {M : ℕ}
    (hM : ⌈r⌉₊ + 1 ≤ M) : locus r D M ⊆ Set.Icc 0 (D * ⌈r⌉₊)

theorem locusInf_subset_cap (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    locusInf r D ⊆ Set.Icc 0 (D * ⌈r⌉₊)
```

## Proposition 9.3, the retained grid

`jD ∈ W_∞(r,d)` for `0 ≤ j ≤ ⌈r⌉`, eq. (81), and `D⌈r⌉` is the greatest element of `W_∞`, eq. (82).

```lean
-- Ladder.lean
theorem grid_mem (hD : 0 < D) {j : ℕ} (hj : j ≤ ⌈r⌉₊) :
    (j : ℝ) * D ∈ locusInf r D

theorem isGreatest_locusInf (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    IsGreatest (locusInf r D) (D * ⌈r⌉₊)
```

## Lemma 9.4, spectral nulls

`F_{λ,D}(s) = 0` if and only if `λ_i ≥ k_i + 1` for a row `i` with `k_i = (i-1)D - s ∈ ℤ_{≥0}`, eq. (83). The null space at `s` is spanned by the null modes, eq. (84).

```lean
-- RankNull.lean
theorem cellPoly_eq_zero_iff_row : cellPoly D μ s = 0 ↔
    ∃ i k : ℕ, (i : ℝ) * D - s = k ∧ k + 1 ≤ μ.rowLen i
```

```lean
-- Pairing.lean
theorem ker_pairing : LinearMap.ker (pairing P r D s) =
    Submodule.span ℝ (P '' {μ | pivot r D μ.1 s = 0})
```

## Lemma 9.5, rank-null partitions

`Π_λ(r) = 0` if and only if `λ` has a cell with `r+1-i+α(j-1) = 0`, eq. (85). These partitions form an ideal, and their pivots vanish at every `s`.

```lean
-- RankNull.lean
noncomputable def rankPoly (D : ℝ) (μ : YoungDiagram) (r : ℝ) : ℝ :=
  ∏ c ∈ μ.cells, (r - c.1 + 1 / D * c.2)

theorem rankPoly_eq_zero_iff :
    rankPoly D μ r = 0 ↔ ∃ c ∈ μ, r - c.1 + 1 / D * c.2 = 0

theorem rankPoly_ideal (h : μ ≤ ν) (hμ : rankPoly D μ r = 0) : rankPoly D ν r = 0

theorem pivot_eq_zero_of_rankNull (hD : 0 < D) (h : rankPoly D μ r = 0) (s : ℝ) :
    pivot r D μ s = 0
```

## Proposition 9.6, the principal rank-null ideal

A rank-null cell exists if and only if `rD ∈ Λ_D`; for `D = a/b` this says `ar ∈ ℤ`, and the cells are `(i₀+tb, j₀+ta)`, eq. (88); for irrational `D` there is at most one; the rank-null partitions are those with `λ_{i₀} ≥ j₀`, eq. (89), and the least degree is `i₀j₀`.

```lean
-- RankNull.lean
theorem exists_rankNull_iff (hD : 0 < D) :
    (∃ μ, rankPoly D μ r = 0) ↔ r * D ∈ contentSet D

theorem exists_rankNull_cell_rat {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    (∃ c, root ((a : ℝ) / b) c = r * ((a : ℝ) / b)) ↔ ∃ m : ℤ, a * r = m

theorem rankNull_cell_unique (h : Irrational D) (h1 : root D c = r * D)
    (h2 : root D c' = r * D) : c = c'

theorem rankNull_principal (hD : 0 < D) (hc : IsLeast {c | root D c = r * D} c₀) :
    (rankPoly D μ r = 0 ↔ c₀.2 + 1 ≤ μ.rowLen c₀.1) ∧
      (rankPoly D μ r = 0 ↔ rect c₀ ≤ μ)

theorem rankNull_degree (hD : 0 < D) (hc : IsLeast {c | root D c = r * D} c₀) :
    IsLeast {n | ∃ μ : YoungDiagram, μ.card = n ∧ rankPoly D μ r = 0} (area c₀)
```

```lean
-- Content.lean
theorem cells_eq_range_rat (hb : 0 < b) (hab : a.Coprime b)
    (h : IsLeast {c | root ((a : ℝ) / b) c = s} c₀) :
    {c | root ((a : ℝ) / b) c = s} = Set.range fun t : ℕ => (c₀.1 + t * b, c₀.2 + t * a)

theorem exists_isLeast_root (hD : 0 < D) (h : s ∈ contentSet D) :
    ∃ c₀, IsLeast {c | root D c = s} c₀
```

## Corollary 9.7, defect form

With `ν = D(k-r)`, `k = ⌈r⌉`, `D = a/b`: a rank-null cell exists if and only if `bν ∈ ℤ`; the three cases; the minimal cell (90).

```lean
-- RankNull.lean
theorem exists_rankNull_cell_iff_defect (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    (∃ c, root ((a : ℝ) / b) c = r * ((a : ℝ) / b)) ↔
      ∃ m : ℤ, b * ((a : ℝ) / b * (⌈r⌉₊ - r)) = m

theorem defect_none (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (h : ¬ ∃ m : ℤ, b * ((a : ℝ) / b * (⌈r⌉₊ - r)) = m) (μ : YoungDiagram) :
    rankPoly ((a : ℝ) / b) μ r ≠ 0

theorem defect_least_of_nat (hD : 0 < D) {n : ℕ} (hn : D * (⌈r⌉₊ - r) = n) :
    IsLeast {c | root D c = r * D} (⌈r⌉₊, n)

theorem defect_later_row (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (h : ∃ m : ℤ, b * ((a : ℝ) / b * (⌈r⌉₊ - r)) = m)
    (h' : ¬ ∃ n : ℤ, (a : ℝ) / b * (⌈r⌉₊ - r) = n) :
    ∃ c₀, IsLeast {c | root ((a : ℝ) / b) c = r * ((a : ℝ) / b)} c₀ ∧ ⌈r⌉₊ < c₀.1

theorem defect_least_cell (ha : 0 < a) (hb : 0 < b) {m t₀ : ℕ}
    (hm : b * ((a : ℝ) / b * (⌈r⌉₊ - r)) = m) (ht : IsLeast {t : ℕ | b ∣ m + a * t} t₀) :
    t₀ < b ∧ IsLeast {c | root ((a : ℝ) / b) c = r * ((a : ℝ) / b)}
      (⌈r⌉₊ + t₀, (m + a * t₀) / b)
```

## Lemma 9.8, upper-edge sign rule

The signs of the two factors of a cell just below `s = kD`, and the condition `0 < j-1-tD < ν`, eq. (91).

```lean
-- UpperEdge.lean
noncomputable def defect (r D : ℝ) : ℝ := D * (⌈r⌉₊ - r)

def uval (D : ℝ) (k : ℕ) (c : ℕ × ℕ) : ℝ := c.2 - (c.1 - k) * D

theorem upper_factors (hD : 0 < D) (r ε : ℝ) (t q : ℕ) :
    r - (⌈r⌉₊ + t : ℕ) + 1 / D * q = ((q - t * D) - defect r D) / D ∧
      ⌈r⌉₊ * D - ε - root D (⌈r⌉₊ + t, q) = (q - t * D) - ε

theorem upper_rows_pos (hD : 0 < D) (hε : ε < D) (hc : c.1 < ⌈r⌉₊) :
    0 < r - c.1 + 1 / D * c.2 ∧ 0 < ⌈r⌉₊ * D - ε - root D c

theorem upper_sign_rule (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) (h0 : 0 < ε)
    (hε : ε < D) (hμ : ∀ c ∈ μ, 0 < uval D ⌈r⌉₊ c → ε < uval D ⌈r⌉₊ c) (hc : c ∈ μ) :
    ((r * D - root D c) * (⌈r⌉₊ * D - ε - root D c) < 0 ↔
      ∃ t : ℕ, c.1 = ⌈r⌉₊ + t ∧ 0 < (c.2 : ℝ) - t * D ∧ (c.2 : ℝ) - t * D < defect r D) ∧
    (root D c = r * D ↔ ∃ t : ℕ, c.1 = ⌈r⌉₊ + t ∧ (c.2 : ℝ) - t * D = defect r D)
```

## Theorem 9.9, the lattice-gap criterion

If `(tD, tD+ν) ∩ ℤ = ∅` for all `t`, eq. (92), then `[rD, kD] ⊆ W_N` for all `N` and `[rD, kD] ⊆ W_∞`, with strict positivity outside the rank-null ideal; for `D = a/b` the condition is `ν ≤ 1/b`, for irrational `D` it fails; the cases `ν < 1`, `ν = 1`, `ν > 1` for integral `D`.

```lean
-- UpperEdge.lean
def NoLattice (D ν : ℝ) : Prop := ∀ t : ℕ, ∀ m : ℤ, (m : ℝ) ∉ Set.Ioo (t * D) (t * D + ν)

theorem gap_band_cutoff (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (h : NoLattice D (defect r D)) (N : ℕ) : Set.Icc (r * D) (⌈r⌉₊ * D) ⊆ locus r D N

theorem gap_band (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (h : NoLattice D (defect r D)) : Set.Icc (r * D) (⌈r⌉₊ * D) ⊆ locusInf r D

theorem gap_band_pos (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (h : NoLattice D (defect r D)) (hs : s ∈ Set.Ioo (r * D) (⌈r⌉₊ * D))
    (hμ : rankPoly D μ r ≠ 0) : 0 < pivot r D μ s

theorem noLattice_rat {a b : ℕ} {ν : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    NoLattice ((a : ℝ) / b) ν ↔ ν ≤ 1 / b

theorem not_noLattice_irrational {ν : ℝ} (hD : 0 < D) (h : Irrational D) (hν : 0 < ν) :
    ¬ NoLattice D ν

lemma noLattice_int {D : ℕ} {ν : ℝ} (hD : 0 < D) : NoLattice (D : ℝ) ν ↔ ν ≤ 1

theorem gap_int_lt {D : ℕ} (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hν : defect r D < 1) (hs : s ∈ Set.Ioo (r * D) (⌈r⌉₊ * D)) (hμ : rankPoly D μ r ≠ 0) :
    0 < pivot r D μ s

theorem gap_int_eq {D : ℕ} (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hν : defect r D = 1) : rankPoly D (rect (⌈r⌉₊, 1)) r = 0 ∧
      Set.Icc (r * D) (⌈r⌉₊ * D) ⊆ locusInf r D

theorem erode_of_one_lt (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) (hν : 1 < defect r D)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) : pivot r D (rect (⌈r⌉₊, 1)) (⌈r⌉₊ * D - ε) < 0
```

## Proposition 9.10, the exact erosion criterion

The sign of `π_λ(kD-ε)` for small `ε` in terms of the cells in `ℳ` and `𝒵`, eq. (96), and the criterion (97) for erosion. Condition (92) is the case `ℳ = ∅`. At `(4/3, 3)` the set `ℳ` is not empty and the edge does not erode.

```lean
-- UpperEdge.lean
def upperM (r D : ℝ) : Set (ℕ × ℕ) :=
  {c | ∃ t : ℕ, c.1 = ⌈r⌉₊ + t ∧ 0 < (c.2 : ℝ) - t * D ∧ (c.2 : ℝ) - t * D < defect r D}

def upperZ (r D : ℝ) : Set (ℕ × ℕ) :=
  {c | ∃ t : ℕ, c.1 = ⌈r⌉₊ + t ∧ (c.2 : ℝ) - t * D = defect r D}

noncomputable def countM (r D : ℝ) (μ : YoungDiagram) : ℕ :=
  (μ.cells.filter (· ∈ upperM r D)).card

theorem upper_edge_sign (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) (μ : YoungDiagram) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((∃ c ∈ μ, c ∈ upperZ r D) → pivot r D μ (⌈r⌉₊ * D - ε) = 0) ∧
      ((∀ c ∈ μ, c ∉ upperZ r D) →
        SignType.sign (pivot r D μ (⌈r⌉₊ * D - ε)) = (-1) ^ countM r D μ)

theorem upper_edge_erodes_iff (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    (∃ μ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), pivot r D μ (⌈r⌉₊ * D - ε) < 0) ↔
      ∃ μ : YoungDiagram, (∀ c ∈ μ, c ∉ upperZ r D) ∧ Odd (countM r D μ)

theorem noLattice_iff_upperM_eq_empty (hD : 0 < D) :
    NoLattice D (defect r D) ↔ upperM r D = ∅
```

```lean
-- Examples.lean
theorem no_erosion_four_thirds : defect (4 / 3) (3 / 2) = 1 ∧ (upperM (4 / 3) (3 / 2)).Nonempty ∧
    ¬ NoLattice (3 / 2) (defect (4 / 3) (3 / 2)) ∧
      ¬ ∃ μ, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        pivot (4 / 3) (3 / 2) μ (⌈(4 / 3 : ℝ)⌉₊ * (3 / 2) - ε) < 0
```

## Remark 9.1, a small defect does not protect the upper edge

`r = 3/2`, `d = 3`: the rectangle `(3,3,3,3)` has a negative pivot for `5/2 < s < 3`, and the partition `(2,2,2)` has a negative pivot at `s = 13/8`, eq. (98). The loci at `N = 5`, for `6 ≤ N ≤ 11` and at `N = 12`.

```lean
-- Examples.lean
theorem above_witness : 0 < cellPoly (3 / 2) (rect (3, 2)) (3 / 2 * (3 / 2)) ∧
    ∀ s ∈ Set.Ioo (5 / 2 : ℝ) 3, cellPoly (3 / 2) (rect (3, 2)) s < 0 ∧
      pivot (3 / 2) (3 / 2) (rect (3, 2)) s < 0

theorem below_witness : cellPoly (3 / 2) (rect (2, 1)) (3 / 2 * (3 / 2)) < 0 ∧
    0 < cellPoly (3 / 2) (rect (2, 1)) (13 / 8) ∧
      pivot (3 / 2) (3 / 2) (rect (2, 1)) (13 / 8) < 0
```

```lean
-- FiniteLoci.lean
theorem locus_three_half_three_five : locus (3 / 2) (3 / 2) 5 = {0} ∪ Set.Icc (3 / 2) 3

theorem locus_three_half_three_six (hN : N ∈ Finset.Icc 6 11) :
    locus (3 / 2) (3 / 2) N = {0} ∪ {3 / 2} ∪ Set.Icc 2 3

theorem locus_three_half_three_twelve :
    locus (3 / 2) (3 / 2) 12 = {0} ∪ {3 / 2} ∪ Set.Icc 2 (5 / 2) ∪ {3}
```

## Table 1, finite-cutoff loci

The five rows of the table. `Check` is the finite computation to which Theorem 10.11 reduces the membership in `W_N` at a rational step.

```lean
-- FiniteLoci.lean
def Check (a u N : ℕ) (t₀ t : ℤ) : Prop := ∀ i ∈ range N, ∀ j ∈ range N, area (i, j) ≤ N →
  (t₀ < rootInt a u (i, j) ∧ rootInt a u (i, j) < t ∨
    t < rootInt a u (i, j) ∧ rootInt a u (i, j) < t₀) →
  ∃ i' ∈ range (i + 1), ∃ j' ∈ range (j + 1), rootInt a u (i', j') = t₀ ∨ rootInt a u (i', j') = t

theorem mem_locus_iff_check (ha : 0 < a) (hu : 0 < u) {r s : ℝ} :
    s ∈ locus r (a / u) N ↔ Check a u N (posn u (r * (a / u))) (posn u s)

theorem table_row_one (hN : N ∈ ({4, 6, 8, 9, 10} : Finset ℕ)) :
    locus (3 / 2) 1 N = {0} ∪ Set.Icc 1 2

theorem table_row_two (hN : N ∈ ({4, 6, 8, 9, 10} : Finset ℕ)) :
    locus (3 / 2) 2 N = {0} ∪ Set.Icc 2 4

theorem table_row_three_a :
    locus (3 / 2) 3 4 = {0} ∪ Set.Icc 3 6

theorem table_row_three_b (hN : N ∈ ({6, 8} : Finset ℕ)) :
    locus (3 / 2) 3 N = {0} ∪ Set.Icc 3 5 ∪ {6}

theorem table_row_three_c (hN : N ∈ ({9, 10} : Finset ℕ)) :
    locus (3 / 2) 3 N = {0} ∪ {3} ∪ Set.Icc 4 5 ∪ {6}

theorem table_row_four_a :
    locus (3 / 2) 4 4 = {0} ∪ Set.Icc 4 8

theorem table_row_four_b (hN : N ∈ ({6, 8, 9, 10} : Finset ℕ)) :
    locus (3 / 2) 4 N = {0} ∪ Set.Icc 4 7 ∪ {8}

theorem table_row_five_a (hN : N ∈ ({4, 6} : Finset ℕ)) :
    locus (5 / 2) 4 N = {0} ∪ {4} ∪ Set.Icc 8 12

theorem table_row_five_b (hN : N ∈ ({8, 9, 10} : Finset ℕ)) :
    locus (5 / 2) 4 N = {0} ∪ {4} ∪ Set.Icc 8 11 ∪ {12}
```

## Theorem 10.1, unit cell step

`W_∞(r,2) = {0,…,m-1} ∪ [m,m+1]`, `m = ⌊r⌋`, for nonintegral `r > 0`, eq. (100), and positive definiteness on `(m,m+1)`.

```lean
-- Ladder.lean
theorem locusInf_two (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) : locusInf r 1 =
    {s : ℝ | ∃ j : ℕ, j < ⌊r⌋₊ ∧ s = j} ∪ Set.Icc (⌊r⌋₊ : ℝ) (⌊r⌋₊ + 1)

theorem pivot_pos_two (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hs : s ∈ Set.Ioo (⌊r⌋₊ : ℝ) (⌊r⌋₊ + 1)) (μ : YoungDiagram) : 0 < pivot r 1 μ s
```

## Corollary 10.2, unit-numerator steps

The same at `D = 1/b`. There `N_er = ∞`.

```lean
-- Ladder.lean
theorem locusInf_unit_numerator {b : ℕ} (hb : 0 < b) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    locusInf r (1 / b) = {s : ℝ | ∃ j : ℕ, j < ⌊r⌋₊ ∧ s = j / b} ∪
      Set.Icc ((⌊r⌋₊ : ℝ) / b) ((⌈r⌉₊ : ℝ) / b)

theorem pivot_pos_unit_numerator {b : ℕ} (hb : 0 < b) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hs : s ∈ Set.Ioo ((⌊r⌋₊ : ℝ) / b) ((⌊r⌋₊ + 1 : ℝ) / b)) (μ : YoungDiagram) :
    0 < pivot r (1 / b) μ s
```

```lean
-- Examples.lean
theorem Ner_unit_numerator {b : ℕ} (hb : 0 < b) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    Ner r (1 / b) = ⊤
```

## Lemma 10.3, terminal reduction

`π_λ(kD-σ) = C_λ(σ) ν^{\underline m} σ^{\underline m}` with `m = λ_{k+1}`, eq. (102), and the sign of `C_λ`.

```lean
-- Staircase.lean
noncomputable def falling (x : ℝ) (m : ℕ) : ℝ := (descPochhammer ℝ m).eval x

noncomputable def terminalFactor (r D : ℝ) (μ : YoungDiagram) (σ : ℝ) : ℝ :=
  (∏ c ∈ μ.cells.filter (fun c => ¬ c.1 = ⌈r⌉₊),
    (uval D ⌈r⌉₊ c - defect r D) * (uval D ⌈r⌉₊ c - σ)) * (D ^ μ.card * hook D μ)⁻¹

theorem terminal_reduction (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hn : defect r D = n) (hμ : rankPoly D μ r ≠ 0) :
    μ.rowLen ⌈r⌉₊ ≤ n ∧
    (∀ σ, pivot r D μ (⌈r⌉₊ * D - σ) =
      terminalFactor r D μ σ * falling n (μ.rowLen ⌈r⌉₊) * falling σ (μ.rowLen ⌈r⌉₊)) ∧
    (∀ σ ∈ Set.Ico 0 D, 0 < terminalFactor r D μ σ) ∧ 0 ≤ terminalFactor r D μ D

theorem terminal_sign (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) (hn : defect r D = n)
    (hμ : rankPoly D μ r ≠ 0) (hσ : σ ∈ Set.Ico 0 D) :
    SignType.sign (pivot r D μ (⌈r⌉₊ * D - σ)) =
      SignType.sign (falling σ (μ.rowLen ⌈r⌉₊))
```

## Lemma 10.4, common nonnegativity

The set where `σ^{\underline m} ≥ 0` for `1 ≤ m ≤ M` is `{0,…,M-2} ∪ [M-1,∞)`, eq. (103).

```lean
-- Staircase.lean
theorem falling_nonneg_iff {M : ℕ} (hM : 1 ≤ M) :
    {σ : ℝ | ∀ m, 1 ≤ m → m ≤ M → 0 ≤ falling σ m} =
      {σ : ℝ | ∃ j : ℕ, j + 2 ≤ M ∧ σ = j} ∪ Set.Ici ((M : ℝ) - 1)
```

## Theorem 10.5, the erosion staircase

The locus `W_N` at integral defect for every `N ≥ k+1`, eqs. (104), (105).

```lean
-- Staircase.lean
def level (n k N : ℕ) : ℕ := min n (N / (k + 1))

theorem staircase (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) (hn : defect r D = n)
    (hN : ⌈r⌉₊ + 1 ≤ N) : locus r D N =
      {s : ℝ | ∃ j : ℕ, j + 2 ≤ ⌈r⌉₊ ∧ s = j * D} ∪
      Set.Icc (((⌈r⌉₊ : ℝ) - 1) * D) (⌈r⌉₊ * D - level n ⌈r⌉₊ N + 1) ∪
      {s : ℝ | ∃ j : ℕ, j + 2 ≤ level n ⌈r⌉₊ N ∧ s = ⌈r⌉₊ * D - j}
```

## Corollary 10.6, the all-degree locus at integral defect

Eq. (106).

```lean
-- Staircase.lean
theorem locusInf_integral_defect (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hn : defect r D = n) : locusInf r D =
      {s : ℝ | ∃ j : ℕ, j < ⌊r⌋₊ ∧ s = j * D} ∪ Set.Icc (⌊r⌋₊ * D) (r * D + 1) ∪
      {s : ℝ | ∃ l : ℕ, 2 ≤ l ∧ l ≤ n ∧ s = r * D + l}
```

## Corollary 10.7, the exact stabilization degree

`W_N = W_∞` for `N ≥ N_* = ν(k+1)`, `W_{N_*-1} ⊋ W_∞`, eq. (107), and the events at the cutoffs `m(k+1)`.

```lean
-- Staircase.lean
theorem stab_integral_defect (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hn : defect r D = n) : Stab r D (n * (⌈r⌉₊ + 1))

theorem locus_ssupset_integral_defect (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hn : defect r D = n) : locusInf r D ⊂ locus r D (n * (⌈r⌉₊ + 1) - 1)

theorem leastCutoff_integral_defect (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hn : defect r D = n) : IsLeast {N | Stab r D N} (n * (⌈r⌉₊ + 1))

theorem staircase_level (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) (hn : defect r D = n)
    (hm : 1 ≤ m) (hmn : m ≤ n) (h : m * (⌈r⌉₊ + 1) ≤ N) (h' : N < (m + 1) * (⌈r⌉₊ + 1)) :
    locus r D N = {s : ℝ | ∃ j : ℕ, j + 2 ≤ ⌈r⌉₊ ∧ s = j * D} ∪
      Set.Icc (((⌈r⌉₊ : ℝ) - 1) * D) (⌈r⌉₊ * D - m + 1) ∪
      {s : ℝ | ∃ j : ℕ, j + 2 ≤ m ∧ s = ⌈r⌉₊ * D - j}

theorem erosion_event (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) (hn : defect r D = n)
    (hm : 2 ≤ m) (hmn : m ≤ n) :
    locus r D (m * (⌈r⌉₊ + 1)) = locus r D (m * (⌈r⌉₊ + 1) - 1) \
        Set.Ioo (⌈r⌉₊ * D - m + 1) (⌈r⌉₊ * D - m + 2) ∧
      Set.Ioo (⌈r⌉₊ * D - m + 1) (⌈r⌉₊ * D - m + 2) ⊆ locus r D (m * (⌈r⌉₊ + 1) - 1) ∧
      locus r D (m * (⌈r⌉₊ + 1)) ∩ Set.Ioo (⌈r⌉₊ * D - m + 1) (⌈r⌉₊ * D - m + 3) =
        {⌈r⌉₊ * D - m + 2}
```

## Theorem 10.8, rational steps stabilize

A finite `N₀` with `W_N = W_∞` for `N ≥ N₀`, eq. (109); for nonintegral `r > 0` the locus is a finite union of closed intervals and points in `[0, D⌈r⌉]` with endpoints in `b⁻¹ℤ`.

```lean
-- Stabilize.lean
def Stab (r D : ℝ) (N : ℕ) : Prop := ∀ M, N ≤ M → locus r D M = locusInf r D

theorem rational_stab (hD : 0 < D) (hq : ∃ q : ℚ, D = q) (r : ℝ) :
    ∃ N₀, ∀ N, N₀ ≤ N → locus r D N = locusInf r D
```

```lean
-- RationalStep.lean
theorem locusInf_rat_structure (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    ∃ (m n : ℤ) (F : Finset ℝ), m ≤ n ∧ (∀ y ∈ F, ∃ l : ℤ, y = l / b) ∧
      locusInf r ((a : ℝ) / b) = Set.Icc ((m : ℝ) / b) ((n : ℝ) / b) ∪ F ∧
      locusInf r ((a : ℝ) / b) ⊆ Set.Icc 0 ((a : ℝ) / b * ⌈r⌉₊)
```

## Corollary 10.9, finite certificate

Finitely many partitions decide `W_∞`, eq. (110).

```lean
-- Stabilize.lean
theorem finite_certificate (hD : 0 < D) (hq : ∃ q : ℚ, D = q) (r : ℝ) :
    ∃ F : Finset YoungDiagram, locusInf r D = ⋂ μ ∈ F, {s | 0 ≤ pivot r D μ s}
```

## Corollary 10.10, the stabilization degree is self-dual

`N₀(-rD, 4/d) = N₀(r,d)` whenever either side is defined, eq. (111).

```lean
-- Stabilize.lean
theorem stab_transpose (hD : 0 < D) : Stab (-(r * D)) (1 / D) N ↔ Stab r D N

theorem leastCutoff_transpose (hD : 0 < D) :
    IsLeast {N | Stab (-(r * D)) (1 / D) N} N ↔ IsLeast {N | Stab r D N} N
```

## Theorem 10.11, rectangles decide every locus

`s ∈ W_N` if and only if every cell with `ij ≤ N` and root strictly between `rD` and `s` dominates a cell with root `rD` or `s`; `W_N` is the intersection over the rectangles with `ij ≤ N`; the same for `W_∞`.

```lean
-- Rectangles.lean
theorem mem_locus_iff (hD : 0 < D) :
    s ∈ locus r D N ↔ ∀ c, area c ≤ N → root D c ∈ Set.uIoo (r * D) s →
      ∃ c₀ ≤ c, root D c₀ = r * D ∨ root D c₀ = s

theorem locus_eq_iInter_rect (hD : 0 < D) :
    locus r D N = ⋂ c : {c : ℕ × ℕ // area c ≤ N}, {s | 0 ≤ pivot r D (rect c.1) s}

theorem mem_locusInf_iff (hD : 0 < D) :
    s ∈ locusInf r D ↔ ∀ c, root D c ∈ Set.uIoo (r * D) s →
      ∃ c₀ ≤ c, root D c₀ = r * D ∨ root D c₀ = s

theorem locusInf_eq_iInter_rect (hD : 0 < D) :
    locusInf r D = ⋂ c : ℕ × ℕ, {s | 0 ≤ pivot r D (rect c) s}
```

## Theorem 10.12, the exact all-degree locus and the least cutoff

`W_∞ = R₋ ∪ [e₋,e₊] ∪ R₊`; (i) the least cutoff is the larger of `ij` at the least cells with roots `e₊` and `e₋`; (ii) the bounds for rational `D`; (iii) the irrational case.

```lean
-- ExactLocus.lean
def cellsA (r D : ℝ) : Set (ℕ × ℕ) := {c | r * D < root D c ∧ ∀ c₀, root D c₀ = r * D → c.2 < c₀.2}

def cellsB (r D : ℝ) : Set (ℕ × ℕ) := {c | root D c < r * D ∧ ∀ c₀, root D c₀ = r * D → c.1 < c₀.1}

noncomputable def ePlus (r D : ℝ) : EReal := ⨅ c ∈ cellsA r D, (root D c : EReal)

noncomputable def eMinus (r D : ℝ) : EReal := ⨆ c ∈ cellsB r D, (root D c : EReal)

def recPlus (r D : ℝ) : Set ℝ :=
  {s | ∃ c ∈ cellsA r D, root D c = s ∧ ∀ c' ∈ cellsA r D, c'.1 < c.1 → ¬ root D c' < root D c}

def recMinus (r D : ℝ) : Set ℝ :=
  {s | ∃ c ∈ cellsB r D, root D c = s ∧ ∀ c' ∈ cellsB r D, c'.2 < c.2 → ¬ root D c < root D c'}

theorem locusInf_eq (hD : 0 < D) (r : ℝ) : locusInf r D =
    recMinus r D ∪ {s : ℝ | eMinus r D ≤ s ∧ (s : EReal) ≤ ePlus r D} ∪ recPlus r D

lemma le_ePlus (r D : ℝ) : ((r * D : ℝ) : EReal) ≤ ePlus r D

lemma eMinus_le (r D : ℝ) : eMinus r D ≤ ((r * D : ℝ) : EReal)
```

```lean
-- Stabilize.lean
def cellsEPlus (r D : ℝ) : Set (ℕ × ℕ) := {c | (root D c : EReal) = ePlus r D}

def cellsEMinus (r D : ℝ) : Set (ℕ × ℕ) := {c | (root D c : EReal) = eMinus r D}

theorem ePlus_attained (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D)
    (hA : ePlus r D ≠ ⊤) : ∃ c ∈ cellsA r D, (root D c : EReal) = ePlus r D

theorem eMinus_attained (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D)
    (hB : eMinus r D ≠ ⊥) : ∃ c ∈ cellsB r D, (root D c : EReal) = eMinus r D

theorem exists_cornerPlus (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D)
    (hA : (cellsA r D).Nonempty) : ∃ c, IsLeast (cellsEPlus r D) c

theorem exists_cornerMinus (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D)
    (hB : (cellsB r D).Nonempty) : ∃ c, IsLeast (cellsEMinus r D) c

theorem stab_iff (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D) :
    Stab r D N ↔ (∀ c, IsLeast (cellsEPlus r D) c → area c ≤ N) ∧
      ∀ c, IsLeast (cellsEMinus r D) c → area c ≤ N

theorem leastCutoff_eq_max (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D)
    (hc : IsLeast (cellsEPlus r D) c) (hc' : IsLeast (cellsEMinus r D) c') :
    IsLeast {N | Stab r D N} (max (area c) (area c'))

theorem leastCutoff_eq_plus (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D)
    (hc : IsLeast (cellsEPlus r D) c) (hB : eMinus r D = ⊥) :
    IsLeast {N | Stab r D N} (area c)

theorem leastCutoff_eq_minus (hD : 0 < D) (h : (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D)
    (hc : IsLeast (cellsEMinus r D) c) (hA : ePlus r D = ⊤) :
    IsLeast {N | Stab r D N} (area c)

theorem cellsA_or_cellsB_nonempty (hD : 0 < D) (hr : r ≠ 0) :
    (cellsA r D).Nonempty ∨ (cellsB r D).Nonempty
```

```lean
-- RationalStep.lean
theorem zero_le_eMinus (hD : 0 < D) (hr : 0 < r) : 0 ≤ eMinus r D

theorem ePlus_le_cap (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    ePlus r D ≤ ((⌈r⌉₊ * D : ℝ) : EReal)

theorem stab_rat (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m) :
    Stab r ((a : ℝ) / b) (a * (⌈r⌉₊ + b))

theorem ePlus_rat (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (har : ¬ ∃ m : ℤ, a * r = m) :
    ePlus r ((a : ℝ) / b) = (((⌈a * r⌉ : ℝ) / b : ℝ) : EReal)

theorem eMinus_rat (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (har : ¬ ∃ m : ℤ, a * r = m) :
    eMinus r ((a : ℝ) / b) = (((⌊a * r⌋ : ℝ) / b : ℝ) : EReal)
```

```lean
-- IrrationalStep.lean
theorem irrational_step (hD : 0 < D) (h : Irrational D) (hx : r * D ∉ contentSet D) :
    (eMinus r D = ((r * D : ℝ) : EReal) ∧ ePlus r D = ((r * D : ℝ) : EReal)) ∧
    ((recPlus r D).Infinite ∧ ∀ y, AccPt y (𝓟 (recPlus r D)) ↔ y = r * D) ∧
    ((recMinus r D).Infinite ∧ ∀ y, AccPt y (𝓟 (recMinus r D)) ↔ y = r * D) ∧
    (∀ N, ¬ Stab r D N) ∧ (∀ N, locus r D N ∈ 𝓝 (r * D)) ∧
    ∀ u v, u < v → ¬ Set.Ioo u v ⊆ locusInf r D
```

## Corollary 10.13, when the locus stabilizes

The loci are eventually constant if and only if `D` is rational or `rD ∈ Λ_D`.

```lean
-- IrrationalStep.lean
lemma eventually_const_iff (r D : ℝ) :
    (∃ N₀, ∀ N, N₀ ≤ N → locus r D N = locus r D N₀) ↔ ∃ N, Stab r D N

theorem eventually_const_iff_rational (hD : 0 < D) (r : ℝ) :
    (∃ N₀, ∀ N, N₀ ≤ N → locus r D N = locus r D N₀) ↔
      (∃ q : ℚ, D = q) ∨ r * D ∈ contentSet D
```

## Corollary 10.14, integral step and nonintegral defect

The locus, and `N₀ = (k+1) min(⌈ν⌉+1, D)`.

```lean
-- IntegralStep.lean
theorem locusInf_integral_step (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hν : ∀ m : ℤ, defect r D ≠ m) : locusInf r D =
      {s : ℝ | ∃ j : ℕ, j < ⌈r⌉₊ ∧ s = j * D} ∪ Set.Icc (⌊r * D⌋ : ℝ) (⌊r * D⌋ + 1) ∪
      {s : ℝ | ∃ m : ℤ, ⌊r * D⌋ + 1 < m ∧ m ≤ ⌈r⌉₊ * D ∧ s = m}

theorem leastCutoff_integral_step (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hν : ∀ m : ℤ, defect r D ≠ m) : IsLeast {N | Stab r D N}
      ((⌈r⌉₊ + 1) * min (⌈defect r D⌉₊ + 1) D)
```

## Table 3 and the examples of Sections 9 to 11

The rows of the table of all-degree loci and least cutoffs, Remark 10.1 (`r = 3/2`, `d = 10`), the loci at `d = 8`, eq. (108), the pivot (99) and the signs of the pivots at `(3/2, 8)` for `|λ| ≤ 6`, the loci at negative rank, eqs. (115), (116), and the negative pivot (117).

```lean
-- Examples.lean
theorem locus_three_half_six :
    locusInf (3 / 2) 3 = {0} ∪ {3} ∪ Set.Icc 4 5 ∪ {6} ∧ IsLeast {N | Stab (3 / 2) 3 N} 9

theorem locus_three_half_ten :
    locusInf (3 / 2) 5 = {0} ∪ {5} ∪ Set.Icc 7 8 ∪ {9} ∪ {10} ∧
      IsLeast {N | Stab (3 / 2) 5 N} 12

theorem locus_first_chamber_eight (hr : 0 < r) (hr1 : r * 4 < 1) :
    locusInf r 4 = Set.Icc 0 1 ∪ {2} ∪ {3} ∪ {4} ∧ IsLeast {N | Stab r 4 N} 8

theorem locus_sixth_eight :
    locusInf (1 / 6) 4 = Set.Icc 0 1 ∪ {2} ∪ {3} ∪ {4} ∧ IsLeast {N | Stab (1 / 6) 4 N} 8

theorem locus_three_quarter_four :
    locusInf (3 / 4) 2 = {0} ∪ Set.Icc 1 2 ∧ IsLeast {N | Stab (3 / 4) 2 N} 4

theorem locus_neg_three_half_one :
    locusInf (-3 / 2) (1 / 2) = Set.Icc (-1) (-1 / 2) ∪ {0} ∧
      IsLeast {N | Stab (-3 / 2) (1 / 2) N} 4

theorem locus_three_half_three :
    locusInf (3 / 2) (3 / 2) = {0} ∪ {3 / 2} ∪ Set.Icc 2 (5 / 2) ∪ {3} ∧
      IsLeast {N | Stab (3 / 2) (3 / 2) N} 12

theorem locus_albert : locusInf (1 / 2) 4 = Set.Icc 0 3 ∪ {4} ∧
    locusInf (1 / 4) 4 = Set.Icc 0 2 ∪ {3, 4}

theorem pivot_222 (s : ℝ) : cellPoly 4 (rect (2, 1)) s =
      s * (s + 1) * (s - 3) * (s - 4) * (s - 7) * (s - 8) ∧
    (s ∈ Set.Icc 4 8 → (pivot (3 / 2) 4 (rect (2, 1)) s < 0 ↔ s ∈ Set.Ioo 7 8))

theorem locusInf_negative_rank {n : ℕ} (hD : 0 < D) (hr : 0 < r) (hr' : ∀ m : ℤ, r ≠ m)
    (hn : defect r D = n) : locusInf (-(r * D)) (1 / D) =
      {s : ℝ | ∃ j : ℕ, j < ⌊r⌋₊ ∧ s = -j} ∪ Set.Icc (-r - 1 / D) (-⌊r⌋₊) ∪
      {s : ℝ | ∃ l : ℕ, 2 ≤ l ∧ l ≤ n ∧ s = -r - l / D}

theorem negative_grid (hD : 0 < D) (ρ : ℝ) {j : ℕ} (hj : j ≤ ⌈-(ρ * D)⌉₊) :
    -(j : ℝ) ∈ locusInf ρ D

theorem neg_witness : cellPoly (1 / 2) (rect (1, 1)) (-3 / 2 * (1 / 2)) < 0 ∧
    0 < cellPoly (1 / 2) (rect (1, 1)) (-3 / 8) ∧
      pivot (-3 / 2) (1 / 2) (rect (1, 1)) (-3 / 8) < 0

theorem cellPoly_222_neg_iff (s : ℝ) : cellPoly 4 (rect (2, 1)) s < 0 ↔
    s ∈ Set.Ioo (-1) 0 ∪ Set.Ioo 3 4 ∪ Set.Ioo 7 8

theorem inertia_222 {μ : YoungDiagram} (hμ : μ.card ≤ 6) :
    (∀ s ∈ Set.Ioo (7 : ℝ) 8, (pivot (3 / 2) 4 μ s < 0 ↔ μ = rect (2, 1)) ∧
      pivot (3 / 2) 4 μ s ≠ 0) ∧ (pivot (3 / 2) 4 μ 7 = 0 ↔ μ = rect (2, 1))
```

## Theorem 11.1, conjugation

`F_{λ',1/D}(-y/D) = (-1/D)^{|λ|} F_{λ,D}(y)`, eq. (112); the pivots have equal signs; `W_N(-rD, 4/d) = -D⁻¹ W_N(r,d)`, eq. (113), and the same for `W_∞`; the correspondence is an involution.

```lean
-- Duality.lean
theorem cellPoly_transpose (hD : 0 < D) (μ : YoungDiagram) (y : ℝ) :
    cellPoly (1 / D) μ.transpose (-y / D) = (-1 / D) ^ μ.card * cellPoly D μ y

theorem pivot_transpose (hD : 0 < D) (r : ℝ) (μ : YoungDiagram) (s : ℝ) :
    pivot (-(r * D)) (1 / D) μ.transpose (-s / D) =
      hook D μ / hook (1 / D) μ.transpose * pivot r D μ s

theorem locus_transpose (hD : 0 < D) (r : ℝ) (N : ℕ) :
    locus (-(r * D)) (1 / D) N = (fun s => -s / D) '' locus r D N

theorem locusInf_transpose (hD : 0 < D) (r : ℝ) :
    locusInf (-(r * D)) (1 / D) = (fun s => -s / D) '' locusInf r D

theorem transpose_involution (hD : 0 < D) (r : ℝ) :
    -(-(r * D) * (1 / D)) = r ∧ 1 / (1 / D) = D
```

## Eqs. (61), (65), (112), (114) for complex r and s

The paper says that the polynomial identities of Part II hold for complex `r` and `s`. `pivotC` is the pivot for complex parameters. The Gram determinant, the two formulas for the pivots and the conjugation formulas are proved for it.

```lean
-- ComplexParameters.lean
noncomputable def pivotC (r : ℂ) (D : ℝ) (μ : YoungDiagram) (s : ℂ) : ℂ :=
  cellPolyC D μ (r * D) * cellPolyC D μ s / (D ^ μ.card * hook D μ : ℝ)

theorem pivotC_ofReal (r D s : ℝ) (μ : YoungDiagram) :
    pivotC r D μ s = (pivot r D μ s : ℝ)

theorem det_gramC (N : ℕ) (r : ℂ) (D : ℝ) (s : ℂ) :
    (Matrix.diagonal fun μ : Diag N => pivotC r D μ.1 s).det = gramConst N D *
      ∏ c ∈ allCells N, (r * D - root D c) ^ cellMult N c * (s - root D c) ^ cellMult N c

noncomputable def genPochC (θ : ℝ) (μ : YoungDiagram) (z : ℂ) : ℂ :=
  ∏ c ∈ μ.cells, (z + c.2 - c.1 * θ)

noncomputable def zWeightC (z z' : ℂ) (θ : ℝ) (μ : YoungDiagram) : ℂ :=
  μ.card.factorial * genPochC θ μ z * genPochC θ μ z' /
    ((ascPochhammer ℂ μ.card).eval (z * z' / θ) * hookBO θ μ * hookBO' θ μ)

theorem pivotC_eq_genPoch (hD : 0 < D) (r s : ℂ) (μ : YoungDiagram) :
    pivotC r D μ s = genPochC D μ (r * D) * genPochC D μ s / hookBO' D μ

theorem pivotC_eq_zWeight (hD : 0 < D) (r s : ℂ) (μ : YoungDiagram)
    (h : (ascPochhammer ℂ μ.card).eval (r * s) ≠ 0) :
    pivotC r D μ s = (ascPochhammer ℂ μ.card).eval (r * s) * hookBO D μ / μ.card.factorial *
      zWeightC (r * D) s D μ

theorem cellPolyC_transpose (hD : 0 < D) (μ : YoungDiagram) (y : ℂ) :
    cellPolyC (1 / D) μ.transpose (-y / D) = (-1 / D) ^ μ.card * cellPolyC D μ y

theorem pivotC_transpose (hD : 0 < D) (r : ℂ) (μ : YoungDiagram) (s : ℂ) :
    pivotC (-(r * D)) (1 / D) μ.transpose (-s / D) =
      (hook D μ / hook (1 / D) μ.transpose : ℝ) * pivotC r D μ s
```

## Proposition 11.2, rank zero

`π_λ(s) = 0` for `λ ≠ ∅` and all `s`, eq. (118), and every real `s` lies in every locus.

```lean
-- Duality.lean
theorem cellPoly_zero (h : μ ≠ ⊥) : cellPoly D μ 0 = 0

theorem pivot_rank_zero (h : μ ≠ ⊥) (s : ℝ) : pivot 0 D μ s = 0

theorem pivot_bot (r D s : ℝ) : pivot r D ⊥ s = 1

theorem locus_rank_zero (D : ℝ) (N : ℕ) : locus 0 D N = Set.univ

theorem locusInf_rank_zero (D : ℝ) : locusInf 0 D = Set.univ
```

## Corollary 12.1, three separate properties

For `r ∉ ℤ_{≥0}`: (i) `𝒢_D(r,·)` is meromorphic; (ii) there is no polynomial Bernstein--Sato datum; (iii) the pairing is positive semidefinite at `s = rD` at every cutoff, and definite if `rD ∉ Λ_D`; otherwise the null modes are the rank-null partitions.

```lean
-- Symbol.lean
theorem symbol_meromorphic_snd (hh : 0 < h) (r s : ℂ) : MeromorphicAt (symbol h r) s
```

```lean
-- ShiftQuotient.lean
theorem no_bernstein_datum (hh : 0 < h) {r : ℝ} (hr : ∀ N : ℕ, r ≠ N) (b : ℂ[X]) {a c β : ℂ}
    (ha : a ≠ 0) (hc : c ≠ 0) :
    ¬ (fun u => b.eval u) =ᶠ[codiscrete ℂ] fun u => c * shiftQ h r (a * u + β)
```

```lean
-- Pairing.lean
theorem balanced_semidefinite (hD : 0 < D) (r : ℝ) (v : V) : 0 ≤ pairing P r D (r * D) v v

theorem balanced_definite (hD : 0 < D) (h : r * D ∉ contentSet D) {v : V} (hv : v ≠ 0) :
    0 < pairing P r D (r * D) v v

theorem balanced_null (hD : 0 < D) (hc : IsLeast {c | root D c = r * D} c₀) :
    (∀ μ, pivot r D μ (r * D) = 0 ↔ rect c₀ ≤ μ) ∧
      (∀ μ, ¬ rect c₀ ≤ μ → 0 < pivot r D μ (r * D)) ∧
      LinearMap.ker (pairing P r D (r * D)) = Submodule.span ℝ (P '' {μ | rect c₀ ≤ μ.1}) ∧
      (LinearMap.ker (pairing P r D (r * D)) ≠ ⊥ ↔ area c₀ ≤ N)
```

```lean
-- ExactLocus.lean
theorem balanced_mem (hD : 0 < D) (r : ℝ) : r * D ∈ locusInf r D
```

## Jack polynomials

`P_λ` in `n` variables is `m_λ` plus a combination of the `m_μ` with `μ < λ` in the dominance order, and it is orthogonal to these `m_μ` for the scalar product `∫ P(z) conj(Q(z)) ∏_{i<j} |z_i - z_j|^{2D} dz` over the torus. `existsUnique_isJack` says that there is exactly one such polynomial. `torusBilin` is the scalar product as a real bilinear form.

```lean
-- TorusForm.lean
noncomputable def haarT (n : ℕ) : Measure (Fin n → UnitAddCircle) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

noncomputable def torusPt (θ : Fin n → UnitAddCircle) (i : Fin n) : ℂ := AddCircle.toCircle (θ i)

def pairs (n : ℕ) : Finset (Fin n × Fin n) := univ.filter fun p => p.1 < p.2

noncomputable def torusWeight (D : ℝ) (θ : Fin n → UnitAddCircle) : ℝ :=
  ∏ p ∈ pairs n, ‖torusPt θ p.1 - torusPt θ p.2‖ ^ (2 * D)

noncomputable def torusForm (D : ℝ) (P Q : MvPolynomial (Fin n) ℝ) : ℂ :=
  ∫ θ, aeval (torusPt θ) P * starRingEnd ℂ (aeval (torusPt θ) Q) * torusWeight D θ ∂haarT n

lemma torusForm_re (D : ℝ) (P Q : MvPolynomial (Fin n) ℝ) :
    ((torusForm D P Q).re : ℂ) = torusForm D P Q

lemma torusBilin_apply (hD : 0 < D) (P Q : MvPolynomial (Fin n) ℝ) :
    torusBilin hD n P Q = (torusForm D P Q).re

theorem torusBilin_definite (hD : 0 < D) {P : MvPolynomial (Fin n) ℝ}
    (h : torusBilin hD n P P = 0) : P = 0
```

```lean
-- JackPolynomials.lean
def expo (n : ℕ) (μ : YoungDiagram) (i : Fin n) : ℕ := μ.rowLen i

def orbit (n : ℕ) (μ : YoungDiagram) : Finset (Fin n → ℕ) :=
  univ.image fun σ : Equiv.Perm (Fin n) => expo n μ ∘ σ

noncomputable def mSym (n : ℕ) (μ : YoungDiagram) : MvPolynomial (Fin n) ℝ :=
  if μ.colLen 0 ≤ n then ∑ b ∈ orbit n μ, ∏ i, X i ^ b i else 0

def Dom (ν μ : YoungDiagram) : Prop :=
  ν.card = μ.card ∧ ∀ k, ∑ i ∈ range k, ν.rowLen i ≤ ∑ i ∈ range k, μ.rowLen i

noncomputable def lowerSet (n : ℕ) (μ : YoungDiagram) : Finset YoungDiagram :=
  (finite_card_le μ.card).toFinset.filter fun ν => ν.colLen 0 ≤ n ∧ Dom ν μ ∧ ν ≠ μ

structure IsJack (D : ℝ) (n : ℕ) (μ : YoungDiagram) (P : MvPolynomial (Fin n) ℝ) : Prop where
  /-- `P = m_μ + ∑_{ν < μ} c_ν m_ν` in the dominance order. -/
  triangular : ∃ c : YoungDiagram → ℝ, P = mSym n μ + ∑ ν ∈ lowerSet n μ, c ν • mSym n ν
  /-- `P` is orthogonal to `m_ν` for `ν < μ`. -/
  orthogonal : ∀ ν ∈ lowerSet n μ, torusForm D P (mSym n ν) = 0

theorem existsUnique_isJack (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) : ∃! P, IsJack D n μ P

noncomputable def jackPoly (D : ℝ) (n : ℕ) (μ : YoungDiagram) : MvPolynomial (Fin n) ℝ :=
  Classical.epsilon (IsJack D n μ)

noncomputable def jack (D : ℝ) (n : ℕ) (μ : YoungDiagram) (x : Fin n → ℂ) : ℂ :=
  aeval x (jackPoly D n μ)

theorem isSymmetric_jackPoly (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) :
    (jackPoly D n μ).IsSymmetric

lemma isHomogeneous_jackPoly (hD : 0 < D) (n : ℕ) (μ : YoungDiagram) :
    (jackPoly D n μ).IsHomogeneous μ.card

lemma jackPoly_eq_zero (hD : 0 < D) (h : n < μ.colLen 0) : jackPoly D n μ = 0

theorem jack_independent (hD : 0 < D) (n : ℕ) (F : Finset YoungDiagram) (c : YoungDiagram → ℂ)
    (hF : ∀ μ ∈ F, μ.colLen 0 ≤ n) (h : ∀ x, ∑ μ ∈ F, c μ * jack D n μ x = 0) :
    ∀ μ ∈ F, c μ = 0
```

## Theorem 12.2, the all-degree kernel

The series `B_{r,s}(x,y) = ∑_{λ∈𝒮} P_λ(x) P_λ(y)/π_λ(s)` converges absolutely and locally uniformly on `ℂⁿ × ℂⁿ`. `B_{r,s}(x, ȳ)` is the reproducing kernel of the Hilbert space of all `∑ c_λ P_λ` with `∑ |c_λ|² π_λ(s) < ∞`, and these functions are symmetric and entire. If the pivots up to degree `N` are positive, `B_{N,r,s}` reproduces the span of the `P_λ` with `|λ| ≤ N`, `ℓ(λ) ≤ n`. `inv_pivot_le` and `exists_jack_le` are the first two steps of the proof. The theorems on `JackSpace` have the hypothesis `D > 0` as the instance `Fact (0 < D)`, which is not printed below.

```lean
-- PivotGrowth.lean
theorem inv_pivot_le (hD : 0 < D) (r s : ℝ) (n : ℕ) : ∃ (C : ℝ) (A : ℕ), 0 < C ∧
    ∀ μ : YoungDiagram, μ.colLen 0 ≤ n → 0 < pivot r D μ s →
      1 / pivot r D μ s ≤ C * ((μ.card : ℝ) + 1) ^ A / ∏ i ∈ range n, (μ.rowLen i).factorial
```

```lean
-- JackPolynomials.lean
theorem exists_jack_le (hD : 0 < D) (n : ℕ) : ∃ (C : ℝ) (A : ℕ), 0 < C ∧
    ∀ (μ : YoungDiagram) (ρ : ℝ) (x : Fin n → ℂ), 0 ≤ ρ → (∀ i, ‖x i‖ ≤ ρ) →
      ‖jack D n μ x‖ ≤ C * ((μ.card : ℝ) + 1) ^ A * ρ ^ μ.card
```

```lean
-- TorusForm.lean
theorem exists_coeff_le (hD : 0 < D) (n : ℕ) : ∃ (A : ℕ) (C : ℝ), 0 < C ∧
    ∀ (P : MvPolynomial (Fin n) ℝ) (ε : ℝ), 0 < ε → ∀ b,
      |P.coeff b| ≤ ((P.totalDegree : ℝ) + A + 1) ^ A *
        ((ε + C * torusBilin hD n P P / ε) / 2)
```

```lean
-- EntireKernel.lean
abbrev Modes (r D s : ℝ) (n : ℕ) : Type :=
  {μ : YoungDiagram // μ.colLen 0 ≤ n ∧ 0 < pivot r D μ s}

noncomputable def kernelTerm (r D s : ℝ) (n : ℕ) (μ : YoungDiagram) (x y : Fin n → ℂ) : ℂ :=
  jack D n μ x * jack D n μ y / (pivot r D μ s : ℝ)

noncomputable def entireKernel (r D s : ℝ) (n : ℕ) (x y : Fin n → ℂ) : ℂ :=
  ∑' μ : Modes r D s n, kernelTerm r D s n μ.1 x y

theorem entireKernel_converges (hD : 0 < D) (r s : ℝ) (n : ℕ) :
    (∀ ρ : ℝ, ∃ u : Modes r D s n → ℝ, Summable u ∧ ∀ (μ : Modes r D s n) (x y : Fin n → ℂ),
      (∀ i, ‖x i‖ ≤ ρ) → (∀ i, ‖y i‖ ≤ ρ) → ‖kernelTerm r D s n μ.1 x y‖ ≤ u μ) ∧
    TendstoLocallyUniformly
      (fun (F : Finset (Modes r D s n)) (p : (Fin n → ℂ) × (Fin n → ℂ)) =>
        ∑ μ ∈ F, kernelTerm r D s n μ.1 p.1 p.2)
      (fun p => entireKernel r D s n p.1 p.2) atTop

abbrev JackSpace (r D s : ℝ) (n : ℕ) : Type := lp (fun _ : Modes r D s n => ℂ) 2

-- assumes [Fact (0 < D)]
noncomputable def toFun (f : JackSpace r D s n) : (Fin n → ℂ) → ℂ := RKHS.coeCLM ℂ f

-- assumes [Fact (0 < D)]
theorem jackSpace_range : Set.range (toFun : JackSpace r D s n → (Fin n → ℂ) → ℂ) =
    {g | ∃ c : Modes r D s n → ℂ, (Summable fun μ => ‖c μ‖ ^ 2 * pivot r D μ.1 s) ∧
      ∀ x, HasSum (fun μ => c μ * jack D n μ.1 x) (g x)}

-- assumes [Fact (0 < D)]
theorem jackSpace_norm (f : JackSpace r D s n) {c : Modes r D s n → ℂ}
    (hc : Summable fun μ => ‖c μ‖ ^ 2 * pivot r D μ.1 s)
    (hf : ∀ x, HasSum (fun μ => c μ * jack D n μ.1 x) (toFun f x)) :
    (∀ μ, c μ = f μ / (Real.sqrt (pivot r D μ.1 s) : ℝ)) ∧
      ‖f‖ ^ 2 = ∑' μ, ‖c μ‖ ^ 2 * pivot r D μ.1 s

-- assumes [Fact (0 < D)]
theorem jackSpace_kernel (x y : Fin n → ℂ) : RKHS.kernel (JackSpace r D s n) x y =
    entireKernel r D s n x (fun i => starRingEnd ℂ (y i)) • ContinuousLinearMap.id ℂ ℂ

-- assumes [Fact (0 < D)]
theorem jackSpace_symmetric (f : JackSpace r D s n) (e : Equiv.Perm (Fin n)) (x : Fin n → ℂ) :
    toFun f (x ∘ e) = toFun f x

-- assumes [Fact (0 < D)]
theorem jackSpace_differentiable (f : JackSpace r D s n) :
    Differentiable ℂ (toFun f)

def lowDegree (r D s : ℝ) (n N : ℕ) : Submodule ℂ (JackSpace r D s n) where
  carrier := {f | ∀ μ : Modes r D s n, N < μ.1.card → f μ = 0}
  add_mem' := fun {f g} hf hg μ hμ => by
    rw [lp.coeFn_add, Pi.add_apply, hf μ hμ, hg μ hμ, add_zero]
  zero_mem' := fun μ _ => by rw [lp.coeFn_zero, Pi.zero_apply]
  smul_mem' := fun c f hf μ hμ => by
    rw [lp.coeFn_smul, Pi.smul_apply, hf μ hμ, smul_zero]

-- assumes [Fact (0 < D)]
theorem truncKernel_reproducing {N : ℕ} (hpos : ∀ μ : YoungDiagram, μ.card ≤ N → 0 < pivot r D μ s)
    (y : Fin n → ℂ) : ∃ K ∈ lowDegree r D s n N,
      (∀ x, toFun K x = truncKernel r D s n N x fun i => starRingEnd ℂ (y i)) ∧
        ∀ f ∈ lowDegree r D s n N, inner ℂ K f = toFun f y

-- assumes [Fact (0 < D)]
theorem lowDegree_eq_span {N : ℕ} (hpos : ∀ μ : YoungDiagram, μ.card ≤ N → 0 < pivot r D μ s) :
    (toFun : JackSpace r D s n → (Fin n → ℂ) → ℂ) '' (lowDegree r D s n N) =
      Submodule.span ℂ {g | ∃ μ : YoungDiagram, μ.card ≤ N ∧ μ.colLen 0 ≤ n ∧ g = jack D n μ}
```

## Theorem 12.3, the last two sentences

If `r ≠ 0` and `s ∈ W_∞(r,d)`, `s ≠ 0`, then `rs > 0`. If `rs = 0`, then `π_λ(s)` is 1 for the empty partition and 0 for all others, which are the moments for `ρ = 0`. The measure of the theorem is in the library `JackFunctions`.

```lean
-- Pairing.lean
theorem pivot_one_box (hD : 0 < D) (r s : ℝ) : pivot r D (rect (0, 0)) s = r * s

theorem mul_pos_of_mem_locusInf (hD : 0 < D) (hr : r ≠ 0) (hs : s ∈ locusInf r D) (h : s ≠ 0) :
    0 < r * s

theorem pivot_of_mul_eq_zero (h : r * s = 0) (μ : YoungDiagram) [Decidable (μ = ⊥)] :
    pivot r D μ s = if μ = ⊥ then 1 else 0
```

## Section 12.4, the first question, on an L² norm

The paper asks for a positive measure on `ℂⁿ`, or on a space fibered over it, for which the norm of Theorem 12.2 is an `L²` norm. `IsNormMeasure r D s n ν p` says that the norm is the `L²` norm of `ν` for the functions `f ∘ p`, `p : Ω → ℂⁿ`. For `n = 1`, `r > 0` and `s ∈ W_∞(r, d)` such a measure exists if and only if `r ≤ 1` or `s ≤ D`; for nonintegral `r` the condition is `s ≤ D`. `exists_normMeasure_one_iff` has all `r, s > 0`, where the condition reads `min(rD, s) ≤ D`, and `exists_normMeasure_one_iff_locus` has `r < 0` too. For every `n ≥ 1` there is no such measure if `rD` and `s` are both at least `(3n-1)D + 1`. In the other cases with `n ≥ 2` the question stays open. `pivot_block` and `jackPoly_block` treat the partitions `(m^n)`, and `HasHyperMoments.false_of_lt` says that the numbers `(a)_m (b)_m / (c)_m` with `a, b > c > 0` are not the moments of a positive measure.

```lean
-- NormMeasure.lean
def IsNormMeasure (r D s : ℝ) (n : ℕ) [Fact (0 < D)] (ν : Measure Ω) (p : Ω → Fin n → ℂ) : Prop :=
  ∀ f : JackSpace r D s n, MemLp (fun ω => toFun f (p ω)) 2 ν ∧
    ∫ ω, ‖toFun f (p ω)‖ ^ 2 ∂ν = ‖f‖ ^ 2

theorem no_normMeasure_one (hD : 0 < D) (hr : 1 < r) (hs : D < s) (ν : Measure Ω)
    (p : Ω → Fin 1 → ℂ) : ¬ ∀ m : ℕ, Integrable (fun ω => ‖jack D 1 (block 1 m) (p ω)‖ ^ 2) ν ∧
      ∫ ω, ‖jack D 1 (block 1 m) (p ω)‖ ^ 2 ∂ν = pivot r D (block 1 m) s

theorem exists_normMeasure_one [hD : Fact (0 < D)] (hr : 0 < r) (hs : 0 < s)
    (h : min (r * D) s ≤ D) :
    ∃ ν : Measure ℝ, HasMoments ν (fun m => pivot r D (block 1 m) s) ∧
      IsNormMeasure r D s 1 (circleMeasure ν) id

theorem exists_normMeasure_one_iff [hD : Fact (0 < D)] (hr : 0 < r) (hs : 0 < s) :
    List.TFAE [∃ ν : Measure (Fin 1 → ℂ), IsNormMeasure r D s 1 ν id,
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (ν : Measure Ω) (p : Ω → Fin 1 → ℂ),
        IsNormMeasure r D s 1 ν p, min (r * D) s ≤ D]
```

```lean
-- NormMeasureLocus.lean
theorem exists_normMeasure_one_iff_locus [hD : Fact (0 < D)] (hs : s ∈ locusInf r D) :
    List.TFAE [∃ ν : Measure (Fin 1 → ℂ), IsNormMeasure r D s 1 ν id,
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (ν : Measure Ω) (p : Ω → Fin 1 → ℂ),
        IsNormMeasure r D s 1 ν p,
      r * s = 0 ∨ (0 < r ∧ (r ≤ 1 ∨ s ≤ D)) ∨ (r < 0 ∧ (r * D = -1 ∨ s = -1))]

theorem exists_normMeasure_one_iff_nonintegral [hD : Fact (0 < D)] (hr : 0 < r)
    (hr' : ∀ m : ℤ, r ≠ m) (hs : s ∈ locusInf r D) :
    (∃ ν : Measure (Fin 1 → ℂ), IsNormMeasure r D s 1 ν id) ↔ s ≤ D

theorem no_block_moments (hD : 0 < D) (hn : 1 ≤ n) (hr : (3 * n - 1) * D + 1 ≤ r * D)
    (hs : (3 * n - 1) * D + 1 ≤ s) (ν : Measure Ω) (p : Ω → Fin n → ℂ) :
    ¬ ∀ m ≤ 2, Integrable (fun ω => ‖jack D n (block n m) (p ω)‖ ^ 2) ν ∧
      ∫ ω, ‖jack D n (block n m) (p ω)‖ ^ 2 ∂ν = pivot r D (block n m) s

theorem no_normMeasure [hD : Fact (0 < D)] (hn : 1 ≤ n) (hr : (3 * n - 1) * D + 1 ≤ r * D)
    (hs : (3 * n - 1) * D + 1 ≤ s) (ν : Measure Ω) (p : Ω → Fin n → ℂ) :
    ¬ IsNormMeasure r D s n ν p

theorem no_normMeasure_balanced [hD : Fact (0 < D)] (hn : 1 ≤ n) (hr : 3 * n - 1 + 1 / D ≤ r) :
    r * D ∈ locusInf r D ∧ ∀ (ν : Measure Ω) (p : Ω → Fin n → ℂ),
      ¬ IsNormMeasure r D (r * D) n ν p
```

```lean
-- Blocks.lean
def block (n m : ℕ) : YoungDiagram where
  cells := range n ×ˢ range m
  isLowerSet := fun c c' h hc => by
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hc ⊢
    exact ⟨h.1.trans_lt hc.1, h.2.trans_lt hc.2⟩

theorem jackPoly_block (hD : 0 < D) (n m : ℕ) : jackPoly D n (block n m) = ∏ i, X i ^ m

theorem pivot_block (hD : 0 < D) (r s : ℝ) (n m : ℕ) : pivot r D (block n m) s =
    ∏ i ∈ range n, rising (r * D - i * D) m * rising (s - i * D) m / rising ((i + 1) * D) m
```

```lean
-- MomentProblem.lean
structure HasHyperMoments (ν : Measure Ω) (T : Ω → ℝ) (a b c : ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ T ω
  integrable : ∀ k : ℕ, Integrable (fun ω => T ω ^ k) ν
  pos : ∀ k : ℕ, 0 < ∫ ω, T ω ^ k ∂ν
  step : ∀ k : ℕ, (c + k) * ∫ ω, T ω ^ (k + 1) ∂ν = (a + k) * (b + k) * ∫ ω, T ω ^ k ∂ν

theorem HasHyperMoments.false_of_lt (h : HasHyperMoments ν T a b c) (hc : 0 < c) (ha : c < a)
    (hb : c < b) : False

theorem HasHyperMoments.false_of_neg (h : HasHyperMoments ν T a b c) (hc : 0 < c) (hab : 0 < a * b)
    (hs : a + b ≤ 0) : False
```

```lean
-- MomentMeasure.lean
structure HasMoments (ν : Measure ℝ) (m : ℕ → ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  nonneg : ∀ᵐ t ∂ν, 0 ≤ t
  integrable : ∀ k : ℕ, Integrable (fun t => t ^ k) ν
  moment : ∀ k : ℕ, ∫ t, t ^ k ∂ν = m k

theorem exists_hasMoments {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    ∃ ν : Measure ℝ, HasMoments ν fun k => rising a k * rising b k / rising c k
```

## Section 12.4, the second question, on the measures M_{r,s}

At the retained points `s = jD` the paper identifies the measure of Theorem 12.3 with a Laguerre law in `j` variables, and it asks for the supports and densities at the retained points that are not multiples of `D`. The case `s = jD` is `laguerre_law` in the library `JackFunctions`. Here is the symmetry behind it: the pivot is symmetric in `rD` and `s`, so the pivots at `s = jD` are those of the integral rank `j` at the spectral value `rD`. At the other retained points no support or density is determined.

```lean
-- PivotSymmetry.lean
theorem pivot_symm (hD : 0 < D) (r s : ℝ) (μ : YoungDiagram) :
    pivot r D μ s = pivot (s / D) D μ (r * D)

theorem pivot_symm_grid (r j D : ℝ) (μ : YoungDiagram) :
    pivot r D μ (j * D) = pivot j D μ (r * D)

theorem mem_locusInf_symm (hD : 0 < D) (r s : ℝ) :
    s ∈ locusInf r D ↔ r * D ∈ locusInf (s / D) D

theorem pivot_grid (hD : 0 < D) {r : ℝ} {j : ℕ} (hj : (j : ℝ) - 1 < r) (μ : YoungDiagram) :
    (μ.colLen 0 ≤ j → 0 < pivot r D μ (j * D)) ∧
      (j < μ.colLen 0 → pivot r D μ (j * D) = 0)
```
