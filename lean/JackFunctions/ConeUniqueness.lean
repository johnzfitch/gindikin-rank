/-
"The Barnes--Gindikin Symbol at Fractional Rank", Section 12.3, for the measure at `s = j D`: a law
of `(ω, ρ)` on the Thoma cone is determined by the integrals of the symmetric functions.

`coneMeasure_ext`: two finite measures with `ρ > 0` and with an exponential moment of `ρ` are equal
if they have the same integrals of symmetric functions. The measures do not have to be products.
-/
import JackFunctions.LaguerreModel
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

namespace JackFunctions

open Finset MvPolynomial GindikinRank MeasureTheory

variable {D : ℝ}

lemma ConeMeasure.integrable_coneEval {B : Measure (Thoma × ℝ)} (hB : ConeMeasure B) (hD : 0 < D)
    (f : SymF) : Integrable (fun p => coneEval D p f) B := by
  have := hB.finite
  exact (hB.memLp_coneEval hD f).integrable one_le_two

lemma ConeMeasure.add {P Q : Measure (Thoma × ℝ)} (hP : ConeMeasure P) (hQ : ConeMeasure Q) :
    ConeMeasure (P + Q) := by
  have := hP.finite
  have := hQ.finite
  obtain ⟨δ, hδ, h1⟩ := hP.integrable_pow
  obtain ⟨δ', hδ', h2⟩ := hQ.integrable_pow
  refine ⟨inferInstance, ae_add_measure_iff.2 ⟨hP.pos, hQ.pos⟩, min δ δ' / 2, by positivity, ?_⟩
  have h3 : 0 < min δ δ' := by positivity
  have h4 : |min δ δ' / 2| < min δ δ' := by rw [abs_of_pos (by positivity)]; linarith
  have h5 := h1 _ (h4.trans_le (min_le_left _ _)) 0
  have h6 := h2 _ (h4.trans_le (min_le_right _ _)) 0
  simp only [pow_zero, one_mul] at h5 h6
  exact h5.add_measure h6

/-- **Uniqueness on the Thoma cone.** -/
theorem coneMeasure_ext (hD : 0 < D) {P Q : Measure (Thoma × ℝ)} (hP : ConeMeasure P)
    (hQ : ConeMeasure Q) (h : ∀ f : SymF, ∫ p, coneEval D p f ∂P = ∫ p, coneEval D p f ∂Q) :
    P = Q := by
  have := hP.finite
  have := hQ.finite
  set B := P + Q with hB
  have hPB : P ≤ B := Measure.le_add_right le_rfl
  have hQB : Q ≤ B := Measure.le_add_left le_rfl
  have aP := Measure.absolutelyContinuous_of_le hPB
  have aQ := Measure.absolutelyContinuous_of_le hQB
  set p := P.rnDeriv B
  set q := Q.rnDeriv B
  have h1 : ∀ᵐ x ∂B, p x ≤ 1 := Measure.rnDeriv_le_one_of_le hPB
  have h2 : ∀ᵐ x ∂B, q x ≤ 1 := Measure.rnDeriv_le_one_of_le hQB
  have hm : Measurable fun x => (p x).toReal - (q x).toReal :=
    (Measure.measurable_rnDeriv P B).ennreal_toReal.sub
      (Measure.measurable_rnDeriv Q B).ennreal_toReal
  have h3 : MemLp (fun x => (p x).toReal - (q x).toReal) 2 B := by
    refine MemLp.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [h1, h2] with x hx hx'
    have h4 : (p x).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx)
    have h5 : (q x).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx')
    have h6 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
    have h7 : 0 ≤ (q x).toReal := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have h4 := eq_zero_of_forall_integral_coneEval hD (hP.add hQ) h3 fun f => by
    have h5 : Integrable (fun x => (p x).toReal • coneEval D x f) B :=
      (integrable_rnDeriv_smul_iff aP).2 (hP.integrable_coneEval hD f)
    have h6 : Integrable (fun x => (q x).toReal • coneEval D x f) B :=
      (integrable_rnDeriv_smul_iff aQ).2 (hQ.integrable_coneEval hD f)
    have h7 := integral_sub h5 h6
    rw [integral_rnDeriv_smul aP, integral_rnDeriv_smul aQ, h f, sub_self] at h7
    rw [← h7]
    exact integral_congr_ae (.of_forall fun x => by simp only [smul_eq_mul]; ring)
  have h5 : p =ᵐ[B] q := by
    filter_upwards [h1, h2, h4] with x hx hx' hx''
    refine (ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top ENNReal.one_ne_top hx)
      (ne_top_of_le_ne_top ENNReal.one_ne_top hx')).1 (sub_eq_zero.1 hx'')
  rw [← Measure.withDensity_rnDeriv_eq P B aP, ← Measure.withDensity_rnDeriv_eq Q B aQ]
  exact withDensity_congr_ae h5

end JackFunctions
