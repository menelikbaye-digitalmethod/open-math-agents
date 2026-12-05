import Mathlib

/-!
# Cramer's theorem in Hilbert spaces
Source: https://mathoverflow.net/questions/185793
Credit: @Aryan-Poonacha
The source asks: Does the following theorem (2.1.6 in the lecture notes) still hold?
There was no accepted answer on 2026-11-29. The answer and proof here are my own.
Bati's comment of 2014-10-30 suggests a reference. I omit the supplementary request for a reference.
I read the displayed limits as the usual large-deviation bounds at speed n, as specified by the named theorem.
The real Hilbert space has its norm topology and the stated mean is a Bochner expectation.
Sample sizes are indexed by n+1. Goodness means compactness of every finite rate sublevel.
-/
namespace OMA.S_mo_185793

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable def cumulant {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Measure Ω) (Y : Ω → H) (u : H) : EReal :=
  ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (@inner ℝ H _ u (Y ω))) ∂P)

noncomputable def rate {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Measure Ω) (Y : Ω → H) (x : H) : EReal :=
  ⨆ u : H, ((@inner ℝ H _ u x : ℝ) : EReal) - cumulant P Y u

noncomputable def scaledLog {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Measure Ω) (X : ℕ → Ω → H) (s : Set H) (n : ℕ) : EReal :=
  let k : ℝ := (n : ℝ) + 1
  let p := P {ω | k⁻¹ • (∑ i ∈ Finset.range (n + 1), X i ω) ∈ s}
  if p = 0 then ⊥ else ((Real.log p.toReal / k : ℝ) : EReal)

theorem main :
    ∀ (H Ω : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → H),
        (∀ n, Measurable (X n)) → Integrable (X 0) P →
        iIndepFun X P → (∀ n, IdentDistrib (X n) (X 0) P P) →
        (0 : H) ∈ interior {u : H | cumulant P (X 0) u < ⊤} →
        (∀ c : ℝ, IsCompact {x : H | rate P (X 0) x ≤ (c : EReal)}) ∧
        (∀ s : Set H, MeasurableSet s →
          -sInf (rate P (X 0) '' (interior s)) ≤
            Filter.liminf (scaledLog P X s) Filter.atTop ∧
          Filter.limsup (scaledLog P X s) Filter.atTop ≤
            -sInf (rate P (X 0) '' (closure s))) := by
  sorry

end OMA.S_mo_185793
