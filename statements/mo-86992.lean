import Mathlib

/-!
# Infima of conditional densities after disintegration

Source: https://mathoverflow.net/questions/86992
Credit: @jaredwilder

READING CHOICES:
- Question 1 is formalized in its literal pointwise form for the supplied family of density representatives, not as the existence of a jointly measurable modification.
- The open unit interval is a real subtype with its Borel measurable space and restricted Lebesgue measure.
- The disintegration uses a Markov kernel on the interval, with factor coordinate first (y,x), which is equivalent to the question's order (x,y) by the coordinate swap.
- Every conditional measure has the given nonnegative real Borel density on its fiber; withDensity encodes equality of measures.
- P is an arbitrary Borel probability measure; the joint measure is its composition product with the conditional kernel.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_86992

abbrev I := Set.Ioo (0 : ℝ) 1
noncomputable def leb : Measure I :=
  Measure.comap (Subtype.val : I → ℝ) volume

/-- Are the specified conditional density representatives jointly Borel measurable? -/
theorem main : ∀ (P : Measure I) (μ : Measure (I × I)) (κ : Kernel I I)
    (ρ : I → I → ℝ), IsProbabilityMeasure P → IsProbabilityMeasure μ →
    IsMarkovKernel κ → μ = P.compProd κ →
    (∀ y, Measurable (ρ y) ∧ (∀ x, 0 ≤ ρ y x) ∧
      κ y = leb.withDensity (fun x => ENNReal.ofReal (ρ y x))) →
    Measurable (fun z : I × I => ρ z.1 z.2) := by
  sorry

end OMA.S_mo_86992
