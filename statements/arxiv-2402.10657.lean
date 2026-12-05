import Mathlib

/-!
# Compactness bound from a radial density cap

Håkan Andréasson and Markus Kunze, *Existence of a minimizer to the particle number-Casimir
functional for the Einstein-Vlasov system*, Lemma 9.2.
https://arxiv.org/abs/2402.10657

Write the total and enclosed masses as radial integrals of the nonnegative spatial density.
A uniform cap at or below the critical density bounds twice the enclosed mass divided by
the radius. At the critical cap, equality with one can occur only at twice the total mass.
-/

namespace OMA.S_arxiv_2402_10657

open MeasureTheory Set

noncomputable def enclosedMass (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  4 * Real.pi * (∫ t in 0..r, t ^ 2 * ρ t)

noncomputable def totalMass (ρ : ℝ → ℝ) : ℝ :=
  4 * Real.pi * (∫ t in Ioi (0 : ℝ), t ^ 2 * ρ t)

noncomputable def criticalDensity (M : ℝ) : ℝ :=
  3 / (32 * Real.pi * M ^ 2)

theorem main : ∀ (ρ : ℝ → ℝ)
    (hρ : ∀ r : ℝ, 0 ≤ r → 0 ≤ ρ r)
    (hInt : IntegrableOn (fun t => t ^ 2 * ρ t) (Ioi (0 : ℝ)))
    (hMass : 0 < totalMass ρ),
    let M := totalMass ρ
    let σM := criticalDensity M
    (∀ σ : ℝ, (∀ t : ℝ, 0 ≤ t → ρ t ≤ σ) → σ ≤ σM →
      ∀ r : ℝ, 0 < r → 2 * enclosedMass ρ r / r ≤ (σ / σM) ^ ((1 : ℝ) / 3)) ∧
    (∀ σ : ℝ, (∀ t : ℝ, 0 ≤ t → ρ t ≤ σ) → σ < σM →
      ∀ r : ℝ, 0 < r → 2 * enclosedMass ρ r / r ≤ (σ / σM) ^ ((1 : ℝ) / 3) ∧
        (σ / σM) ^ ((1 : ℝ) / 3) < 1) ∧
    ((∀ t : ℝ, 0 ≤ t → ρ t ≤ σM) → ∀ r : ℝ, 0 < r → 2 * enclosedMass ρ r / r = 1 → r = 2 * M) := by
  sorry

end OMA.S_arxiv_2402_10657
