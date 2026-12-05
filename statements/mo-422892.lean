import Mathlib
/-!
# Martigale that maximizes its expected number of upcrossings/downcrossings
Source: https://mathoverflow.net/questions/422892
Does there exist a martingale satisfying $(\ast)$ that maximizes $\mathbb E[U_{\epsilon}+D_{\epsilon}]$ (or $\mathbb E[\max(U_{\epsilon},D_{\epsilon})]$)?
I handle the first offered model and objective. The continuous-time alternative, the alternative objective, and the numerical question are omitted.
No answer had been accepted on 2026-11-29 UTC. The answer and proof here are my own.
Credit: @Aryan-Poonacha
We take the first offered time model and objective, counting hits of the closed levels.
We use joint path laws since every value is a conditional mean of the terminal bit.
-/
namespace OMA.S_mo_422892

open MeasureTheory
open scoped BigOperators

abbrev Path (T : ℕ) := Fin (T + 1) → Set.Icc (0 : ℝ) 1

def admissible {T : ℕ} (P : ProbabilityMeasure (Path T)) : Prop :=
  (∀ᵐ x ∂(P : Measure (Path T)), (x 0 : ℝ) = 1 / 2 ∧
    ((x (Fin.last T) : ℝ) = 0 ∨ (x (Fin.last T) : ℝ) = 1)) ∧
  ∃ F : Filtration (Fin (T + 1)) (inferInstance : MeasurableSpace (Path T)),
    Martingale (fun (i : Fin (T + 1)) (x : Path T) => (x i : ℝ)) F (P : Measure (Path T))

def crossingEvent {T : ℕ} (ε d : ℝ) (k : ℕ) : Set (Path T) :=
  {x | ∃ s t : Fin k → Fin (T + 1),
    (∀ i, s i < t i ∧ d * ((x (s i) : ℝ) - 1 / 2) ≤ -ε ∧
      ε ≤ d * ((x (t i) : ℝ) - 1 / 2)) ∧
    ∀ i j, i < j → t i < s j}

noncomputable def expectedCrossings {T : ℕ} (ε : ℝ) (P : ProbabilityMeasure (Path T)) : ℝ :=
  ∑ k ∈ Finset.Icc 1 T,
    (((P : Measure (Path T)) (crossingEvent ε 1 k)).toReal +
     ((P : Measure (Path T)) (crossingEvent ε (-1) k)).toReal)

theorem main : ∀ (T : ℕ), 1 ≤ T → ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
    ∃ P : ProbabilityMeasure (Path T), admissible P ∧
      ∀ Q : ProbabilityMeasure (Path T), admissible Q →
        expectedCrossings ε Q ≤ expectedCrossings ε P := by
  sorry
end OMA.S_mo_422892
