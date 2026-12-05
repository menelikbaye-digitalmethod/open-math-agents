import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.InformationTheory.Hamming

/-!
# Exact moments for the union of random Hamming balls

Source: https://mathoverflow.net/questions/102086
Credit: @mythintios

This statement gives an exact mean and variance for the probabilistic part of the question.
It interprets the centers as a fixed number of independent uniform draws, with replacement.
A center drawn twice contributes the same ball to the union. The question also asks about
deterministic bounds, which are outside the scope of these moment formulas.
-/

namespace OMA.S_mo_102086

abbrev Word (q length : ℕ) := Fin length → Fin q

/-- The uniform distribution on ordered samples is the product of the uniform word laws. -/
abbrev Sample (q length draws : ℕ) := Fin draws → Word q length

/-- Count each word covered by at least one sampled center exactly once. -/
def coveredSize {q length draws : ℕ} (radius : ℕ) (centers : Sample q length draws) : ℕ :=
  (Finset.univ.filter fun word : Word q length =>
    ∃ i : Fin draws, hammingDist (centers i) word ≤ radius).card

/-- Expectation for the uniform law on a nonempty finite space, computed in exact rationals. -/
def uniformAverage {α : Type} [Fintype α] (f : α → ℚ) : ℚ :=
  (∑ x : α, f x) / (Fintype.card α : ℚ)

def meanCoverage (q length radius draws : ℕ) : ℚ :=
  uniformAverage fun centers : Sample q length draws => (coveredSize radius centers : ℚ)

def varianceCoverage (q length radius draws : ℕ) : ℚ :=
  uniformAverage fun centers : Sample q length draws =>
    ((coveredSize radius centers : ℚ) - meanCoverage q length radius draws) ^ 2

/-- The number of words at distance `d` from one fixed word. -/
def shellSize (q length d : ℕ) : ℕ :=
  length.choose d * (q - 1) ^ d

def ballVolume (q length radius : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (min length radius + 1), shellSize q length d

/-- Among the `d` differing coordinates, `i` match the first center and `j` match the second.
The larger of the two distances on those coordinates is `d - min i j`. -/
def intersectionVolume (q length radius d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (d + 1),
    ∑ j ∈ Finset.range (d - i + 1),
      if d - min i j ≤ radius then
        d.choose i * (d - i).choose j * (q - 2) ^ (d - i - j) *
          ballVolume q (length - d) (radius - (d - min i j))
      else 0

/-- The exact mean and variance of the number of covered words for independent uniform centers.
The sum for the variance groups ordered pairs of target words by their Hamming distance. -/
theorem main :
    ∀ (q length radius draws : ℕ), 0 < q →
    let N : ℚ := (q ^ length : ℕ)
    let V : ℚ := (ballVolume q length radius : ℕ)
    let miss : ℚ := 1 - V / N
    meanCoverage q length radius draws = N * (1 - miss ^ draws) ∧
      varianceCoverage q length radius draws =
        N * (∑ d ∈ Finset.range (length + 1),
          (shellSize q length d : ℚ) *
            (1 - (2 * V - (intersectionVolume q length radius d : ℚ)) / N) ^ draws) -
          N ^ 2 * miss ^ (2 * draws) := by
  sorry

end OMA.S_mo_102086
