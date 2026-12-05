import Mathlib

/-!
# Modified Pólya's urn process

Source: https://mathoverflow.net/questions/280322
Credit: @harryxo

Each scheduled draw either discards the uniformly drawn ball or returns it with one
additional ball of its color. The question asks whether putting the removals first
increases the deviation of the final color fractions from their initial values.
It explicitly invites comparisons of the deviations for a fixed color.

Formalization notes:
* A schedule is a list of Booleans, with false for removal and true for addition.
  The initial total exceeds the length of the schedule, so the urn stays nonempty
  even if every draw is a removal.
* For a fixed color, the total count and the count of that color determine the
  law of its fraction. Pooling all other colors leaves these transition probabilities
  unchanged. Thus the initial counts can be specified by the total and the count of
  the fixed color, with no restriction on the number of other colors.
* The expectation follows the two possible outcomes of a draw and weights them by
  their exact rational probabilities. When a color is absent, its branch has
  weight zero. Signed intermediate counts allow this recursion without exceptional
  cases.
* The deviation comparison is for the expectation of the squared change in the
  fixed color fraction, as a precise instance of the comparisons invited by the
  question. A disproof would reverse that inequality for some initial urn and schedule.
-/

namespace OMA.S_mo_280322

def stepSize (add : Bool) : ℤ :=
  if add then 1 else -1

def fraction (total count : ℤ) : ℚ :=
  (count : ℚ) / (total : ℚ)

/-- Expectation of a function of the final fraction of the chosen color. -/
def average (f : ℚ → ℚ) (total count : ℤ) : List Bool → ℚ
  | [] => f (fraction total count)
  | add :: tail =>
    let p := fraction total count
    let change := stepSize add
    p * average f (total + change) (count + change) tail +
      (1 - p) * average f (total + change) count tail

def removalsFirst (schedule : List Bool) : List Bool :=
  List.replicate (schedule.count false) false ++ List.replicate (schedule.count true) true

theorem main : ∀ (n c : ℕ) (schedule : List Bool), c ≤ n → schedule.length < n →
    let deviation := fun r : ℚ => (r - fraction n c) ^ 2
    average deviation n c schedule ≤ average deviation n c (removalsFirst schedule) := by
  sorry

end OMA.S_mo_280322
