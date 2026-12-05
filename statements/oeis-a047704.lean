import Mathlib
/-
# A047704: numbers needing five positive cubes

Source: https://oeis.org/A047704

The sequence lists the integers that are a sum of five positive cubes
but of no fewer.  It is conjectured to have only finitely many terms;
the published list already contains `1000` entries, the largest being
`2963`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state that finiteness conjecture.  An independent convolution
search reproduced the first `1000` published terms exactly.  The body
remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a047704

/-- `n` is a sum of exactly `k` positive cubes. -/
def isSumOfKCubes (k n : ℕ) : Prop :=
  ∃ a : Fin k → ℕ, (∀ i, 0 < a i) ∧ n = ∑ i, (a i) ^ 3

/-- `n` is a sum of five positive cubes but of no fewer. -/
def needsFiveCubes (n : ℕ) : Prop :=
  isSumOfKCubes 5 n ∧ ¬ isSumOfKCubes 4 n ∧ ¬ isSumOfKCubes 3 n ∧
    ¬ isSumOfKCubes 2 n ∧ ¬ isSumOfKCubes 1 n

/-- Conjecture: only finitely many integers require five positive
cubes. -/
theorem main :
    Set.Finite {n : ℕ | needsFiveCubes n} := by
  sorry

end OMA.S_oeis_a047704
