import Mathlib

/-!
# A375147: termination of the divisor-count iteration

Source: https://oeis.org/A375147
Credit: @harryxo

For a positive integer x let d(x) be its number of positive divisors. A step replaces x by
x / d(x) when d(x) divides x, and by x + 1 otherwise. The source asks whether a starting
value above 10^42 can fail to reach 1, assuming that A330816 is finite and A360806 is infinite.
The theorem states the negative answer.

Formalization notes. The first assumption concerns the set of positive starts that reach 1
using the division step alone, staying put when division is impossible. The second means
that the greedy sequence A360806, starting at 1 and taking the least strictly larger
integer whose exact quotient by its divisor count is the previous term, is defined at
every index. Reaching 1 means reaching it after finitely many iterates, including zero.
The divisor count and step agree with all 84 published iteration counts.
-/

namespace OMA.S_oeis_a375147

/-- The number of positive divisors. -/
def divisorCount (x : ℕ) : ℕ := x.divisors.card

/-- The map for A375147. -/
def step (x : ℕ) : ℕ :=
  if divisorCount x ∣ x then x / divisorCount x else x + 1

/-- The division-only map used in A330816. -/
def divideOnly (x : ℕ) : ℕ :=
  if divisorCount x ∣ x then x / divisorCount x else x

/-- The set of positive starts in A330816. -/
def divisionStarts : Set ℕ :=
  {x | 0 < x ∧ ∃ t : ℕ, (divideOnly^[t]) x = 1}

/-- The greedy sequence A360806 is defined at all nonnegative indices. -/
def unboundedGreedyChain : Prop :=
  ∃ a : ℕ → ℕ, a 0 = 1 ∧ ∀ i : ℕ,
    IsLeast {k : ℕ | a i < k ∧ k = a i * divisorCount k} (a (i + 1))

theorem main : divisionStarts.Finite → unboundedGreedyChain →
    ∀ x : ℕ, 10 ^ 42 < x → ∃ t : ℕ, (step^[t]) x = 1 := by
  sorry

end OMA.S_oeis_a375147
