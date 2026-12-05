import Mathlib

/-!
# A091524: multiplier of sqrt(2) in the Graham-Pollak constants alpha(m)

Source: https://oeis.org/A091524
Credit: @kristianstoyl

NAME: a(m) is the multiplier of sqrt(2) in the constant alpha(m) = a(m)*sqrt(2) - b(m), where
alpha(m) is the value of the constant determined by the binary bits in the recurrence associated
with the Graham-Pollak sequence. Offset 1.
Data: 1, 1, 2, 2, 3, 4, 3, 5, 4, 6, 7, 5, 8, 6, 9, 7, 10, 11, 8, 12, 9, 13, 14, 10, 15, 11, ...

The conjecture stated here, from the FORMULA section of the entry:

  "Conjecture: a(n) = sqrt(A028982(n)/A006337(n))." - Mikhail Kurkov, Apr 25 2024

Definitions and interpretation choices.
* The NAME describes a(m) through constants attached to the Graham-Pollak sequence that the entry
  does not define explicitly. The FORMULA section of the entry states: "Sequence is completely
  defined by: a(floor(n*(1+sqrt(2)))) = n; a(floor(n*(1+1/sqrt(2)))) = n, n >= 1 since A003151 and
  A003152 are Beatty sequences partitioning the integers" (Benoit Cloitre, Oct 13 2007). That
  characterization is used as the definition: `main` is stated for every function `a : ℕ → ℕ`
  that satisfies these two families of equations for all k >= 1. (By Beatty's theorem the two
  floor sequences partition the positive integers, so such a function exists and its values at all
  n >= 1 are determined; the statement is not vacuous, and it has to hold at every n >= 1.)
* A028982 (offset 1): squares and twice squares, 1, 2, 4, 8, 9, 16, 18, 25, 32, ...; A028982(n) is
  the n-th positive integer of the form j^2 or 2*j^2 (`Nat.nth` is 0-based, hence `n - 1`).
* A006337 (offset 1): a(n) = floor((n+1)*sqrt(2)) - floor(n*sqrt(2)); 1, 2, 1, 2, 1, 1, 2, ...
* The conjecture is stated literally, for every n >= 1, with the real square root and real
  division: a(n) = sqrt(A028982(n) / A006337(n)).

Data check (with computable integer twins of the definitions, floor(m*sqrt(2)) = isqrt(2*m^2)):
the 29 DATA terms of A091524 satisfy Cloitre's equations at every index <= 29 of either form, and
a(n)^2 * A006337(n) = A028982(n) for n = 1 .. 29.
-/

namespace OMA.S_oeis_a091524

/-- Positive integers that are a square or twice a square. -/
def IsSquareOrTwiceSquare (m : ℕ) : Prop := ∃ j : ℕ, 0 < j ∧ (m = j ^ 2 ∨ m = 2 * j ^ 2)

/-- A028982(n), n ≥ 1: the n-th positive integer that is a square or twice a square. -/
noncomputable def A028982 (n : ℕ) : ℕ := Nat.nth IsSquareOrTwiceSquare (n - 1)

/-- A006337(n) = floor((n+1) sqrt 2) - floor(n sqrt 2). -/
noncomputable def A006337 (n : ℕ) : ℕ :=
  ⌊((n : ℝ) + 1) * Real.sqrt 2⌋₊ - ⌊(n : ℝ) * Real.sqrt 2⌋₊

/-- Kurkov's conjecture: a(n) = sqrt(A028982(n)/A006337(n)) for the sequence determined by
Cloitre's equations a(floor(k(1+sqrt 2))) = k and a(floor(k(1+1/sqrt 2))) = k, k ≥ 1. -/
theorem main : ∀ a : ℕ → ℕ,
    (∀ k : ℕ, 1 ≤ k →
      a ⌊(k : ℝ) * (1 + Real.sqrt 2)⌋₊ = k ∧ a ⌊(k : ℝ) * (1 + 1 / Real.sqrt 2)⌋₊ = k) →
    ∀ n : ℕ, 1 ≤ n → (a n : ℝ) = Real.sqrt ((A028982 n : ℝ) / (A006337 n : ℝ)) := by
  sorry

end OMA.S_oeis_a091524
