import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Algorithm for keeping a concrete version of Euclid's argument simple

Source: https://mathoverflow.net/questions/78215
Credit: @yhay81

The question iterates Euclid's step: multiply a finite set of primes, add or subtract `1`,
and append the prime factors of the result to the set. It asks for a systematic way to choose
the start and the signs so that the new primes stay small. The question body gives two `-1`
steps from `{5, 7}`, and a comment gives a chain of four steps from `{5, 11}`, each labelled
`-1`:

`{5,11} ↦ {2,3,5,11} ↦ {2,3,5,7,11,47} ↦ {2,3,5,7,11,47,151,719}
  ↦ {2,3,5,7,11,47,67,79,151,719,1249,1783}`.

Stated here: the two steps of the question body and the first three steps of the comment are
correct `-1` steps; the last step of the comment is not a `-1` step (the product
`2·3·5·7·11·47·151·719` minus `1` does not have the prime factors `67, 79, 1249, 1783`),
but it is a correct `+1` step.

Not stated here: the question itself, a systematic way of choosing the signs.
-/

namespace OMA.S_mo_78215

/-- Euclid's step with `-1`: append the prime factors of `(∏ S) - 1`. -/
def stepMinus (S : Finset ℕ) : Finset ℕ := S ∪ Nat.primeFactors ((∏ p ∈ S, p) - 1)

/-- Euclid's step with `+1`: append the prime factors of `(∏ S) + 1`. -/
def stepPlus (S : Finset ℕ) : Finset ℕ := S ∪ Nat.primeFactors ((∏ p ∈ S, p) + 1)

/-- The steps of the question body and of the comment, with the corrected sign of the last
step. -/
theorem main :
    stepMinus {5, 7} = {2, 5, 7, 17} ∧
    stepMinus {2, 5, 7, 17} = {2, 5, 7, 17, 29, 41} ∧
    stepMinus {5, 11} = {2, 3, 5, 11} ∧
    stepMinus {2, 3, 5, 11} = {2, 3, 5, 7, 11, 47} ∧
    stepMinus {2, 3, 5, 7, 11, 47} = {2, 3, 5, 7, 11, 47, 151, 719} ∧
    stepMinus {2, 3, 5, 7, 11, 47, 151, 719} ≠
      {2, 3, 5, 7, 11, 47, 67, 79, 151, 719, 1249, 1783} ∧
    stepPlus {2, 3, 5, 7, 11, 47, 151, 719} =
      {2, 3, 5, 7, 11, 47, 67, 79, 151, 719, 1249, 1783} := by
  sorry

end OMA.S_mo_78215
