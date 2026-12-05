import Mathlib

/-!
# Cardinality of the product set `AB` for `A = {1..p-1}`, `B = {1..q-1}` (small primes)

The question: for primes `p, q` (not necessarily distinct), `A = {1, ..., p-1}`,
`B = {1, ..., q-1}`, what is the cardinality of `AB = {ab : a ∈ A, b ∈ B}`?

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes:
* This formalizes only a finite computation, not a general formula: for all pairs of primes
  `p ≤ q` from `{2, 3, 5, 7, 11, 13, 17, 19}` (36 pairs, ordered by `p` then `q`), the
  cardinality of `AB` is the listed value.
* `prodSet p q` is exactly the set `AB` of the question (as a `Finset ℕ`).
* Controls: `|AB| = 1` for `p = q = 2` and `|AB| = 3` for `p = q = 3` (examples below).

Source: https://mathoverflow.net/questions/219947
-/

namespace OMA.S_mo_219947

/-- The set `AB = {a*b | 1 ≤ a ≤ p-1, 1 ≤ b ≤ q-1}`. -/
def prodSet (p q : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 p ×ˢ Finset.Ioo 0 q).image (fun x => x.1 * x.2)

example : (prodSet 2 2).card = 1 := by decide +kernel
example : (prodSet 3 3).card = 3 := by decide +kernel

theorem main :
    ([2, 3, 5, 7, 11, 13, 17, 19].flatMap fun p =>
      (([2, 3, 5, 7, 11, 13, 17, 19].filter fun q => p ≤ q).map fun q =>
        (prodSet p q).card)) =
    [1, 2, 4, 6, 10, 12, 16, 18, 3, 6, 9, 15, 18, 24, 27, 9, 15, 24, 29, 38, 44,
     18, 32, 39, 53, 60, 42, 56, 77, 89, 59, 87, 102, 97, 120, 123] := by sorry

end OMA.S_mo_219947
