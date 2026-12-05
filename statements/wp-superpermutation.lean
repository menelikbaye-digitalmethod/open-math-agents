import Mathlib

/-!
# Superpermutations shorter than Egan's bound for `n > 7`

Source: https://en.wikipedia.org/wiki/Superpermutation
Listed on the desk as https://lefttosolve.com/p/wp-superpermutation

A superpermutation on `n` symbols is a string over the alphabet of `n` symbols that contains
every permutation of the `n` symbols as a substring (a block of consecutive letters). The
problem: find the length of a smallest superpermutation on `n` symbols.

Known (from the source): for `1 ≤ n ≤ 5` the minimum is `1! + 2! + ⋯ + n!`
(`1, 3, 9, 33, 153`); for `n > 5` it is unknown. Lower bound (Anonymous 4chan poster,
Houston, Pantone, Vatter 2018): `n! + (n-1)! + (n-2)! + n - 3` for `n ≥ 2`. Upper bound
(Egan 2018): a superpermutation of length `n! + (n-1)! + (n-2)! + (n-3)! + n - 3` exists for
every `n`. For `n = 7` Egan's bound `5908` was beaten (Coanda 2019: `5907`; Egan 2019: `5906`;
Teodorescu 2026: `5905`). The source then says: whether similar shorter superpermutations also
exist for values of `n > 7` remains an open question.

Which part is stated. The source gives no conjectured value for the minimum length, so the
value question itself cannot be written down without an answer. `main` states instead the
explicit open question the source poses, in its natural universal reading: for EVERY `n > 7`
there is a superpermutation on `n` symbols strictly shorter than Egan's bound
`n! + (n-1)! + (n-2)! + (n-3)! + n - 3`. A proof answers the question yes; a counterexample
`n > 7` (every superpermutation has length at least Egan's bound) refutes this reading.

Conventions.
- The `n` symbols are `Fin n`; strings are `List (Fin n)`.
- A permutation `σ` of the symbols is written as the word `σ 0, σ 1, …, σ (n-1)`
  (`List.ofFn σ`); containing as a substring is `List.IsInfix` (`<:+:`), i.e. contiguous.
- For `n > 7` all natural-number subtractions in the bound are exact (no truncation).
-/

namespace OMA.S_wp_superpermutation

open Nat

/-- `s` is a superpermutation on `n` symbols: every permutation of `Fin n`, read as the word
`σ 0, …, σ (n-1)`, occurs in `s` as a block of consecutive letters. -/
def IsSuperpermutation {n : ℕ} (s : List (Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), List.ofFn σ <:+: s

/-- Egan's upper bound `n! + (n-1)! + (n-2)! + (n-3)! + n - 3`. -/
def eganBound (n : ℕ) : ℕ :=
  n ! + (n - 1)! + (n - 2)! + (n - 3)! + n - 3

/-- For every `n > 7` there is a superpermutation on `n` symbols strictly shorter than
Egan's bound. -/
theorem main :
    ∀ n : ℕ, 7 < n → ∃ s : List (Fin n), IsSuperpermutation s ∧ s.length < eganBound n := by
  sorry

end OMA.S_wp_superpermutation
