import Mathlib

/-!
# Magic sums of 3 × 3 semimagic squares of primes (OEIS A268913)

Source: https://oeis.org/A268913 (CC BY-SA 4.0).
Credit: @timehub-uk

`A268913` lists the magic sums of `3 × 3` semimagic squares composed of primes: squares of nine
distinct primes whose three rows and three columns all have the same sum. It starts
`53, 59, 61, 65, …`; for example the rows `(3, 13, 37), (31, 17, 5), (19, 23, 11)` give `53`. The
entry conjectures that every odd number greater than `111` belongs to the sequence. That is
`main`.

Formalization notes:
* A square is `M : Fin 3 → Fin 3 → ℕ`. Semimagic means that rows and columns sum to the magic sum;
  the diagonals are not constrained.
* The nine entries are required to be distinct (`Function.Injective` on the pairs of indices). The
  entry does not say so in words, but its examples use distinct primes, and only this reading gives
  its DATA: with repeats allowed, `9 = 3 + 3 + 3` would already be a magic sum.
* Checked numerically: with distinct entries the magic sums up to `171` are exactly the DATA, and
  every odd number from `113` to `1599` is a magic sum.
-/

namespace OMA.S_oeis_a268913

/-- `M` is a `3 × 3` semimagic square of nine distinct primes with magic sum `s`. -/
def IsPrimeSemimagic (M : Fin 3 → Fin 3 → ℕ) (s : ℕ) : Prop :=
  (∀ i j, (M i j).Prime) ∧ Function.Injective (fun p : Fin 3 × Fin 3 => M p.1 p.2) ∧
    (∀ i, ∑ j, M i j = s) ∧ (∀ j, ∑ i, M i j = s)

/-- The conjecture of OEIS A268913: every odd number greater than `111` is the magic sum of a
`3 × 3` semimagic square of distinct primes. -/
theorem main : ∀ n : ℕ, Odd n → 111 < n → ∃ M : Fin 3 → Fin 3 → ℕ, IsPrimeSemimagic M n := by
  sorry

end OMA.S_oeis_a268913
