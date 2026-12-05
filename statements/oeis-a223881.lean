import Mathlib

/-!
# A223881: Denominators of m!/(prime(m-1)+1) that are not integers

Source: https://oeis.org/A223881
Entry author: Alexander R. Povolotsky, May 01 2013.

Name: "Denominators in the expression m!/(prime(m-1)+1) for m > 1 such that this
expression is not an integer."

Conjecture (from the entry): "It appears that all terms are primes."
(Povolotsky later writes of the terms as "all conjectured to be primes", Apr 26 2025.)

Formalization notes.
* `prime(m-1)` is the (m-1)-th prime with prime(1) = 2, which is `Nat.nth Nat.Prime (m - 2)`
  for m ≥ 2 (`Nat.nth` is 0-indexed).
* `q m` is the rational number m!/(prime(m-1)+1); its denominator in lowest terms is `(q m).den`.
* The terms of the sequence are the values `(q m).den` for m > 1 for which q m is not an integer,
  that is `(q m).den ≠ 1`, listed in order of m. The conjecture says each of them is prime.
-/

namespace OMA.S_oeis_a223881

/-- m!/(prime(m-1)+1) as a rational number. -/
noncomputable def q (m : ℕ) : ℚ :=
  (m.factorial : ℚ) / ((Nat.nth Nat.Prime (m - 2) : ℚ) + 1)

theorem main : ∀ m : ℕ, 1 < m → (q m).den ≠ 1 → (q m).den.Prime := by
  sorry

end OMA.S_oeis_a223881
