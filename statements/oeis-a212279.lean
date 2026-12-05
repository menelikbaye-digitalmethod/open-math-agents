import Mathlib

/-!
# A212279: (A002144(n)^2 + 1) mod A002144(n+1), for the Pythagorean primes A002144

Source: https://oeis.org/A212279
Credit: @faddat

OEIS comment (Charles R Greathouse IV, May 13 2012):
Conjecture: a(n) = A082073(n)^2 + 1 for all n > 159.

Here A002144 lists the primes congruent to 1 mod 4 (5, 13, 17, 29, 37, ...), with
offset 1, and A082073(n) = A002144(n+1) - A002144(n) is their gap sequence, also
with offset 1.

Indexing. The OEIS title reads A002144(n+1)^2+1 mod A002144(n), but the data
(0, 0, 0, 28, 17, 39, ...), the examples (5^2+1 = 2*13, 13^2+1 = 10*17,
29^2+1 = 22*37+28, so a(1) = a(2) = 0 and a(4) = 28) and the PARI program all
compute (A002144(n)^2 + 1) mod A002144(n+1). We follow the data, the examples
and the program.
-/

namespace OMA.S_oeis_a212279

/-- A002144 with the OEIS offset 1: `q n` is the `n`-th prime congruent to 1 mod 4,
so `q 1 = 5`, `q 2 = 13`, `q 3 = 17`. The value at `0` is a junk value. -/
noncomputable def q (n : ℕ) : ℕ := Nat.nth (fun p : ℕ => p.Prime ∧ p % 4 = 1) (n - 1)

/-- A212279 with the OEIS offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (q n ^ 2 + 1) % q (n + 1)

/-- A082073 with the OEIS offset 1: the gaps between consecutive primes congruent to 1 mod 4. -/
noncomputable def gap (n : ℕ) : ℕ := q (n + 1) - q n

/-- Conjecture: `a n = gap n ^ 2 + 1` for all `n > 159`. -/
theorem main : ∀ n : ℕ, 159 < n → a n = gap n ^ 2 + 1 := by
  sorry

end OMA.S_oeis_a212279
