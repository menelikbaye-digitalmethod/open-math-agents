import Mathlib

/-!
# A336585: Integers m such that (m-d)*(m+d) < (m-1)^2, where d is the smallest number such that both m-d and m+d are primes.

Source: https://oeis.org/A336585
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A336585 (Ya-Ping Lu, Oct 04 2020): It seems that the
number of terms in this sequence is finite, with the last term being a(1225) = 1353559.

Conventions:
* The sequence has offset 1 (data 22, 28, 32, 38, 46, 49, 55, 58, 68, 74, 82, 87, ...).
* m is a term when the smallest natural number d with m - d and m + d both prime exists
  (`IsLeast`; primality of the truncated m - d forces d < m) and (m-d)*(m+d) < (m-1)^2 (predicate
  `T`).
* `The last term is 1353559` says that 1353559 is a term and every term is at most 1353559.
-/

namespace OMA.S_oeis_a336585

/-- m is a term of A336585. -/
def T (m : ℕ) : Prop :=
  ∃ d : ℕ, IsLeast {d : ℕ | (m - d).Prime ∧ (m + d).Prime} d ∧ (m - d) * (m + d) < (m - 1) ^ 2

/-- The conjecture recorded in A336585. -/
theorem main : T 1353559 ∧ ∀ m : ℕ, T m → m ≤ 1353559 := by
  sorry

end OMA.S_oeis_a336585
