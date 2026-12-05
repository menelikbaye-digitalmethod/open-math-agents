import Mathlib

/-!
# A100593: greatest integer that is a sum of two semiprimes in exactly n ways

OEIS A100593 is defined by

  a(n) = max { i : i = A001358(j) + A001358(k) in exactly n ways },

where A001358 lists the semiprimes, that is, the products of two primes (not
necessarily distinct).

The entry labels only the first term as conjectural: a(0) = 33, the greatest
positive integer that cannot be written as a sum of two semiprimes at all. The
example line states that a(0) = 33 rests on computer searches by Lior Manor and
by Ray Chandler, while a(1) = 62 = 58 + 4 is checked directly.

Source: https://oeis.org/A100593
Credit: @trnorga

Reading of the definition used below: a representation is an unordered pair of
semiprimes, so `ways m` counts the semiprimes s <= m / 2 for which m - s is also
semiprime. Only n = 0 is conjectural, so this counting convention does not
affect the conjecture stated here.
-/

namespace OMA.S_oeis_a100593

/-- A semiprime is a product of two primes, not necessarily distinct (A001358). -/
def Semiprime (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q

/-- The number of unordered ways to write `m` as a sum of two semiprimes. -/
noncomputable def ways (m : ℕ) : ℕ := by
  classical
  exact ((Finset.range (m / 2 + 1)).filter (fun s => Semiprime s ∧ Semiprime (m - s))).card

/-- A100593: the greatest integer that is a sum of two semiprimes in exactly `n`
ways. For a finite nonempty set of naturals the supremum `sSup` is its maximum,
which is the `max` of the OEIS definition. -/
noncomputable def a (n : ℕ) : ℕ := sSup {m : ℕ | ways m = n}

/-- Conjecture (OEIS A100593, from computer searches by Lior Manor and by Ray
Chandler): a(0) = 33. Unfolded, this says that 33 is not a sum of two semiprimes
and that every integer greater than 33 is one. -/
theorem main : a 0 = 33 := by
  sorry

end OMA.S_oeis_a100593
