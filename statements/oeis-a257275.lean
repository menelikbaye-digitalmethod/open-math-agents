import Mathlib

/-!
# A257275: Numbers equal to some partial product of the sequence of their digits, repeated over and over again.

Source: https://oeis.org/A257275
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A257275 (M. F. Hasler, Apr 29 2015): The sequence is
conjectured to be finite (D. Wilson, Reply on the SeqFan list).

Conventions:
* The sequence has offset 1 (data 1, 2, 3, 4, 5, 6, 7, 8, 9, 735, 18432, 442368, ...).
* The decimal digits of n, most significant first, are `(Nat.digits 10 n).reverse`; the sequence
  of digits repeated over and over again has term of index i (from 0) equal to the digit of index
  i mod L, L being the number of digits. A partial product is the product of the first j terms for
  some j >= 1. `Finite` is `Set.Finite` of the set of all terms.
-/

namespace OMA.S_oeis_a257275

/-- n equals some partial product of the periodic sequence of its decimal digits. -/
def T (n : ℕ) : Prop :=
  0 < n ∧ ∃ j : ℕ, 0 < j ∧ n = ∏ i ∈ Finset.range j,
    (Nat.digits 10 n).reverse.getD (i % (Nat.digits 10 n).length) 0

/-- The conjecture recorded in A257275. -/
theorem main : Set.Finite {n : ℕ | T n} := by
  sorry

end OMA.S_oeis_a257275
