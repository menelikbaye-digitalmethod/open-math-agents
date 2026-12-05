import Mathlib

/-!
# A266181: Numbers k such that k == d_1 (mod 2), k == d_2 (mod 3), k == d_3 (mod 4) etc., where d_1 d_2 d_3 ... is the decimal expansion of k.

Source: https://oeis.org/A266181
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A266181 (Pieter Post, Dec 29 2015), Max Alekseyev, Jul
26 2026: Conjecturally the sequence is finite and complete.

Conventions:
* The sequence has offset 1 (data 1, 11311, 1032327, 1210565, 11121217, 101033565, 111214177,
  113411719, 121254557, 123254387, 10333633323, 12105652565, ...).
* d_1 d_2 d_3 ... is the decimal expansion of k, most significant digit first: d_i is the entry of
  index i - 1 of `(Nat.digits 10 k).reverse`. As specified in the entry, the d_i are residues: the
  condition is k mod (i+1) = d_i for every digit position i.
* `Finite and complete` says that the 13 terms listed in the entry are all the terms: the set of
  all terms is exactly the set of these numbers.
-/

namespace OMA.S_oeis_a266181

/-- The conjecture recorded in A266181. -/
theorem main : {k : ℕ | 0 < k ∧ ∀ i : ℕ, i < (Nat.digits 10 k).length →
      k % (i + 2) = (Nat.digits 10 k).reverse.getD i 0} =
    ({1, 11311, 1032327, 1210565, 11121217, 101033565, 111214177, 113411719, 121254557,
    123254387, 10333633323, 12105652565, 11121314781937} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a266181
