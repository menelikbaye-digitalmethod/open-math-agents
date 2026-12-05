import OMAReductions.R_oeis_a343973_R1

/-!
# oeis-a343973.R1.H1 split at the published search bound

The step asks that for no `j ≥ 6` are both `3 * 2 ^ j + 1` and `3 * 2 ^ (j + 1) + 1` prime.

The OEIS entry A343973 records: "There are no more terms up to 3*2^5000+1." A term coming from
this family is `3 * 2 ^ (j + 1) + 1`, so that search covers exactly the exponents `j ≤ 4999`.

H1 is this finite range `6 ≤ j ≤ 4999`. The step proof gives, for each such `j`, a certificate
that one of the two numbers is composite:
* a factor `q < 3 * 10 ^ 6` (found by sieving the residues of `2 ^ j` modulo every prime below
  `3 * 10 ^ 6`), used for 4953 exponents, or
* a Fermat witness `a` with `a ^ N ≢ a (mod N)` for `N = 3 * 2 ^ e + 1`, so `N` is not prime by
  Fermat's little theorem; since `a ^ N = a * (a ^ 3) ^ (2 ^ e)` this needs only `e` squarings.
  Used for the remaining 41 exponents.
All certificates are checked by kernel evaluation.

H2 is the open tail `j > 4999`.
-/

namespace OMA.R_oeis_a343973_R1_H1_R1

/-- No consecutive exponents `j, j + 1` with `6 ≤ j ≤ 4999` make `3 * 2 ^ j + 1` prime twice. -/
def H1 : Prop :=
  ∀ j : ℕ, 6 ≤ j → j ≤ 4999 → (3 * 2 ^ j + 1).Prime → ¬ (3 * 2 ^ (j + 1) + 1).Prime

/-- No consecutive exponents `j, j + 1` with `j > 4999` make `3 * 2 ^ j + 1` prime twice. -/
def H2 : Prop :=
  ∀ j : ℕ, 4999 < j → (3 * 2 ^ j + 1).Prime → ¬ (3 * 2 ^ (j + 1) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a343973_R1.H1 := by
  intro h1 h2 j hj
  rcases Nat.lt_or_ge 4999 j with h | h
  · exact h2 j h
  · exact h1 j hj h

end OMA.R_oeis_a343973_R1_H1_R1

