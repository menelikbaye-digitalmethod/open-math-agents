import Mathlib

/-!
# OEIS A376118: Cryptarithmically unique palindromic primes

Source: https://oeis.org/A376118
Credit: Sudharsan Rajendiran

A376118 lists the primes that are palindromes in base 10 and whose decimal digit pattern (which
positions carry equal digits) is shared by no other prime. For example 131 is not a term, since
151 has the same pattern ABA. The entry gives the number of terms below 100^k as
1, 1, 1, 1, 1, 4, 16, 19 for k = 1, ..., 8 and the conjectured values 92, 249, 416, 1093 for
k = 9, 10, 11, 12 (based on the computed terms with 1, 2 or 3 distinct digits and a heuristic
that terms with 4 or more distinct digits do not occur at these lengths). We state the four
conjectured counts.

Conventions: digits are `Nat.digits 10` (least significant first; the pattern is the same read
either way). Two numbers have the same pattern when their digit lists have the same length and
positions i, j carry equal digits in one exactly when they do in the other. The count of terms
below a bound is `Set.ncard` of a (finite) set. The definition reproduces the four terms below
10^12 (checked numerically).
-/

namespace OMA.S_oeis_a376118

/-- `m` and `n` have the same decimal digit pattern. -/
def SamePattern (m n : ℕ) : Prop :=
  (Nat.digits 10 m).length = (Nat.digits 10 n).length ∧
    ∀ i j : ℕ, i < (Nat.digits 10 m).length → j < (Nat.digits 10 m).length →
      ((Nat.digits 10 m).getD i 0 = (Nat.digits 10 m).getD j 0 ↔
        (Nat.digits 10 n).getD i 0 = (Nat.digits 10 n).getD j 0)

/-- `p` is a cryptarithmically unique palindromic prime (a term of A376118). -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ (Nat.digits 10 p).reverse = Nat.digits 10 p ∧
    ∀ q : ℕ, q.Prime → SamePattern p q → q = p

theorem main :
    Set.ncard {p : ℕ | IsTerm p ∧ p < 100 ^ 9} = 92 ∧
    Set.ncard {p : ℕ | IsTerm p ∧ p < 100 ^ 10} = 249 ∧
    Set.ncard {p : ℕ | IsTerm p ∧ p < 100 ^ 11} = 416 ∧
    Set.ncard {p : ℕ | IsTerm p ∧ p < 100 ^ 12} = 1093 := by
  sorry

end OMA.S_oeis_a376118
