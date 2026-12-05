import Mathlib

/-!
# OEIS A188342: Smallest odd primitive abundant number having n distinct prime factors

Source: https://oeis.org/A188342
Credit: Sudharsan Rajendiran

A188342(n), for n >= 3, is the smallest odd primitive abundant number (a term of A006038) with
exactly n distinct prime factors: 945, 3465, 15015, 692835, .... A primitive abundant number
(A091191) is an abundant number none of whose proper divisors is abundant.

M. F. Hasler (May 29 2017): it appears that the terms are squarefree for n >= 5. We state this:
for every n >= 5, A188342(n) is squarefree. (The terms a(3) = 3^3*5*7 and a(4) = 3^2*5*7*11 are
not squarefree.)

Conventions: a n is the infimum of the set of odd primitive abundant m with exactly n distinct
prime factors (Dickson: this set is finite; it is nonempty for each n >= 3). Since 0 is not
squarefree, the statement also implies that the set is nonempty for every n >= 5.
-/

namespace OMA.S_oeis_a188342

/-- m is primitive abundant (A091191): abundant, with no abundant proper divisor. -/
def PrimAbundant (m : ℕ) : Prop :=
  Nat.Abundant m ∧ ∀ d ∈ m.properDivisors, ¬ Nat.Abundant d

/-- A188342(n): the smallest odd primitive abundant number with n distinct prime factors. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | Odd m ∧ PrimAbundant m ∧ m.primeFactors.card = n}

theorem main : ∀ n : ℕ, 5 ≤ n → Squarefree (a n) := by
  sorry

end OMA.S_oeis_a188342
