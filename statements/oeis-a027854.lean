import Mathlib

/-!
# A027854: Mutinous numbers: n > 1 such that n/p^k > p, where p is the largest prime dividing n and p^k is the highest power of p dividing n.

Source: https://oeis.org/A027854
Credit: @jsnider3

If p = A006530(a(n)) then p * a(n) is in the sequence. E.g., as 12 is in the sequence with gpf(12) = A006530(12) = 3, 12*3^k is in the sequence for k > 0. Conjecture: if m is in the sequence then so is A003961(m). - David A. Corneth, Jul 13 2017

Conventions:
* A027854 and A003961 have offset 1. The variable m is a sequence value, not its index.
* Removing every copy of the largest prime factor leaves the product of the remaining factors. All comparisons are in ℕ.
* A003961 replaces each prime factor, with multiplicity, by its immediate successor prime. Bertrand's postulate puts that successor in [p+1, 2p] for every prime p.
-/

namespace OMA.S_oeis_a027854

def mutinous (m : ℕ) : Bool :=
  let factors := m.primeFactorsList
  let p := factors.foldl max 1
  1 < m && p < (factors.filter fun q => q != p).prod

def successorPrime (p : ℕ) : ℕ :=
  ((List.range (2*p + 1)).find? fun q => p < q && q.Prime).getD 0

def shift (m : ℕ) : ℕ := (m.primeFactorsList.map successorPrime).prod

theorem main : ∀ m : ℕ, mutinous m → mutinous (shift m) := by
  sorry

end OMA.S_oeis_a027854
