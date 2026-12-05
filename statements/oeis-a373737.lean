import Mathlib

/-!
# Michael De Vlieger's upper bound for OEIS A373737

The index sequence A120944 enumerates all composite squarefree integers s.
The row S(s) consists of the positive integers with radical s, in increasing
order. Equality of their sets of prime divisors tests equality of radicals.
Its one-based rank at k is the number of row members at most k (A008479).
The selected term is the least row member whose divisor count is at most its
rank (equivalently, A372720(k) ≤ 0). The statement quantifies directly over
s and asserts existence, minimality and the proposed upper bound, with the
integer logarithm giving the floor in the source.

Sources: https://oeis.org/A373737, https://oeis.org/A120944,
https://oeis.org/A372720. Credit: Michael De Vlieger (A373737 and A372720),
Zak Seidov (A120944), Robert Leshner (@rleshner, formalization).
-/

namespace OMA.S_oeis_a373737

def rowThrough (s k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 k).filter (fun x => x.primeFactors = s.primeFactors)

def eligible (s k : ℕ) : Prop :=
  k ∈ rowThrough s k ∧ k.divisors.card ≤ (rowThrough s k).card

def largest (s : ℕ) : ℕ :=
  if h : s.primeFactors.Nonempty then s.primeFactors.max' h else 0

theorem main : ∀ s : ℕ, 1 < s → Squarefree s → ¬ s.Prime →
    ∃ a : ℕ, IsLeast {k : ℕ | eligible s k} a ∧
      a ≤ s * (largest s) ^ Nat.log (largest s) (s^2) := by sorry

end OMA.S_oeis_a373737
