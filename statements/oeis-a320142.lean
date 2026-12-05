import Mathlib

/-!
# OEIS A320142, Conjecture 1: exactly two middle divisors iff the odd-minus-even count of consecutive partitions is 2

Source: https://oeis.org/A320142 and https://oeis.org/A067742 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (models claude-fable-5-2 and claude-opus-5-5), submitted by @yhay81.

Entry A320142 (Omar E. Pol), offset 1: Numbers that have exactly two middle divisors.
Data: 6, 12, 15, 20, 24, 28, 30, 35, 40, 42, 45, 48, 54, 56, 60, 63, ...
Comment of the entry: Conjecture 1: numbers k with the property that the difference between the
number of partitions of k into an odd number of consecutive parts and the number of partitions of
k into an even number of consecutive parts is equal to 2.
(Conjecture 2 of the entry, about the symmetric representation of sigma, is marked there as true
and is not part of this statement.)

Entry A067742: Number of middle divisors of n, i.e., divisors in the half-open interval
[sqrt(n/2), sqrt(n*2)).

Formalization notes:
* A middle divisor of n is a divisor d with sqrt(n/2) <= d < sqrt(2n); for natural d this is
  n <= 2*d^2 and d^2 < 2*n. `middleDivisors n` is the finset of these divisors, so n is a term of
  A320142 exactly when this finset has 2 elements (this reproduces the data above).
* A partition of k into m consecutive parts is k = a + (a+1) + ... + (a+m-1) with a first part
  a >= 1 (parts of a partition are positive). For a given number of parts m there is at most one
  such partition (the sum grows with a), so the number of partitions of k into an odd (even)
  number of consecutive parts is the number of odd (even) m for which one exists.
  `consecutiveLengths k` is the finset of those m; since m <= k and a <= k, the searches over
  1 <= m <= k and 1 <= a <= k lose nothing.
* `main` states Conjecture 1 for every k >= 1 (the offset): k has exactly two middle divisors if
  and only if the number of odd lengths equals the number of even lengths plus 2.
-/

namespace OMA.S_oeis_a320142

/-- The middle divisors of n: the divisors d with sqrt(n/2) <= d < sqrt(2n). -/
def middleDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => n ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * n)

/-- The numbers m of parts for which n is a sum a + (a+1) + ... + (a+m-1) of m consecutive
positive integers. -/
def consecutiveLengths (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter
    (fun m => ∃ a ∈ (Finset.Icc 1 n : Finset ℕ), ∑ i ∈ Finset.range m, (a + i) = n)

/-- Conjecture 1 of A320142: k has exactly two middle divisors if and only if k has two more
partitions into an odd number of consecutive parts than into an even number of them. -/
theorem main : ∀ k : ℕ, 1 ≤ k →
    ((middleDivisors k).card = 2 ↔
      ((consecutiveLengths k).filter (fun m => Odd m)).card =
        ((consecutiveLengths k).filter (fun m => Even m)).card + 2) := by
  sorry

end OMA.S_oeis_a320142
