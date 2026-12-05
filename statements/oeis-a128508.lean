import Mathlib

/-!
# A128508: partitions with largest part minus smallest part equal to 3

Source: https://oeis.org/A128508

Name: Number of partitions p of n such that max(p) - min(p) = 3.

Conjecture (stated in the %F lines of the entry, no author or date given):
Conjecture. a(1)=0 and, for n>1, a(n+1)=a(n)+d(n), where d(n) is defined as follows:
d=0,0,0,1,0 for n=1,...,5 and, for n>5, d(n)=d(n-2)+1 if n=6k or n=6k+4,
d(n)=d(n-2) if n=6k+1 or n=6k+3, d(n)=d(n-2)+2Floor[n/6] if n=6k+2 and
d(n)=d(n-5) if n=6k+5.

Formalization notes.
* Offset 0. `a n` counts the partitions `p` of `n` (Mathlib's `Nat.Partition n`, a multiset
  of positive parts summing to `n`) whose smallest part is some `x` and whose largest part
  is `x + 3`, i.e. `max(p) - min(p) = 3`. The empty partition of 0 is not counted.
  The witness `x` ranges over `p.parts.toFinset` (same elements as `p.parts`) only so that
  the filter predicate is decidable.
  Data: a(0..9) = 0, 0, 0, 0, 0, 1, 1, 3, 3, 7.
* `d` follows the entry: d(1..5) = 0, 0, 0, 1, 0 and, for n > 5, the rule chosen by n mod 6,
  where k = floor(n/6). The value `d 0` is never used by the conjecture (for n > 5 the rule
  only looks back to indices at least 4, resp. n - 5 = 6k with k at least 1); it is set to 0.
* The conjecture is stated as the conjunction `a 1 = 0` and `a (n+1) = a n + d n` for all
  `n > 1`.
-/

namespace OMA.S_oeis_a128508

/-- A128508: number of partitions of `n` whose largest part exceeds the smallest by 3. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter (fun p =>
    ∃ x ∈ p.parts.toFinset, x + 3 ∈ p.parts ∧ ∀ z ∈ p.parts, x ≤ z ∧ z ≤ x + 3)).card

/-- The auxiliary sequence `d` of the conjecture. -/
def d : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 0
  | (n + 6) =>
    if (n + 6) % 6 = 0 ∨ (n + 6) % 6 = 4 then d (n + 4) + 1
    else if (n + 6) % 6 = 1 ∨ (n + 6) % 6 = 3 then d (n + 4)
    else if (n + 6) % 6 = 2 then d (n + 4) + 2 * ((n + 6) / 6)
    else d (n + 1)

/-- The conjecture of the entry. -/
theorem main : a 1 = 0 ∧ ∀ n : ℕ, 1 < n → a (n + 1) = a n + d n := by
  sorry

end OMA.S_oeis_a128508
