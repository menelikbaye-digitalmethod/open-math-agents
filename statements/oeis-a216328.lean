import Mathlib

/-!
# An infinite family of abc triples with a = 2

Source: https://oeis.org/A216328
Credit: @harryxo

William Hu's August 29, 2024 comment states that the sequence is infinite because it
contains the subsequence b(k) = 243^(84k+1) for k ≥ 0.

Main asserts membership for every term of this family and infinitude of the set
of values. A disproof would contradict either of these claims.

Formalization notes:
* A216328 consists of the b-values of positive coprime triples (2, b, b + 2)
  with quality greater than 1. Coprimality of 2 and b suffices for pairwise
  coprimality since the third entry is their sum.
* For these positive triples the radical is greater than 1, so the logarithmic
  quality condition is equivalent to radical (2 * b * (b + 2)) < b + 2.
  Mathlib's radical on natural numbers is the product of the distinct primes.
* The index k ranges over all natural numbers, including 0, giving b = 243
  as in the first listed term. The entries are distinct, so their set is infinite
  and they can be listed in increasing order.
-/

namespace OMA.S_oeis_a216328

open UniqueFactorizationMonoid

/-- The values b of the abc triples (2, b, b + 2). -/
def abcValues : Set ℕ :=
  {b | 0 < b ∧ Nat.Coprime 2 b ∧ radical (2 * b * (b + 2)) < b + 2}

theorem main :
    (∀ k : ℕ, 243 ^ (84 * k + 1) ∈ abcValues) ∧ abcValues.Infinite := by
  sorry

end OMA.S_oeis_a216328
