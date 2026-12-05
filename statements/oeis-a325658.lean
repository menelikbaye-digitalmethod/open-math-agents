import Mathlib

/-!
# A325658: Brazilian composites of the form 1 + b + b^2 + b^3 + ... + b^k, b > 1, k > 1.

Source: https://oeis.org/A325658
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A325658 (Bernard Schott, May 12 2019), consequence of
the Goormaghtigh conjecture stated in the comment: If the Goormaghtigh conjecture is true, there
are no composite numbers which can be represented as a string of three or more 1's in a base >= 2
in more than one way (A119598).

Conventions:
* The sequence has offset 1 (data 15, 21, 40, 57, 63, 85, 91, 111, 121, 133, 156, 183, ...).
* A repunit with three or more digits in base b >= 2 is 1 + b + ... + b^(k-1) = Sum_(i<k) b^i with
  k >= 3 (a Brazilian representation).
* The statement formalized is the stated consequence: no composite number (n > 1, not prime) is
  such a repunit for two different bases b != c.
-/

namespace OMA.S_oeis_a325658

/-- The conjecture recorded in A325658. -/
theorem main : ∀ n b c k l : ℕ, 1 < n → ¬ n.Prime → 2 ≤ b → 2 ≤ c → b ≠ c → 3 ≤ k → 3 ≤ l →
    n = ∑ i ∈ Finset.range k, b ^ i → n ≠ ∑ i ∈ Finset.range l, c ^ i := by
  sorry

end OMA.S_oeis_a325658
