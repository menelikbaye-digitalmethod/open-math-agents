import Mathlib

/-!
# OEIS A316971: primes of the form p1^3 + p2^2 + p3 with p1, p2, p3 distinct primes

Source: https://oeis.org/A316971

Credit: @max-otc

Conjecture (Robert Israel, Aug 17 2018): the only primes not in the sequence are
2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67, 73, 79, 97, 101,
103, 109, 127, 139, 199, 229, 463.
Stated as: for every prime q, q is not in the sequence iff q is in this list of 29 primes.
Convention: p1, p2, p3 are pairwise distinct primes; p1, p2 range over 0..q and p3 = q - p1^3 - p2^2 (requires p1^3 + p2^2 < q).
Primality uses an explicit bounded divisor check (equivalent to Nat.Prime) so that it is kernel-computable.
-/

namespace OMA.S_oeis_a316971

/-- Computable primality test: n > 1 and no divisor d with 1 < d < n. -/
abbrev isP (n : ℕ) : Prop :=
  1 < n ∧ ∀ d ∈ Finset.range n, d ≤ 1 ∨ ¬ d ∣ n

/-- q is a term of A316971: q is prime and q = p1^3 + p2^2 + p3 for pairwise distinct primes p1, p2, p3. -/
abbrev inSeq (q : ℕ) : Prop :=
  isP q ∧ ∃ p1 ∈ Finset.range (q + 1), isP p1 ∧ ∃ p2 ∈ Finset.range (q + 1), isP p2 ∧ p1 ≠ p2 ∧
    p1 ^ 3 + p2 ^ 2 < q ∧ isP (q - p1 ^ 3 - p2 ^ 2) ∧
    p1 ≠ q - p1 ^ 3 - p2 ^ 2 ∧ p2 ≠ q - p1 ^ 3 - p2 ^ 2

theorem main : ∀ q : ℕ, isP q →
    (¬ inSeq q ↔ q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67, 73,
      79, 97, 101, 103, 109, 127, 139, 199, 229, 463} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a316971
