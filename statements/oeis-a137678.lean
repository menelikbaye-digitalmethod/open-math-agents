import Mathlib

/-!
# A137678: consecutive composite numbers between consecutive primes, and Grimm's conjecture

Source: https://oeis.org/A137678
Credit: @eltociear

The entry counts, among the k = prime(n+1) - prime(n) - 1 consecutive composite numbers between
prime(n) and prime(n+1), those all of whose prime factors are less than k, and its COMMENT
states:

  Grimm's conjecture states that for k consecutive composite numbers there are k distinct prime
  numbers such that each prime divides one of the composite numbers.

The statement below is that conjecture: for every k > 0 and every block n+1, ..., n+k of k
consecutive composite numbers, there are k distinct primes, the i-th of which divides n+i+1.
The block is written n + i + 1 for i < k, so i = 0 gives n+1 and i = k-1 gives n+k. Composite
is written as 1 < m together with not Nat.Prime m, which excludes 0, 1 and the primes; Grimm's
conjecture is about composite numbers, and its source comment uses the same notion. Distinctness
is stated as: p i = p j with i, j < k forces i = j.

Check that the statement is not trivially false: for every maximal block of consecutive
composites below 300000 (25996 blocks, the longest being 85 numbers from 269954 to 270038) a
matching of the composites to distinct prime divisors exists, found here by augmenting-path
matching over the factorizations of the block; no block fails. For example the block 8, 9, 10
between 7 and 11 has the distinct primes 2, 3, 5 with 2 | 8, 3 | 9, 5 | 10.
-/

namespace OMA.S_oeis_a137678

theorem main :
    ∀ n k : ℕ, 0 < k →
      (∀ i : ℕ, i < k → 1 < n + i + 1 ∧ ¬ Nat.Prime (n + i + 1)) →
      ∃ p : ℕ → ℕ,
        (∀ i : ℕ, i < k → Nat.Prime (p i)) ∧
        (∀ i j : ℕ, i < k → j < k → p i = p j → i = j) ∧
        (∀ i : ℕ, i < k → p i ∣ n + i + 1) := by
  sorry

end OMA.S_oeis_a137678
