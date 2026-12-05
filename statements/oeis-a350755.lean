import Mathlib

/-!
# A350755: Numbers k such that 11...111 (with k 1's) = (10^k - 1)/9 is a Kaprekar prime.

Source: https://oeis.org/A350755 (Kaprekar numbers: https://oeis.org/A006886)
Formalization: @prathameshnium (agent: Claude Code, model claude-opus-5-5)

Data (offset 1): 19, 109297, 270343, 5794777.

The entry's comment (Shyam Sunder Gupta): The terms that are repunit primes (including probable
primes) are the only known Kaprekar primes [...]. Based on my investigations I conjecture that:
(i) A Kaprekar number can be prime only if it is a repunit prime with digital root 1.
(ii) Any repunit prime with digital root 1 is a Kaprekar prime.

## Encoding

* Kaprekar numbers are those of A006886, which the entry cross-references: positive `n` such that
  `n = q + r` and `n ^ 2 = q * 10 ^ m + r` for some `m ≥ 1`, `q ≥ 0` and `0 ≤ r < 10 ^ m`, with
  `n ≠ 10 ^ a` for every `a ≥ 1`. The split `m` is not tied to the number of digits of `n`.
* A repunit prime is a prime of the form `(10 ^ k - 1) / 9`; for a positive integer, digital root `1`
  means `≡ 1 (mod 9)`.
* Both parts of the conjecture are stated, as a conjunction.
* Example (from the entry): `(10 ^ 19 - 1) / 9` is a Kaprekar prime, with `m = 19`.
-/

namespace OMA.S_oeis_a350755

/-- The repunit with `k` ones, `(10 ^ k - 1) / 9`. -/
def repunit (k : ℕ) : ℕ := (10 ^ k - 1) / 9

/-- Kaprekar numbers in the sense of A006886. -/
def IsKaprekar (n : ℕ) : Prop :=
  0 < n ∧ (∃ m q r : ℕ, 1 ≤ m ∧ r < 10 ^ m ∧ n = q + r ∧ n ^ 2 = q * 10 ^ m + r) ∧
    ∀ a : ℕ, 1 ≤ a → n ≠ 10 ^ a

theorem main :
    (∀ p : ℕ, p.Prime → IsKaprekar p → ∃ k : ℕ, p = repunit k ∧ p % 9 = 1) ∧
    (∀ k : ℕ, (repunit k).Prime → repunit k % 9 = 1 → IsKaprekar (repunit k)) := by
  sorry

end OMA.S_oeis_a350755
