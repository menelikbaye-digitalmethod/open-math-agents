import Mathlib

/-!
# Sequences with integral generalized binomial coefficients

Source: https://math.stackexchange.com/questions/282747

The input is indexed from zero, so a 0 is the first term in the
question. The generalized binomial coefficient at (m+n, m) is integral
exactly when the two shorter prefix products multiplied together divide
the prefix product of length m+n. This happens for every m and n
exactly when all prime valuations of the prefix products are
superadditive in the prefix length. Geometric progressions with integer
base at least two furnish a family beyond strong divisibility sequences.
-/

open scoped BigOperators

namespace OMA.S_mse_282747

def prefixProduct (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, a i

def integralCoefficients (a : ℕ → ℕ) : Prop :=
  ∀ m n : ℕ, prefixProduct a m * prefixProduct a n ∣ prefixProduct a (m + n)

def strongDivisibility (a : ℕ → ℕ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    (a (m - 1)).gcd (a (n - 1)) = a (m.gcd n - 1)

theorem main :
    (∀ (a : ℕ → ℕ), (∀ i, 0 < a i) →
      (integralCoefficients a ↔
        ∀ p m n : ℕ, (prefixProduct a m).factorization p + (prefixProduct a n).factorization p ≤
          (prefixProduct a (m + n)).factorization p)) ∧
    (∀ b : ℕ, 2 ≤ b → integralCoefficients (fun i => b ^ i) ∧
      ¬ strongDivisibility (fun i => b ^ i)) := by
  sorry

end OMA.S_mse_282747
