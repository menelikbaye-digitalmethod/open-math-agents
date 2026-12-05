import Mathlib

/-!
# OEIS A193628: Asymptotic integer quotient of twin-prime indices

Source: https://oeis.org/A193628

A191626 requires twin primes around 6n and 36n. A192851 also
requires twin primes around 216n. Divide the n-th member of the
latter list by the n-th member of the former and take the integer
part. The conjecture says this integer sequence converges to 113,
equivalently that its terms are eventually all 113.
-/

namespace OMA.S_oeis_a193628

def HasTwins (m : ℕ) : Prop :=
  (m - 1).Prime ∧ (m + 1).Prime

def Two (m : ℕ) : Prop :=
  0 < m ∧ HasTwins (6 * m) ∧ HasTwins (36 * m)

def Three (m : ℕ) : Prop :=
  Two m ∧ HasTwins (216 * m)

theorem main :
    Set.Infinite {m : ℕ | Two m} ∧ Set.Infinite {m : ℕ | Three m} ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Nat.nth Three n / Nat.nth Two n = 113 := by
  sorry

end OMA.S_oeis_a193628
