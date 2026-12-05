import Mathlib

/-!
A143139 is indexed from 1. The constant coefficient is zero. Tani Akinari's
odd-column Stirling sum is included along with its identification with any
formal series satisfying Paul D. Hanna's defining equation. Peter Bala
conjectured the eventual period modulo k divides Euler's totient of k.
-/

namespace OMA.S_oeis_a143139

open PowerSeries

def weight (j : ℕ) : ℕ := (2 * j).factorial / j.factorial

def sequence (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, weight j * Nat.stirlingSecond (n+j) (2*j+1)

def IsDefiningSeries (A : PowerSeries ℚ) : Prop :=
  A.constantCoeff = 0 ∧ A + 1 = (exp ℚ).subst (X + A^2)

theorem main :
    (∃ A, IsDefiningSeries A) ∧
    (∀ A, IsDefiningSeries A → ∀ n : ℕ,
      (sequence n : ℚ) = n.factorial * A.coeff n) ∧
    ∀ k : ℕ, 0 < k → ∃ N, ∀ n ≥ N,
      sequence (n+k.totient) % k = sequence n % k := by
  sorry

end OMA.S_oeis_a143139
