import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# OEIS A373738. The simplex estimate for a fixed squarefree kernel

Sources: https://oeis.org/A373738 and https://oeis.org/A010846.

For a list of distinct primes, count the positive integers up to k having
all their prime factors in the list. Unique factorization lets us count by
the exponent of the first prime. The remaining primes supply a factor up to
the quotient. For the empty list the only admissible integer is 1.

The OEIS conjecture compares this count with the integer part of the volume
below. The difference is integer-valued, so convergence to zero on each
fixed squarefree kernel is equivalent to eventual equality on that kernel.
-/

namespace OMA.S_oeis_a373738

def smoothCount : List ℕ → ℕ → ℕ
  | [], k => if k = 0 then 0 else 1
  | p :: ps, k => ∑ j ∈ Finset.range (Nat.log p k + 1), smoothCount ps (k / p ^ j)

noncomputable def volume (ps : List ℕ) (k : ℕ) : ℝ :=
  (ps.map (fun p => 1 + Real.log k / Real.log p)).prod / ps.length.factorial

theorem main : ∀ ps : List ℕ, ps.Nodup → (∀ p ∈ ps, Nat.Prime p) → 2 ≤ ps.length →
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → k.primeFactors = ps.toFinset →
      (smoothCount ps k : ℤ) = ⌊volume ps k⌋ := by
  sorry

end OMA.S_oeis_a373738
