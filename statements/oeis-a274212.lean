import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.PrimeFin

/-!
# A274212: Products of the smaller primes in twin-prime pairs

Source: https://oeis.org/A274212 (Benoit Cloitre)
Credit: @Alienchisel

The sequence lists positive integers all of whose prime factors are the
smaller prime in a twin-prime pair. It includes 1 and is indexed from 1.
The arithmetic conjecture asserts that every positive even gap occurs
infinitely often between consecutive terms. The analytic conjecture gives
the asymptotic growth of the terms.
-/

namespace OMA.S_oeis_a274212

open Filter Asymptotics

/-- Positive integers whose prime factors p all have p + 2 prime. -/
def HasOnlyLesserTwinPrimeFactors (n : ℕ) : Prop :=
  0 < n ∧ ∀ p ∈ n.primeFactors, (p + 2).Prime

/-- One-based increasing enumeration of the positive integers in A274212. -/
noncomputable def term (n : ℕ) : ℕ :=
  Nat.nth HasOnlyLesserTwinPrimeFactors (n - 1)

theorem main :
    (∀ r : ℕ, 1 ≤ r → Set.Infinite {n : ℕ | 1 ≤ n ∧ term (n + 1) - term n = 2 * r}) ∧
    (∃ C : ℝ, 1 / 5 < C ∧
      (fun n : ℕ => (term n : ℝ)) ~[atTop]
        (fun n : ℕ => C * (n : ℝ) * (Real.log (n : ℝ)) ^ 2)) := by
  sorry

end OMA.S_oeis_a274212
