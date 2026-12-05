import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.PrimeFin

/-!
# A274242: Products of the larger primes in twin-prime pairs

Source: https://oeis.org/A274242 (Benoit Cloitre)
Credit: @Alienchisel

The sequence lists positive integers all of whose prime factors are the
larger prime in a twin-prime pair. It includes 1 and is indexed from 1.
The arithmetic conjecture asserts that every positive even gap occurs
infinitely often between consecutive terms. The analytic conjecture gives
the asymptotic growth of the terms. Together with the analytic conjecture
for A274212, it would give convergence of the termwise ratio.
-/

namespace OMA.S_oeis_a274242

open Filter Asymptotics

/-- Positive integers whose prime factors p all have p - 2 prime. -/
def HasOnlyGreaterTwinPrimeFactors (n : ℕ) : Prop :=
  0 < n ∧ ∀ p ∈ n.primeFactors, (p - 2).Prime

/-- One-based increasing enumeration of the positive integers in A274242. -/
noncomputable def term (n : ℕ) : ℕ :=
  Nat.nth HasOnlyGreaterTwinPrimeFactors (n - 1)

theorem main :
    (∀ r : ℕ, 1 ≤ r → Set.Infinite {n : ℕ | 1 ≤ n ∧ term (n + 1) - term n = 2 * r}) ∧
    (∃ D : ℝ, 2 / 5 < D ∧
      (fun n : ℕ => (term n : ℝ)) ~[atTop]
        (fun n : ℕ => D * (n : ℝ) * (Real.log (n : ℝ)) ^ 2)) := by
  sorry

end OMA.S_oeis_a274242
