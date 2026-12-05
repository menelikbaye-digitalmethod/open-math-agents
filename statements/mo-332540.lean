import Mathlib

/-!
# An asymptotic symmetry for prime gaps

Source: https://mathoverflow.net/questions/332540
Author: Sylvain JULIEN

Count gaps by the index of their smaller prime, restricting the larger
prime to be at most the real cutoff. The cutoff must exceed the index
of every gap counted, since the prime at index `n + 1` exceeds `n + 1`.
The exponents and the cutoff in the source are real.
-/

open Asymptotics Filter Finset

namespace OMA.S_mo_332540

noncomputable def gapCount (comparison : ℝ → ℝ → Prop) (exponent x : ℝ) : ℝ := by
  classical
  exact ↑((range (⌊x⌋₊ + 1)).filter fun n =>
    (Nat.nth Nat.Prime (n + 1) : ℝ) ≤ x ∧
      comparison ((Nat.nth Nat.Prime (n + 1) : ℝ) - Nat.nth Nat.Prime n)
        (Real.log x ^ exponent)).card

theorem main :
    ∀ α : ℝ, 0 < α →
      (fun x => gapCount (· ≤ ·) (1 - α) x) ~[atTop]
        (fun x => gapCount (· ≥ ·) (1 + α) x) := by
  sorry

end OMA.S_mo_332540
