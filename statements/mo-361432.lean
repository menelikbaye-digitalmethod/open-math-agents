import Mathlib

/-!
# Asymptotic count of sums of consecutive primes

Source: https://mathoverflow.net/questions/361432
Author: David Corwin

The counting function counts each integer once, even if it has several
representations. The statement formalizes the specific asymptotic
proposed in the post. A block may consist of one prime.
-/

namespace OMA.S_mo_361432

open Asymptotics Filter Finset

noncomputable def countSums (x : ℝ) : ℝ := by
  classical
  exact ↑((range (⌊x⌋₊ + 1)).filter fun m =>
    ∃ i j : ℕ, i ≤ j ∧ (∑ k ∈ Icc i j, Nat.nth Nat.Prime k) = m).card

theorem main :
    ∃ r : ℝ, 1 ≤ r ∧ countSums ~[atTop] (fun x : ℝ => r * x / Real.log x) := by
  sorry

end OMA.S_mo_361432
