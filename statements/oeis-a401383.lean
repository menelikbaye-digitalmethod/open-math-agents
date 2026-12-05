import Mathlib

/-!
# Every prime iteration count occurs

Source: https://oeis.org/A401383
Conjecture: Paolo Xausa

An iterate counts only when the quotient is an integer prime.
The first attempted step is included in the termination test.
-/

namespace OMA.S_oeis_a401383

open Function
open scoped Classical

def advance (n : ℕ) : Option ℕ :=
  let u := n ^ 2 + n + 1
  if 3 ∣ u ∧ (u / 3).Prime then some (u / 3) else none

def orbitStep (n : Option ℕ) : Option ℕ :=
  n.bind advance

theorem main : ∀ k : ℕ, ∃ n m : ℕ, orbitStep^[k] (some n) = some m ∧ advance m = none := by
  sorry

end OMA.S_oeis_a401383
