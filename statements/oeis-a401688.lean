import Mathlib

/-!
# Alternating opposite residues among consecutive primes

Source: https://oeis.org/A401688
Original conjecture: https://www.primepuzzles.net/conjectures/conj_092.htm
Conjecture: Paolo P. Lava

A string of length k starts at the zero-based prime index i.
Divisibility of each adjacent sum forces the residues to alternate
between the first residue and its additive inverse.
-/

namespace OMA.S_oeis_a401688

theorem main : ∀ m k : ℕ, 0 < m → 1 < k → ∃ i : ℕ,
    ∀ j : ℕ, j + 1 < k → m ∣ Nat.nth Nat.Prime (i + j) + Nat.nth Nat.Prime (i + j + 1) := by
  sorry

end OMA.S_oeis_a401688
