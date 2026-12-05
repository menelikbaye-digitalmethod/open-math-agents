import Mathlib

/-!
# OEIS A264811: Stabilization of the alternating 3x + 1 and 5x + 1 process

Source: https://oeis.org/A264811

The entry's program divides even terms by 2 and alternates the two
odd-term updates, beginning with 3x + 1. Dividing by 2 keeps the phase.
The conjecture says every positive starting value reaches 1 or has
an eventually periodic trajectory.
-/

namespace OMA.S_oeis_a264811

def step (s : ℕ × Bool) : ℕ × Bool :=
  if Even s.1 then (s.1 / 2, s.2)
  else if s.2 then (5 * s.1 + 1, false) else (3 * s.1 + 1, true)

def term (n k : ℕ) : ℕ :=
  ((step^[k]) (n, false)).1

theorem main : ∀ n : ℕ, 0 < n →
    (∃ k : ℕ, 0 < k ∧ term n k = 1) ∨
      ∃ N T : ℕ, 0 < T ∧ ∀ k ≥ N, term n (k + T) = term n k := by
  sorry

end OMA.S_oeis_a264811
