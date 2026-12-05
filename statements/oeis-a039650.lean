import Mathlib

/-!
# OEIS A039650: greatest starting value for each terminal prime

Sources: https://oeis.org/A039650 and https://oeis.org/A229487
Credit: @JensFred

A039650 iterates x ↦ φ(x) + 1 from a positive integer until it reaches
a prime, which is a fixed point. Its comment points to A229487 for the
conjectured greatest starting value for each prime. Here the set being
maximized consists of every positive starting value that reaches p, even
if that takes zero steps. This states the existence of those maxima
without assuming the published numerical values.
-/

namespace OMA.S_oeis_a039650

def phiPlusOne (n : ℕ) : ℕ := Nat.totient n + 1

def startingValues (p : ℕ) : Set ℕ :=
  {n | 0 < n ∧ ∃ k : ℕ, (phiPlusOne^[k]) n = p}

theorem main : ∀ p : ℕ, Nat.Prime p →
    ∃ n : ℕ, IsGreatest (startingValues p) n := by
  sorry

end OMA.S_oeis_a039650
