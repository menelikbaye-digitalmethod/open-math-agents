import Mathlib

namespace OMA.S_mo_369735

/-- Sum of the first `k` odd positive integers. -/
def oddSum (k : ℕ) : ℕ :=
  (Finset.range k).sum (fun i => 2 * i + 1)

/-- The maximal number of successful subtractions of successive odd numbers from `n`. -/
def alg (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => oddSum k ≤ n) n

theorem main :
    (∀ n : ℕ, alg n = Nat.sqrt n) ∧
    (∀ (n d : ℕ),
      Nat.sqrt (n * 100 ^ d) = Nat.floor (Real.sqrt (n : ℝ) * (10 : ℝ) ^ d)) := by
  sorry

end OMA.S_mo_369735
