import Mathlib

/-!
# Smooth numbers in short intervals

Source: https://mathoverflow.net/questions/423766

The explicit question is whether, for each fixed d ≥ 2, every sufficiently far out
half-open interval of length x / (log x)^(d - 1) contains a positive integer whose
prime factors are at most the d-th prime. Mathlib indexes primes from zero and uses
a strict upper bound on prime factors in `Nat.smoothNumbers`.
-/

namespace OMA.S_mo_423766

open Filter

theorem main :
    ∀ d : ℕ, 2 ≤ d → ∀ᶠ x : ℝ in atTop,
      ∃ n ∈ Nat.smoothNumbers (Nat.nth Nat.Prime (d - 1) + 1),
        (n : ℝ) ∈ Set.Ico x (x + x / Real.log x ^ (d - 1)) := by
  sorry

end OMA.S_mo_423766
