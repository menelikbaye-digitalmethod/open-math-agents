import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Topology.Algebra.Ring.Real

/-!
# A sequence of intermediate growth that is periodic modulo almost all primes

Source — https://mathoverflow.net/questions/212062

Intermediate growth means eventual growth above every polynomial and
below every exponential with base greater than one. Periodicity here holds
from the first term, and the positive period is allowed to depend on the prime.
-/

namespace OMA.S_mo_212062

open Filter

theorem main :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      (∀ k : ℕ, ∀ᶠ n : ℕ in atTop, n ^ k < a n) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (a n : ℝ) < (1 + ε) ^ n) ∧
      ∃ bound : ℕ, ∀ p : ℕ, bound ≤ p → p.Prime →
        ∃ t : ℕ, 0 < t ∧ ∀ n : ℕ, a (n + t) ≡ a n [MOD p] := by
  sorry

end OMA.S_mo_212062
