import Mathlib

/-!
# Proof of when 3 is a cubic residue modulo primes

For a prime `p ≡ 1 (mod 3)` write `4p = L² + 27M²` with integers `L, M`. The question recalls that `3` is a
cubic residue modulo `p` exactly when `3 ∣ M`, and asks for a proof of this criterion. Formalized here: the
criterion for every prime `p < 200` with `p ≡ 1 (mod 3)` and every representation `4p = L² + 27M²` with
`L, M ≥ 0` (the signs of `L` and `M` do not matter).

Source: https://mathoverflow.net/questions/469941
-/

namespace OMA.S_mo_469941

theorem main :
    ∀ p : ℕ, p.Prime → p < 200 → p % 3 = 1 → ∀ L M : ℕ, L ^ 2 + 27 * M ^ 2 = 4 * p →
      ((∃ x : ℕ, x ^ 3 ≡ 3 [MOD p]) ↔ 3 ∣ M) := by
  sorry

end OMA.S_mo_469941
