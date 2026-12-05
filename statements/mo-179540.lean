import Mathlib

/-!
# Prime order elements in GL(n, ℤ)

Source: https://mathoverflow.net/questions/179540

The question asks what is known about the elements of prime order `p` in `GL(n, ℤ)`, and
states the known fact: `GL(n, ℤ)` has an element of prime order `p` iff `p - 1 ≤ n`.

`main` states this fact: for every natural number `n` and every prime `p`, there is an
invertible `n × n` integer matrix of order exactly `p` if and only if `p - 1 ≤ n`.
A disproof would exhibit `n` and a prime `p` for which the equivalence fails.

Formalization notes:
- `GL(n, ℤ)` is `GL (Fin n) ℤ`, the units of the ring of `n × n` integer matrices.
- Element of order `p` means `orderOf A = p` (exact order, as in the source).
- `p - 1` is natural subtraction; since `p` is prime, `p ≥ 2` so no truncation happens.
- `n = 0` is allowed: `GL (Fin 0) ℤ` is trivial and `p - 1 ≤ 0` fails, consistent with the claim.
-/

namespace OMA.S_mo_179540

theorem main : ∀ (n p : ℕ), p.Prime →
    ((∃ A : GL (Fin n) ℤ, orderOf A = p) ↔ p - 1 ≤ n) := by sorry

end OMA.S_mo_179540
