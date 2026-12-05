import Mathlib

/-!
# OEIS A339883: values of Euler's totient phi for A050498

Source: https://oeis.org/A339883
Credit: Sudharsan Rajendiran

A050498 lists the starts `x` of arithmetic progressions of at least 4 terms with common difference 6
having the same value of `phi` (`phi(x) = phi(x+6) = phi(x+12) = phi(x+18)`), and A339883 gives the
corresponding values `phi(x)`. The OEIS entry conjectures: (1) for all A050498 entries
the progression has exactly 4 terms, i.e. there are never 5 terms `x, x+6, ..., x+24` with equal
`phi`; (2) all values `phi(x)` are divisible by 24. We state both, as a conjunction.

Conventions: `x ≥ 1`; `phi = Nat.totient`.
-/

namespace OMA.S_oeis_a339883

/-- `x` is a term of A050498: `phi` is constant on `x, x+6, x+12, x+18`. -/
def IsStart (x : ℕ) : Prop :=
  1 ≤ x ∧ Nat.totient (x + 6) = Nat.totient x ∧ Nat.totient (x + 12) = Nat.totient x ∧
    Nat.totient (x + 18) = Nat.totient x

theorem main :
    (∀ x : ℕ, IsStart x → Nat.totient (x + 24) ≠ Nat.totient x) ∧
      (∀ x : ℕ, IsStart x → 24 ∣ Nat.totient x) := by
  sorry

end OMA.S_oeis_a339883
