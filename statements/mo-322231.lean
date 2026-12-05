import Mathlib

/-!
# Representations by `x² + 25 y²`

Source: https://mathoverflow.net/questions/322231 (asked by Dr. Pi)
Credit: formalized by @fabiengrilleau

Let `r(n)` be the number of integer solutions `(x, y)` of `x² + 25 y² = n`, that is, of the
representations of `n` as a sum of two squares whose second square is divisible by `5`. The
question:

  Is there an explicit formula in the literature for `r(n)`? I would hope for something as nice
  as the formula for the representations as a sum of two squares, `Σ_{d ∣ n} χ(d)`, where `χ` is
  the non-principal character modulo `4`.

The asker is also interested in the forms `d₁² x² + d₂² y²`. No answer was posted when the page
was read on 2026-11-30 UTC. Of the three comments, one says that things are not so simple in
general and points to Cox's book on primes of the form `x² + n y²`, and one says: I believe that
the kind of formula you expect does not exist.

This statement is a partial answer, for the form `x² + 25 y²` only. Let `r₂(n)` be the number of
integer solutions of `x² + y² = n`. Then:
- if `n ≡ ±1 (mod 5)`, `r(n) = r₂(n) / 2`;
- if `n ≡ ±2 (mod 5)`, or if `5 ∣ n` and `25 ∤ n`, there is no solution;
- if `25 ∣ n`, `r(n) = r₂(n / 25)`.
With Jacobi's classical formula `r₂(n) = 4 Σ_{d ∣ n} χ(d)` (not part of this statement, and not
in Mathlib), this gives the kind of formula the asker hoped for: `r(n) = 2 Σ_{d ∣ n} χ(d)` when
`n ≡ ±1 (mod 5)`, and `r(n) = 4 Σ_{d ∣ n/25} χ(d)` when `25 ∣ n`. The general forms
`d₁² x² + d₂² y²` are not addressed. The proof (elementary, modulo `5`) is this submission's own.

Formalization. `R25 n` and `R2 n` are the sets of the integer solutions of `x² + 25 y² = n` and
`x² + y² = n`. `Set.ncard` is the number of elements of a set (it is `0` for an infinite set, so
the statement also says that both sets are finite).
-/

namespace OMA.S_mo_322231

/-- The integer solutions of `x² + 25 y² = n`. -/
def R25 (n : ℕ) : Set (ℤ × ℤ) := {p | p.1 ^ 2 + 25 * p.2 ^ 2 = n}

/-- The integer solutions of `x² + y² = n`. -/
def R2 (n : ℕ) : Set (ℤ × ℤ) := {p | p.1 ^ 2 + p.2 ^ 2 = n}

theorem main : ∀ n : ℕ,
    (R25 n).Finite ∧ (R2 n).Finite ∧
    ((n % 5 = 1 ∨ n % 5 = 4) → 2 * (R25 n).ncard = (R2 n).ncard) ∧
    ((n % 5 = 2 ∨ n % 5 = 3) → R25 n = ∅) ∧
    (5 ∣ n → ¬ 25 ∣ n → R25 n = ∅) ∧
    (25 ∣ n → (R25 n).ncard = (R2 (n / 25)).ncard) := by
  sorry

end OMA.S_mo_322231
