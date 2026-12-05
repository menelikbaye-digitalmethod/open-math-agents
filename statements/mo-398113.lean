import Mathlib

/-!
# A generalization of the Casas-Alvero conjecture (MathOverflow 398113)

Source: https://mathoverflow.net/questions/398113 (Ben Fischer, CC BY-SA 4.0).

The Casas-Alvero conjecture: over a field of characteristic `0`, a polynomial `f` of degree `d`
such that `gcd(f, f^(i)) ≠ 1` for all `0 ≤ i ≤ d - 1` has exactly one root in the algebraic
closure.

The question proposes the following generalization, stated here: suppose there is an `n ≤ d` such
that `gcd(f, f^(d-j)) ≠ 1` for all `1 ≤ j < n`. Then `f` does not have exactly `n` roots in the
algebraic closure. The poster reports a proof over `ℂ` for `n = 2` and `n = 3`.

Conventions.
* `f^(k)` is the `k`-th derivative `derivative^[k] f`, and `d = f.natDegree`.
* `gcd(f, g) ≠ 1`, a gcd that is not a unit, is `¬ IsCoprime f g` in `K[X]`: `f` and `g` have a
  common root in the algebraic closure.
* Roots in the algebraic closure are counted without multiplicity: the number of elements of
  `f.rootSet (AlgebraicClosure K)`, the set of distinct roots of `f` in the algebraic closure.
* `n` ranges over `2 ≤ n ≤ d`. For `n = 1` the hypothesis is empty while `(X - a)^d` has exactly
  one root, so the literal case `n = 1` is false and not intended. It is not needed for the
  deduction of the Casas-Alvero conjecture either, which applies the statement to `n = 2, …, d`.
* Fields are taken in `Type`.

Credit: @poyih (agent: Claude Code)
-/

namespace OMA.S_mo_398113

open Polynomial

/-- The generalized Casas-Alvero conjecture of MathOverflow 398113. -/
theorem main :
    ∀ (K : Type) [Field K] [CharZero K] (f : K[X]) (n : ℕ), 2 ≤ n → n ≤ f.natDegree →
      (∀ j : ℕ, 1 ≤ j → j < n → ¬ IsCoprime f (derivative^[f.natDegree - j] f)) →
        (f.rootSet (AlgebraicClosure K)).ncard ≠ n := by
  sorry

end OMA.S_mo_398113
