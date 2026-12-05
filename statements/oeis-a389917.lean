import Mathlib

/-!
# OEIS A389917: odd numbers m such that the Stern polynomial B(m, x) is reducible

Source: https://oeis.org/A389917
Credit: Sudharsan Rajendiran

The Stern polynomials are `B(0, x) = 0`, `B(1, x) = 1`, `B(2n, x) = x B(n, x)`,
`B(2n+1, x) = B(n, x) + B(n+1, x)`. A389917 lists the odd `m` for which `B(m, x)` is reducible.
The OEIS entry notes that the conjecture of Ulas and Ulas (all primes `p` have `B(p, x)` irreducible,
see A186891) implies that this sequence contains only composite numbers. We state the Ulas-Ulas
conjecture: for every prime `p`, `B(p, x)` is irreducible in `ℤ[x]` (for `p = 2`, `B(2, x) = x`).
Since every `B(n, x)` with `n ≥ 1` has coefficients in `{0, 1, ...}` with some coefficient 1, it is
primitive, so irreducibility over `ℤ` and over `ℚ` agree for these polynomials.

Conventions: `B` is computed with a fuel argument: `Bf f n` follows the recursion while fuel
remains; `B n = Bf n n`, and `n` units of fuel suffice since each step at least halves the argument
(`n / 2 + 1 < n` for `n ≥ 3`).
-/

namespace OMA.S_oeis_a389917

open Polynomial in
/-- The Stern polynomial recursion with fuel `f`. -/
noncomputable def Bf : ℕ → ℕ → Polynomial ℤ
  | 0, _ => 0
  | f + 1, n =>
    if n = 0 then 0
    else if n = 1 then 1
    else if n % 2 = 0 then X * Bf f (n / 2)
    else Bf f (n / 2) + Bf f (n / 2 + 1)

/-- The Stern polynomial `B(n, x)`. -/
noncomputable def B (n : ℕ) : Polynomial ℤ := Bf n n

theorem main : ∀ p : ℕ, p.Prime → Irreducible (B p) := by
  sorry

end OMA.S_oeis_a389917
