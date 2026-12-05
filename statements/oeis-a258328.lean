import Mathlib

/-!
# OEIS A258328: L.g.f. log(1 + Sum_{n>=1} x^(n^2) + x^(3 n^2))

Source: https://oeis.org/A258328
Credit: Sudharsan Rajendiran

A258328 (offset 1) is defined by the logarithmic generating function
`Sum_{n>=1} a(n) x^n/n = log(1 + Sum_{n>=1} (x^(n^2) + x^(3 n^2)))`. Paul D. Hanna conjectured
(Jun 2015): `a(n) = -1` iff `n = 2^k` with `k >= 1`; and `a(n) = +1` (for `n > 1`) exactly at the
primes `p` such that 3 is not a square mod `p` (A003630). We state both, the first for all `n >= 1`,
the second for all `n >= 2` (the entry's exception at the start of the sequence is `a(1) = 1`).

Conventions: `F = 1 + Sum_{n>=1} (x^(n^2) + x^(3 n^2))` in `ℚ⟦X⟧` (the exponents `n^2` and `3 m^2`
never coincide, so every coefficient is 0 or 1). Since `log F = Sum a(n) x^n/n`, we have
`a(n) = [x^n] x F'/F`, which is how `a` is defined. 3 is a square mod `p` is `IsSquare (3 : ZMod p)`
(for `p = 2, 3` it is, and indeed A003630 starts at 5).
-/

namespace OMA.S_oeis_a258328

open PowerSeries

/-- `F = 1 + Sum_{n>=1} (x^(n^2) + x^(3 n^2))`. -/
noncomputable def F : ℚ⟦X⟧ :=
  PowerSeries.mk fun m =>
    if m = 0 then 1
    else (if IsSquare m then 1 else 0) + (if 3 ∣ m ∧ IsSquare (m / 3) then 1 else 0)

/-- A258328(n) = `n [x^n] log F = [x^n] x F'/F`. -/
noncomputable def a (n : ℕ) : ℚ := coeff n (X * derivative ℚ F * F⁻¹)

theorem main :
    (∀ n : ℕ, 1 ≤ n → (a n = -1 ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k)) ∧
      (∀ n : ℕ, 2 ≤ n → (a n = 1 ↔ n.Prime ∧ ¬ IsSquare (3 : ZMod n))) := by
  sorry

end OMA.S_oeis_a258328
