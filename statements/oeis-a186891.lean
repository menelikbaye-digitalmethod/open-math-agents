import Mathlib

/-!
# A186891: Numbers m such that the Stern polynomial B(m,x) is irreducible.

Source: https://oeis.org/A186891
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A186891 (T. D. Noe, Feb 28 2011), first comment: Ulas
and Ulas conjecture that all primes are here.

Conventions:
* The sequence has offset 1 (data 1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 25, 29, ...).
* The Stern polynomials are B(0) = 0, B(1) = 1, B(2n) = x B(n), B(2n+1) = B(n) + B(n+1), over ℤ
  (helper `stern`; for odd n + 2 the recursion uses (n+1)/2 = n' and (n+3)/2 = n' + 1 with n' =
  (n+2)/2). The conjecture says that B(p, x) is irreducible (`Irreducible` in `Polynomial ℤ`) for
  every prime p (for odd p the constant term is 1, so the polynomial is primitive and
  irreducibility over ℤ is irreducibility over ℚ).
-/

namespace OMA.S_oeis_a186891

open Polynomial in
/-- The Stern polynomials B(n, x) (A125184). -/
noncomputable def stern : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 1
  | (n + 2) =>
    if (n + 2) % 2 = 0 then X * stern ((n + 2) / 2) else stern ((n + 1) / 2) + stern ((n + 3) / 2)
decreasing_by all_goals omega

/-- The conjecture recorded in A186891. -/
theorem main : ∀ p : ℕ, p.Prime → Irreducible (stern p) := by
  sorry

end OMA.S_oeis_a186891
