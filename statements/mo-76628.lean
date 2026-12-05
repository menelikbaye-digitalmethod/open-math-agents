import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

/-!
# Hilbert class field of Quadratic fields

Source: https://mathoverflow.net/questions/76628
Credit: @yhay81

The question asks how to find the Hilbert class field of a quadratic field. On the way it
says: if `4 ∣ d - 1`, then `ℚ(√d, i)` lies in the Hilbert class field of `ℚ(√-d)`, and
therefore `ℚ(√-d)` is not a UFD (meaning its ring of integers). A comment gives the elementary
reason: `2` is not a norm.

Stated here: the conclusion, for the ring `ℤ[√-d]` (Mathlib's `ℤ√(-d)`). For every natural
number `d > 1` with `d ≡ 1 (mod 4)`, the ring `ℤ[√-d]` is not a unique factorization domain.
When `d` is squarefree, `-d ≡ 3 (mod 4)` and `ℤ[√-d]` is the ring of integers of `ℚ(√-d)`;
for `d` not squarefree the statement is about `ℤ[√-d]` itself. The case `d = 1` is excluded,
since `ℤ[i]` is a UFD. Mathlib has no integral-domain instance for `ℤ√(-d)`, so the theorem
takes it as an argument (it holds, because the norm `a² + d b²` is zero only at `0`).

Not stated here: the Hilbert class field claims, and the question about bounds on their
degrees.
-/

namespace OMA.S_mo_76628

/-- For `d > 1` with `d ≡ 1 (mod 4)`, `ℤ[√-d]` is not a UFD. -/
theorem main :
    ∀ d : ℕ, 1 < d → d % 4 = 1 → ∀ (_ : IsDomain (ℤ√(-(d : ℤ)))),
      ¬ UniqueFactorizationMonoid (ℤ√(-(d : ℤ))) := by
  sorry

end OMA.S_mo_76628
