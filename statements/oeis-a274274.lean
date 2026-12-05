import Mathlib

/-!
# OEIS A274274: ordered ways to write n as x^3 + y^2 + z^2 with y <= z

Source: https://oeis.org/A274274
Credit: @max-otc

The conjecture, for every nonnegative integer n, is the conjunction of three parts.
(i) a(n) > 0 or a(n-2) > 0; also a(n) > 0 or a(n-6) > 0; and if n = 2^k*(4m+1) then a(n) > 0 except for n in {813, 4404, 6420, 28804}.
(ii) n or n-3 is of the form x^3 + y^2 + 3*z^2.
(iii) for each d in {4, 5, 11, 12}, n or n-d is of the form x^3 + y^2 + 2*z^2.
Conventions: offset 0, x, y, z are natural numbers. A term such as a(n-2) is only used when n-2 >= 0, and likewise for the other differences.
-/

namespace OMA.S_oeis_a274274

/-- `a n` is the number of triples `(x,y,z)` of naturals with `x^3+y^2+z^2 = n` and `y ≤ z`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1)).filter
    (fun p => p.1^3 + p.2.1^2 + p.2.2^2 = n ∧ p.2.1 ≤ p.2.2)).card

/-- `rep c n` means `n = x^3 + y^2 + c*z^2` for some naturals `x y z`. -/
def rep (c n : ℕ) : Prop := ∃ x y z : ℕ, x^3 + y^2 + c * z^2 = n

theorem main : ∀ n : ℕ,
    (0 < a n ∨ (2 ≤ n ∧ 0 < a (n - 2))) ∧
    (0 < a n ∨ (6 ≤ n ∧ 0 < a (n - 6))) ∧
    (∀ k m : ℕ, n = 2^k * (4*m+1) →
        n ≠ 813 → n ≠ 4404 → n ≠ 6420 → n ≠ 28804 → 0 < a n) ∧
    (rep 3 n ∨ (3 ≤ n ∧ rep 3 (n - 3))) ∧
    (∀ d ∈ ({4, 5, 11, 12} : Finset ℕ), rep 2 n ∨ (d ≤ n ∧ rep 2 (n - d))) := by
  sorry

end OMA.S_oeis_a274274
