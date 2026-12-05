import Mathlib

/-!
# OEIS A272979: universal forms a x^2 + b y^2 + c z^3 + d w^4

Source: https://oeis.org/A272979
Credit: Sudharsan Rajendiran

A272979(n) is the number of ways to write `n` as `x^2 + 2y^2 + 3z^3 + 4w^4` with `x, y, z, w`
nonnegative integers. The entry (Zhi-Wei Sun) conjectures: for positive integers `a, b, c, d`, any
natural number can be written as `a x^2 + b y^2 + c z^3 + d w^4` with `x, y, z, w` nonnegative
integers if and only if `(a, b, c, d)` is among 49 listed quadruples. We state this conjecture.

Conventions: the listed quadruples all have `a ≤ b`, and the form is symmetric in `(a, x)` and
`(b, y)`; the classification is therefore up to this swap, and we state it for `a ≤ b` (for example
`(2, 1, 1, 1)`, the swap of the listed `(1, 2, 1, 1)`, is also universal). Universality means
`∀ n : ℕ, ∃ x y z w : ℕ, n = a x^2 + b y^2 + c z^3 + d w^4`.
-/

namespace OMA.S_oeis_a272979

/-- The 49 conjectured quadruples `(a, b, c, d)` with `a ≤ b`. -/
def known : Finset (ℕ × ℕ × ℕ × ℕ) :=
  {(1, 2, 1, 1), (1, 3, 1, 1), (1, 6, 1, 1), (2, 3, 1, 1), (2, 4, 1, 1), (1, 1, 2, 1),
   (1, 4, 2, 1), (1, 2, 3, 1), (1, 2, 4, 1), (1, 2, 12, 1), (1, 1, 1, 2), (1, 2, 1, 2),
   (1, 3, 1, 2), (1, 4, 1, 2), (1, 5, 1, 2), (1, 11, 1, 2), (1, 12, 1, 2), (2, 4, 1, 2),
   (3, 5, 1, 2), (1, 1, 4, 2), (1, 1, 1, 3), (1, 2, 1, 3), (1, 3, 1, 3), (1, 2, 4, 3),
   (1, 2, 1, 4), (1, 3, 1, 4), (2, 3, 1, 4), (1, 1, 2, 4), (1, 2, 2, 4), (1, 8, 2, 4),
   (1, 2, 3, 4), (1, 1, 1, 5), (1, 2, 1, 5), (2, 3, 1, 5), (2, 4, 1, 5), (1, 3, 2, 5),
   (1, 1, 1, 6), (1, 3, 1, 6), (1, 1, 2, 6), (1, 2, 1, 8), (1, 2, 4, 8), (1, 2, 1, 10),
   (1, 1, 2, 10), (1, 2, 1, 11), (2, 4, 1, 11), (1, 2, 1, 12), (1, 1, 2, 13), (1, 2, 1, 14),
   (1, 2, 1, 15)}

theorem main :
    ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → a ≤ b →
      ((∀ n : ℕ, ∃ x y z w : ℕ, n = a * x ^ 2 + b * y ^ 2 + c * z ^ 3 + d * w ^ 4) ↔
        (a, b, c, d) ∈ known) := by
  sorry

end OMA.S_oeis_a272979
