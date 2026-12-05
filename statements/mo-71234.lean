import Mathlib

/-!
# A finite binomial sum

For n = 3 and m = 2, the first sum in the question simplifies to the
polynomial on the right. The generalized binomial coefficient is expanded
as binom(u, 2) = u * (u - 1) / 2; the factor 2! cancels its denominator.

Source: https://mathoverflow.net/questions/71234
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_71234

theorem main : ∀ a x : ℝ,
    (∑ k ∈ Finset.range 4, (Nat.choose 3 k : ℝ) *
      ((a * k) * (a * k - 1)) * x ^ k) =
    3 * a * x * ((a - 1) + 2 * (2 * a - 1) * x + (3 * a - 1) * x ^ 2) := by sorry

end OMA.S_mo_71234