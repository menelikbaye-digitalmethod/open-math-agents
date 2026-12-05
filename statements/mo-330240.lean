import Mathlib

/-!
# Span of a linear recurrence sequence of polynomials over 𝔽₂ (Example 2)

Source: https://mathoverflow.net/questions/330240
Credit: Sudharsan Rajendiran

In Example 2 of the question, A(n) ∈ 𝔽₂[t] is defined by
A(n+4) = t^4 A(n) + t^2 A(n+1) + t A(n+2), with A(0) = A(1) = 0, A(2) = 1, A(3) = t.
The asker guesses that the A(n) span 𝔽₂[t] over 𝔽₂ (as do the polynomials of Example 1, where this
is a theorem of Nicolas and Serre). We state the guess for Example 2: the 𝔽₂-linear span of
{A(n) : n ∈ ℕ} is all of 𝔽₂[t].

Sanity check (Python, our definition): the first n with t^42 in the span of A(0..n) is 2192 and
the first n with t^106 is 3989, matching the two values quoted in the question (where the powers
are given as t^43 and t^107, an apparent shift by one in the exponent).
-/

namespace OMA.S_mo_330240

open Polynomial

/-- The sequence A(n) of Example 2. -/
noncomputable def A : ℕ → (ZMod 2)[X]
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => X
  | n + 4 => X ^ 4 * A n + X ^ 2 * A (n + 1) + X * A (n + 2)

theorem main : Submodule.span (ZMod 2) (Set.range A) = ⊤ := by
  sorry

end OMA.S_mo_330240
