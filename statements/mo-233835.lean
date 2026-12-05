import Mathlib

/-!
# Reducible polynomial compositions
Let `f` be an integer polynomial of degree `n >= 2`. The question observes that taking
`g(x) = f(x) + x` makes `f(g(x))` divisible by `f(x)`, while `f(f(x) + x)` has degree `n^2`.

This file formalizes exactly these two stated observations (divisibility of `f ∘ (f + X)` by
`f`, and the degree `n^2`). The open problem asked (a factorization of `f ∘ g` into factors
of comparable degrees, for a suitable `g`) is not claimed.

Source: https://mathoverflow.net/questions/233835

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_233835

open Polynomial

theorem main : ∀ f : ℤ[X], 2 ≤ f.natDegree →
    f ∣ f.comp (f + X) ∧ (f.comp (f + X)).natDegree = f.natDegree ^ 2 := by sorry

end OMA.S_mo_233835
