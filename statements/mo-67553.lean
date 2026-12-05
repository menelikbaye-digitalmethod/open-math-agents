import Mathlib

/-!
# The identity behind the product rule and the covariance formula

Source: https://mathoverflow.net/questions/67553
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question starts from the "simple identity"
`(f(x) - a)(g(x) - b) + a(g(x) - b) + b(f(x) - a) = f(x) g(x) - a b`, and says that when `a`, `b`
are the averages of `f`, `g`, averaging the whole expression yields
`cov(f,g) = E(fg) - E(f)E(g)`, where `cov(f,g)` is the average of the first term.

What is formalized: (1) the pointwise identity in an arbitrary commutative ring, and (2) its
averaged version for functions `f, g : Fin n → ℝ` on a finite uniform probability space
(`n ≥ 1`, `E h = (∑ i, h i) / n`): the average of `(f - E f)(g - E g)` equals
`E(fg) - E f * E g`.
What is NOT formalized: the local version (the product rule for derivatives via the limit
`Δx → 0`) and the broader question about a general pattern.
-/

namespace OMA.S_mo_67553

theorem main :
    (∀ (R : Type) [CommRing R] (fx gx a b : R),
      (fx - a) * (gx - b) + a * (gx - b) + b * (fx - a) = fx * gx - a * b) ∧
    (∀ (n : ℕ), 0 < n → ∀ f g : Fin n → ℝ,
      (∑ i, (f i - (∑ j, f j) / n) * (g i - (∑ j, g j) / n)) / n =
        (∑ i, f i * g i) / n - ((∑ j, f j) / n) * ((∑ j, g j) / n)) := by
  sorry

end OMA.S_mo_67553
