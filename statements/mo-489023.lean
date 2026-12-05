import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Finite groups acting on meromorphic functions on a Riemann surface

Source: https://mathoverflow.net/questions/489023 (2025).
Credit: @yhay81

The question asks when a meromorphic function `f` on a compact Riemann surface `X` whose divisor
is invariant under a finite group `G ⊆ Aut(X)` is itself `G`-invariant. As an easy
counterexample the question takes `G = ℤ/2ℤ` acting on `ℙ¹(ℂ)` by `σ(z) = -z`, and states: "if
the divisor of a rational function `f` is `G`-invariant, then `f` is even or odd (and
conversely)". So the odd rational functions have invariant divisor without being invariant.

That claim is stated here. A nonzero rational function is written `f = p/q` with nonzero
`p, q ∈ ℂ[X]`; its order at `a ∈ ℂ` is `m_p(a) - m_q(a)`, with `m` the root multiplicity. The
point `∞` is fixed by `σ`, so `σ`-invariance of the divisor means
`m_p(a) - m_q(a) = m_p(-a) - m_q(-a)` for every `a ∈ ℂ`. The function is even or odd when
`f(-z) = ± f(z)`, i.e. `p(-X) q(X) = ± p(X) q(-X)` (`p.comp (-X)` is `p(-X)`).

Not stated here: the general question for other surfaces and groups (the comments relate it to
`X/G` and to `H¹(G, ℂ^×)`).
-/

namespace OMA.S_mo_489023

open Polynomial

/-- A rational function `p/q` on `ℙ¹(ℂ)` has divisor invariant under `z ↦ -z` if and only if it
is even or odd. -/
theorem main :
    ∀ p q : ℂ[X], p ≠ 0 → q ≠ 0 →
      ((∀ a : ℂ, (p.rootMultiplicity a : ℤ) - q.rootMultiplicity a =
          (p.rootMultiplicity (-a) : ℤ) - q.rootMultiplicity (-a)) ↔
        (p.comp (-X) * q = p * q.comp (-X) ∨ p.comp (-X) * q = -(p * q.comp (-X)))) := by
  sorry

end OMA.S_mo_489023
