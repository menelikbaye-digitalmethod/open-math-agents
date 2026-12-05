import Mathlib

/-!
# GRH for nontrivial primitive Dirichlet L-functions implies RH?

Source: https://mathoverflow.net/questions/141757

The question asks whether one can show that if the Riemann hypothesis holds for the Dirichlet
L-functions of all primitive Dirichlet characters, excluding the trivial character (the
character `1` of modulus `1`, whose L-function is the Riemann zeta function), then the Riemann
hypothesis holds for the Riemann zeta function. The question asks whether this implication
holds, so `main` states the implication.

Conventions.
* Dirichlet characters are Mathlib's `DirichletCharacter ℂ q` for a modulus `q ≥ 1`, their
  L-functions are `DirichletCharacter.LFunction` (the meromorphic continuation, entire for
  `χ ≠ 1`), and primitivity is `DirichletCharacter.IsPrimitive`. The excluded trivial
  character is expressed as `χ ≠ 1`: for `q = 1` the only character is `1`, and for `q > 1`
  the principal character is not primitive, so the characters allowed are exactly the
  primitive characters other than the trivial one.
* The Riemann hypothesis for `L(s, χ)` with `χ` primitive and nontrivial is stated as: every
  zero `s` with `0 < Re s < 1` satisfies `Re s = 1/2`. For such `χ` this is the usual GRH,
  since `L(s, χ)` has no zeros with `Re s ≥ 1` and its zeros with `Re s ≤ 0` are exactly the
  trivial zeros (non-positive even integers for even `χ`, negative odd integers for odd `χ`).
* The conclusion is Mathlib's `RiemannHypothesis`.
-/

namespace OMA.S_mo_141757

theorem main :
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      ∀ s : ℂ, χ.LFunction s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) →
    RiemannHypothesis := by
  sorry

end OMA.S_mo_141757
