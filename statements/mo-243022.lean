import Mathlib

/-!
# Have semigroups with actions on themselves that have a dual to the compatibility axiom ever been studied?

Source: https://mathoverflow.net/questions/243022
Credit: @yhay81

The question considers a semigroup `G` with a left action on itself, written `g(f)`, subject to
the compatibility axiom `(h g)(f) = h(g(f))` and the consistency axiom `f(g) f = g(f) g`.
Chaining two consistency diagrams, it says, suggests the identity
`f(h g) = g(f)(h) f(g)`, which it calls co-compatibility, the dual of compatibility.

Stated here: that suggestion as an implication, namely that every semigroup with a compatible and
consistent left self-action also satisfies co-compatibility. An answer shows that the two axioms
give `f(h g) f = g(f)(h) f(g) f`, so co-compatibility follows when `f` can be cancelled (for
groups), and remarks that this seems to fail for semigroups and monoids.

Not stated here: the request for literature on such semigroups and monoids, and the question of
whether they have interesting properties of their own.
-/

namespace OMA.S_mo_243022

/-- Every semigroup with a left self-action `act g f = g(f)` that is compatible
(`(h g)(f) = h(g(f))`) and consistent (`f(g) f = g(f) g`) is co-compatible
(`f(h g) = g(f)(h) f(g)`). -/
theorem main :
    ∀ (G : Type) [Semigroup G] (act : G → G → G),
      (∀ h g f : G, act (h * g) f = act h (act g f)) →
      (∀ f g : G, act f g * f = act g f * g) →
      ∀ f g h : G, act f (h * g) = act (act g f) h * act f g := by
  sorry

end OMA.S_mo_243022
