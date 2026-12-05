import Mathlib

/-!
# Nonzero principal ideals meeting nontrivially, and irreducibility of the zero ideal

The question recalls that in an integral domain D any two nonzero principal ideals have nonzero
intersection, and asks for general conditions on a commutative ring with 1 under which
`<a> ∩ <b> ≠ 0` for all nonzero `a, b`, other than "0 is an irreducible ideal". This file
formalizes only the background facts stated or implicit in the question (not the open-ended
search for further conditions): (1) in a domain, `<a> ∩ <b> ≠ 0` for nonzero `a, b`; and
(2) in a nontrivial commutative ring, the property "`<a> ∩ <b> ≠ 0` for all nonzero `a, b`" holds
if and only if the zero ideal is meet-irreducible (`InfIrred ⊥`), i.e. it is not the intersection
of two strictly larger ideals (and is not the whole ring).

Source: https://mathoverflow.net/questions/232949
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_232949

theorem main :
    (∀ (D : Type) [CommRing D] [IsDomain D] (a b : D), a ≠ 0 → b ≠ 0 →
      Ideal.span {a} ⊓ Ideal.span {b} ≠ (⊥ : Ideal D)) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      (∀ a b : R, a ≠ 0 → b ≠ 0 → Ideal.span {a} ⊓ Ideal.span {b} ≠ (⊥ : Ideal R)) ↔
        InfIrred (⊥ : Ideal R)) := by sorry

end OMA.S_mo_232949
