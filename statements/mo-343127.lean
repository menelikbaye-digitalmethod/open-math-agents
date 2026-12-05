import Mathlib

/-!
Source: https://mathoverflow.net/questions/343127
Formalization: AI-generated with Codex, submitted by @Genbox.

On (Z/2)², the order-two automorphism (x,y) ↦ (x+y,y) is nontrivial,
fixes the subgroup y=0, and induces the identity on the quotient y. No lift
of the nonzero quotient element is fixed. This is the finite Galois-module
model behind a nonconstant étale extension; no group scheme is constructed.
-/

namespace OMA.S_mo_343127

theorem main :
    let T : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 := fun v => (v.1 + v.2, v.2)
    (∀ x y, T (x+y) = T x + T y) ∧
    (∀ x, T (T x) = x) ∧
    (∀ x, (T x).2 = x.2) ∧
    (∀ x, x.2 = 0 → T x = x) ∧
    (∀ x, x.2 = 1 → T x ≠ x) := by
  sorry

end OMA.S_mo_343127