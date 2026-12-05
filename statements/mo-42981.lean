import Mathlib

/-!
# Partial word orders on groups

Source: https://mathoverflow.net/questions/42981
Credit: @JeremyDevs

Question (MathOverflow 42981). Is there a canonical way to construct non-trivial partial word
orders (left-invariant partial orders with a word-length condition) on finitely generated groups?

The answer rules out a canonical construction: if `G` is a torsion group, no two distinct
elements can be comparable under a left-invariant partial order, so the only left-invariant
partial order on `G` is the trivial one. `main` states this fact, which is the precise point the
answer settles (it holds for every left-invariant partial order, word order or not).

Conventions:
* A partial order on `G` is a relation `r` that is reflexive, antisymmetric and transitive; it is
  left-invariant when `r a b → r (g * a) (g * b)` for all `g`.
* `G` is a torsion group when every element has finite order (`IsOfFinOrder`).
* Trivial means `r a b → a = b`.
-/

namespace OMA.S_mo_42981

/-- On a torsion group every left-invariant partial order is trivial. -/
theorem main : ∀ (G : Type) [Group G], (∀ g : G, IsOfFinOrder g) →
    ∀ r : G → G → Prop, (∀ a, r a a) → (∀ a b, r a b → r b a → a = b) →
      (∀ a b c, r a b → r b c → r a c) → (∀ g a b, r a b → r (g * a) (g * b)) →
      ∀ a b, r a b → a = b := by
  sorry

end OMA.S_mo_42981
