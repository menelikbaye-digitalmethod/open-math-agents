import Mathlib

/-!
# Group acting freely on tree

Source: https://mathoverflow.net/questions/284165
Credit: @marcusbuffett

The Bass–Serre freeness implication fails for the stated notion of an
ordered tree. The group of integer pairs acts freely by translations
on the lexicographically ordered integer pairs. This poset is a chain,
so its principal lower sets are chains and all pairs have a common
lower bound. The action preserves order and has trivial stabilizers,
but the acting group is abelian and noncyclic.
-/

namespace OMA.S_mo_284165

/-- The two order-theoretic axioms in the question. -/
def OrderedTree (T : Type*) [PartialOrder T] : Prop :=
  (∀ t u v : T, u ≤ t → v ≤ t → u ≤ v ∨ v ≤ u) ∧
  ∀ u v : T, ∃ t : T, t ≤ u ∧ t ≤ v

theorem main :
    ∃ (G T : Type) (_ : Group G) (_ : PartialOrder T) (_ : MulAction G T),
      Nonempty T ∧ OrderedTree T ∧
      (∀ g : G, ∀ u v : T, u ≤ v ↔ g • u ≤ g • v) ∧
      (∀ (g : G) (t : T), g • t = t → g = 1) ∧ ¬ IsFreeGroup G := by
  sorry

end OMA.S_mo_284165
