import Mathlib

/-!
# Graphs with a coloring that majorizes all other colorings

Source: https://mathoverflow.net/questions/223548
Problem by Timothy Chow (MathOverflow; CC BY-SA 3.0).

The shape of a proper coloring is the list of its color class sizes in
decreasing order, and one shape majorizes another if each of its partial sums
is at least as large. The sum of the `k` largest class sizes of `κ` is the
largest number of vertices that `κ` gives one of at most `k` colors, so a
coloring `κ` majorizes `κ'` exactly when for every set `T` of at most `k`
colors there is a set `T'` of at most `k` colors with
`|κ'⁻¹(T)| ≤ |κ⁻¹(T')|`. Question 2 asks for examples of graphs admitting a
coloring that majorizes every proper coloring. As Brendan McKay remarks in a
comment, complete multipartite graphs are such examples.
-/

namespace OMA.S_mo_223548

/-- `κ` is a proper coloring of `G` by natural numbers. -/
def IsProperColoring {V : Type} (G : SimpleGraph V) (κ : V → ℕ) : Prop :=
  ∀ u v, G.Adj u v → κ u ≠ κ v

/-- The shape of the coloring `κ` majorizes the shape of `κ'`. -/
def Majorizes {V : Type} [Fintype V] (κ κ' : V → ℕ) : Prop :=
  ∀ (k : ℕ) (T : Finset ℕ), T.card ≤ k → ∃ T' : Finset ℕ, T'.card ≤ k ∧
    (Finset.univ.filter fun v => κ' v ∈ T).card ≤ (Finset.univ.filter fun v => κ v ∈ T').card

/-- Every finite complete multipartite graph has a proper coloring whose shape
majorizes the shape of every proper coloring. -/
theorem main : ∀ (m : ℕ) (V : Fin m → Type) [∀ i, Fintype (V i)],
    ∃ κ : ((i : Fin m) × V i) → ℕ, IsProperColoring (SimpleGraph.completeMultipartiteGraph V) κ ∧
      ∀ κ' : ((i : Fin m) × V i) → ℕ,
        IsProperColoring (SimpleGraph.completeMultipartiteGraph V) κ' → Majorizes κ κ' := by
  sorry

end OMA.S_mo_223548
