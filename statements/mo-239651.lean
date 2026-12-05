import Mathlib

/-!
# Finite cubic induced subgraphs of directed Cayley graphs of torsion-free groups

Source: https://mathoverflow.net/questions/239651
Credit: @petepp2

Is there a torsion-free group `G = ⟨x, y⟩` such that the directed Cayley graph
`Γ = Cay(G, {x, y, x⁻¹y})` (an arc from `a` to `b` iff `ab⁻¹ ∈ {x, y, x⁻¹y}`) contains a finite
cubic induced subgraph, i.e. a finite nonempty vertex set in which every vertex is adjacent to
exactly `3` vertices of the set? (Such a group would give a counterexample to Kaplansky's zero
divisor conjecture.)

We state the positive answer as asked. Adjacency ignores the direction of arcs.
-/

namespace OMA.S_mo_239651

/-- MathOverflow 239651. -/
theorem main : ∃ (G : Type) (_ : Group G) (x y : G),
    (∀ g : G, g ≠ 1 → orderOf g = 0) ∧ Subgroup.closure {x, y} = ⊤ ∧
    ∃ S : Finset G, S.Nonempty ∧ ∀ a ∈ S,
      {b : G | b ∈ S ∧ b ≠ a ∧
        (a * b⁻¹ ∈ ({x, y, x⁻¹ * y} : Set G) ∨ b * a⁻¹ ∈ ({x, y, x⁻¹ * y} : Set G))}.ncard = 3 := by
  sorry

end OMA.S_mo_239651
