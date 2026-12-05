import Mathlib

/-!
# Does every finite lattice embed into a finite Eulerian lattice?

Source: https://mathoverflow.net/questions/385134
Credit: @petepp2

A finite graded lattice `L` with rank function `|·|` is Eulerian if its Möbius function satisfies
`μ(a, b) = (-1)^{|b| - |a|}` for all `a ≤ b`; Boolean lattices are Eulerian, and their sublattices
are exactly the distributive lattices. The question asks which lattices are sublattices of
Eulerian lattices; the title asks whether every finite lattice embeds into a finite Eulerian
lattice.

We state the positive answer to the title question. We use the standard equivalent description of
Eulerian posets: a finite graded poset is Eulerian iff every interval `[a, b]` with `a < b` has as
many elements of even rank as of odd rank. Gradedness is expressed by a rank function `ρ` that
increases by exactly `1` along each cover relation. Embeddings are injective lattice
homomorphisms.
-/

namespace OMA.S_mo_385134

/-- The finite lattice `E` is Eulerian. -/
def Eulerian (E : Type) [Lattice E] : Prop :=
  ∃ ρ : E → ℕ, (∀ a b : E, a ⋖ b → ρ b = ρ a + 1) ∧
    ∀ a b : E, a < b →
      {x | a ≤ x ∧ x ≤ b ∧ Even (ρ x)}.ncard = {x | a ≤ x ∧ x ≤ b ∧ Odd (ρ x)}.ncard

/-- MathOverflow 385134: every finite lattice is a sublattice of a finite Eulerian lattice. -/
theorem main : ∀ (L : Type) [Lattice L] [Fintype L],
    ∃ (E : Type) (_ : Lattice E) (_ : Fintype E) (f : LatticeHom L E),
      Function.Injective f ∧ Eulerian E := by
  sorry

end OMA.S_mo_385134
