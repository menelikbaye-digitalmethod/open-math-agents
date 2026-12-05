import Mathlib

/-!
# Cardinals realizable by the chromatic number of a regular hypergraph

Source: https://mathoverflow.net/questions/349655 (Dominic van der Zypen, 3 January 2020)
Credit: @sobrien032

Question (MathOverflow 349655).
Let cardinals $\kappa\geq \omega$ and $\alpha,\beta$ with $2< \alpha, \beta \leq \kappa$ be given.

Is there necessarily $E \subseteq [\kappa]^\beta$ such that $\chi(\kappa,E) = \alpha$?

`main` states the affirmative answer to this question.

Conventions:
* `Cardinal.out` represents a cardinal by a type of that cardinality. We use Mathlib's
  `Hypergraph` on `κ.out` and require its vertex set to be `Set.univ`. Its edge set can be any
  family of subsets of `κ.out`, including the empty family. Requiring `Cardinal.mk e = β` for
  each edge is the condition `E ⊆ [κ]^β`. This is the uniform edge-size condition in the question.
* A coloring is a function on the vertices with values in the representative type of the
  color cardinal. Each edge of size at least two must contain two vertices of different
  colors. This is the nonconstant restriction confirmed by the asker. Edges of size zero
  or one impose no condition. Using `IsLeast` says a coloring exists at `α` and every
  cardinal admitting a coloring is at least `α`. The statement is polymorphic in the
  universe of the cardinals.
* Both `α` and `β` are strictly greater than two and at most `κ`. The parenthetical about
  either cardinal equaling two is background outside the quantified question.
-/

namespace OMA.S_mo_349655

open scoped Cardinal

universe u

/-- A coloring is nonconstant on every edge of cardinality at least two. -/
def IsColoring {V C : Type u} (H : Hypergraph V) (c : H.vertexSet → C) : Prop :=
  ∀ e ∈ H.edgeSet, 2 ≤ Cardinal.mk e →
    ∃ x y : H.vertexSet, x.val ∈ e ∧ y.val ∈ e ∧ c x ≠ c y

/-- The realization claim for chromatic numbers of uniform hypergraphs. -/
theorem main : ∀ κ α β : Cardinal.{u}, ℵ₀ ≤ κ → 2 < α → 2 < β → α ≤ κ → β ≤ κ →
    ∃ H : Hypergraph κ.out, H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, Cardinal.mk e = β) ∧
      IsLeast {γ : Cardinal.{u} | ∃ c : H.vertexSet → γ.out, IsColoring H c} α := by
  sorry

end OMA.S_mo_349655
