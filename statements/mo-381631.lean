import Mathlib

/-!
# Are two degree sequences compatible, for random simple graph generation?

Source: https://mathoverflow.net/questions/381631
Credit: @jaredwilder

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- Vertices are `Fin n`; graphs are Mathlib `SimpleGraph (Fin n)` (no loops, no multiple edges).
- A graph has degree sequence d when each vertex v has a finite neighbour set of size d v.
- A sequence is graphical when some simple graph on `Fin n` has it as degree sequence.
- c is the pointwise sum a + b; a, b and c are all assumed graphical, as in the question.
- G_c being the disjoint union of G_a and G_b is: G_a and G_b share no edge (`Disjoint`),
  and then G_c = G_a ⊔ G_b automatically has degree sequence a + b.
- The decision question is stated as the claim that graphicality of a, b and a + b always suffices.
-/

namespace OMA.S_mo_381631

/-- `G` has degree sequence `d`. -/
def HasDegrees {n : ℕ} (G : SimpleGraph (Fin n)) (d : Fin n → ℕ) : Prop :=
  ∀ v, ∃ s : Finset (Fin n), (∀ w, w ∈ s ↔ G.Adj v w) ∧ s.card = d v

/-- `d` is the degree sequence of some simple graph. -/
def Graphical {n : ℕ} (d : Fin n → ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), HasDegrees G d

/-- If `a`, `b` and `c = a + b` are graphical, there are edge-disjoint simple graphs with
degree sequences `a` and `b` (whose union then has degree sequence `c`). -/
theorem main :
    ∀ (n : ℕ) (a b : Fin n → ℕ), Graphical a → Graphical b → Graphical (a + b) →
      ∃ Ga Gb : SimpleGraph (Fin n), Disjoint Ga Gb ∧ HasDegrees Ga a ∧ HasDegrees Gb b := by
  sorry

end OMA.S_mo_381631
