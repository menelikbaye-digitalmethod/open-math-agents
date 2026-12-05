import Mathlib

/-!
Source: https://mathoverflow.net/questions/232208

Which antichains of a finite poset give facet inequalities for the cone of
pure pairs? Use two copies of the poset and change the sign of every right
coordinate. A pure pair then becomes a left basis vector minus a right basis
vector. These generators already satisfy the balance equation, so computing
relative dimensions in their span gives the same dimensions as in the
balanced subspace.

Mark the strictly dominated elements on the left and the weakly dominated
elements on the right. Pairing a signed vector with the indicator of these
marked vertices gives the functional in the question. An inequality gives
a facet when it is valid and its zero face has codimension one in the cone.
The criterion counts components, including isolated vertices, in the bipartite
graph of strict comparisons before and after deleting edges across the cut.
The MathOverflow question has no posted answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_232208

abbrev E (P : Type*) := EuclideanSpace ℝ (P ⊕ P)

noncomputable def ray {P : Type*} (i j : P) : E P := by
  classical
  exact EuclideanSpace.single (Sum.inl i) 1 - EuclideanSpace.single (Sum.inr j) 1

def rays {P : Type*} (R : P → P → Prop) : Set (E P) :=
  {v | ∃ i j, R i j ∧ ray i j = v}

def graph {P : Type*} (R : P → P → Prop) : SimpleGraph (P ⊕ P) :=
  SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ R i j

def marked {P : Type*} [PartialOrder P] (A : Set P) : P ⊕ P → Prop :=
  Sum.elim (fun i => ∃ a ∈ A, i < a) (fun j => ∃ a ∈ A, j ≤ a)

noncomputable def cut {P : Type*} [PartialOrder P] (A : Set P) : E P := by
  classical
  exact WithLp.toLp 2 fun u => if marked A u then 1 else 0

def tight {P : Type*} [PartialOrder P] (A : Set P) (i j : P) : Prop :=
  i < j ∧ (marked A (Sum.inl i) ↔ marked A (Sum.inr j))

theorem main : ∀ (P : Type*) [Fintype P] [PartialOrder P] (A : Set P),
    IsAntichain (· ≤ ·) A →
    let R := fun i j : P => i < j
    let C := (PointedCone.hull ℝ (rays R) : Set (E P))
    let F := {x ∈ C | inner ℝ (cut A) x = 0}
    ((∀ x ∈ C, 0 ≤ inner ℝ (cut A) x) ∧
      Module.finrank ℝ (Submodule.span ℝ F) + 1 =
        Module.finrank ℝ (Submodule.span ℝ C)) ↔
      Nat.card (graph (tight A)).ConnectedComponent =
        Nat.card (graph R).ConnectedComponent + 1 := by
  sorry

end OMA.S_mo_232208

