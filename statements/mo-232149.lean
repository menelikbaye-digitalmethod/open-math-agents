import Mathlib

/-!
# Which disjoint even cycles are symmetric differences of perfect matchings?

Source: MathOverflow question 232149 (https://mathoverflow.net/questions/232149).
Represent the specified disjoint even cycles by their two alternating
matchings p and q on their common vertex set S. The criterion is that the
induced graph on the complementary vertices has a perfect matching.
The result applies to arbitrary simple graphs, including multipartite graphs.
-/

namespace OMA.S_mo_232149

/-- A partner map on S. Vertices outside S are fixed and have no matching edge. -/
def MatchingOn {V : Type*} (G : SimpleGraph V) (S : Set V) (f : V → V) : Prop :=
  Function.Involutive f ∧ (∀ x ∈ S, f x ∈ S ∧ G.Adj x (f x)) ∧
    ∀ x ∉ S, f x = x

/-- The two alternating edge sets of the specified cycles. -/
def alternatingEdges {V : Type*} (S : Set V) (p q : V → V) (x y : V) : Prop :=
  x ∈ S ∧ (p x = y ∨ q x = y)

def differenceEdges {V : Type*} (f g : V → V) (x y : V) : Prop :=
  (f x = y ∧ g x ≠ y) ∨ (g x = y ∧ f x ≠ y)

theorem main :
    ∀ (V : Type) (G : SimpleGraph V) (S : Set V) (p q : V → V),
      MatchingOn G S p → MatchingOn G S q → (∀ x ∈ S, p x ≠ q x) →
      ((∃ f g, MatchingOn G Set.univ f ∧ MatchingOn G Set.univ g ∧
          ∀ x y, differenceEdges f g x y ↔ alternatingEdges S p q x y) ↔
        ∃ r, MatchingOn G Sᶜ r) := by
  sorry

end OMA.S_mo_232149
