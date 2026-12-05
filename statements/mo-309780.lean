import Mathlib

/-!
# Irreducible separators of compact manifolds have finitely many components

Source: https://mathoverflow.net/questions/309780
Credit: Sudharsan Rajendiran

A closed subset S of a space X is a separator if X \ S is disconnected, and an irreducible separator
if S is a separator and S equals every closed subset C ⊆ S that separates X. For a compact connected
n-manifold X without boundary, Question 2 asks whether every irreducible separator of X has only
finitely many connected components. The asker proves connectedness when H_1(X) is trivial and
suggests (hoping it is true) that finitely many components holds whenever H_1(X) is finitely
generated, which is always the case for compact manifolds. We state this conjectured positive answer
to Question 2 (Question 1, with no suggested answer, is not stated).

Formalisation conventions:
* A compact connected topological n-manifold without boundary is a compact, connected Hausdorff space
  with a ChartedSpace structure modelled on EuclideanSpace ℝ (Fin n) (charts are homeomorphisms onto
  open subsets of ℝ^n, so there is no boundary).
* X \ S is disconnected means ¬ IsPreconnected (Sᶜ), i.e. it splits into two nonempty relatively open
  pieces (the empty set is not disconnected, so S = X is not a separator).
* The connected components of S are the sets connectedComponentIn S x for x ∈ S.
-/

namespace OMA.S_mo_309780

/-- S is a separator of X: S is closed and X \ S is disconnected. -/
def IsSeparator {X : Type} [TopologicalSpace X] (S : Set X) : Prop :=
  IsClosed S ∧ ¬ IsPreconnected Sᶜ

/-- S is an irreducible separator: a separator equal to each closed separator it contains. -/
def IsIrreducibleSeparator {X : Type} [TopologicalSpace X] (S : Set X) : Prop :=
  IsSeparator S ∧ ∀ C : Set X, C ⊆ S → IsSeparator C → C = S

/-- Conjectured positive answer to Question 2: every irreducible separator of a compact connected
n-manifold without boundary has only finitely many connected components. -/
theorem main :
    ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (S : Set X), IsIrreducibleSeparator S →
        (Set.range (fun x : S => connectedComponentIn S (x : X))).Finite := by
  sorry

end OMA.S_mo_309780
