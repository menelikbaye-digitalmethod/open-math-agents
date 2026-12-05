import Mathlib

/-!
# Set operations over iterated function systems

Source: https://mathoverflow.net/questions/344459

What are the relations between the attractors of two iterated function systems and the
attractors obtained by taking the union, intersection, or difference of the systems?

Formalization notes

* The systems are finite sets of self-maps of one complete metric space. Each map has a
  Lipschitz constant strictly below one.
* An attractor is a nonempty compact set equal to the union of its images under the system.
  The statement takes the attractors of the original systems and their union as given, as in
  the question.
* The union attractor is the closure of all images of the two original attractors under
  finite compositions of the combined maps, including the empty composition.
* The intersection attractor lies in the intersection of the original attractors, and the
  attractor of a difference lies in the attractor of the corresponding original system.
  These implications apply whenever the resulting system has an attractor. An empty system
  has no nonempty attractor.
-/

open Set Function

namespace OMA.S_mo_344459

/-- One step of a system on a set, taking the union of all image sets. -/
def advance {X : Type*} (S : Set (X → X)) (K : Set X) : Set X :=
  ⋃ f ∈ S, f '' K

/-- The nonempty compact invariant set of an iterated function system. -/
def IsAttractor {X : Type*} [TopologicalSpace X] (S : Set (X → X)) (K : Set X) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ advance S K = K

theorem main : ∀ {X : Type*} [MetricSpace X] [CompleteSpace X]
    (S T : Set (X → X)) (A B C : Set X),
    S.Finite → T.Finite →
    (∀ f ∈ S ∪ T, ∃ k : NNReal, ContractingWith k f) →
    IsAttractor S A → IsAttractor T B → IsAttractor (S ∪ T) C →
      C = closure (⋃ n : ℕ, (advance (S ∪ T))^[n] (A ∪ B)) ∧
      (∀ D : Set X, IsAttractor (S ∩ T) D → D ⊆ A ∩ B) ∧
      (∀ D : Set X, IsAttractor (S \ T) D → D ⊆ A) ∧
      (∀ D : Set X, IsAttractor (T \ S) D → D ⊆ B) := by
  sorry

end OMA.S_mo_344459
