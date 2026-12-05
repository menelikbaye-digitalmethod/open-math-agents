import Mathlib

/-!
# What is the smallest $\sigma$-algebra of reals that is closed under addition of sets?

Source: https://mathoverflow.net/questions/408912
Credit: @marcusbuffett

The smallest sigma-algebra containing the open sets and closed under
Minkowski addition has a description by countably branching well-founded
expressions. Its sets are the evaluations of expressions with open sets
at the leaves and complement, countable union, and Minkowski addition
at the internal nodes. This description works on the real line and,
using the group operation at the binary nodes, on any Polish group.
-/

namespace OMA.S_mo_408912

/-- A well-founded expression built from open sets. -/
inductive SumCode (A : Type*) [TopologicalSpace A] where
  | openSet (s : Set A) (h : IsOpen s)
  | complement (c : SumCode A)
  | union (c : ℕ → SumCode A)
  | add (c d : SumCode A)

def SumCode.eval {A : Type*} [TopologicalSpace A] [Add A] : SumCode A → Set A
  | .openSet s _ => s
  | .complement c => (SumCode.eval c)ᶜ
  | .union c => ⋃ n, SumCode.eval (c n)
  | .add c d => Set.image2 (· + ·) (SumCode.eval c) (SumCode.eval d)

/-- The two closure conditions beyond those already in a measurable space. -/
def OpenAndAddClosed {A : Type*} [TopologicalSpace A] [Add A]
    (m : MeasurableSpace A) : Prop :=
  (∀ s : Set A, IsOpen s → @MeasurableSet A m s) ∧
    ∀ s t : Set A, @MeasurableSet A m s → @MeasurableSet A m t →
      @MeasurableSet A m (Set.image2 (· + ·) s t)

theorem main :
  ∀ {A : Type*} [TopologicalSpace A] [Add A],
    ∃ m : MeasurableSpace A,
      (∀ s : Set A, @MeasurableSet A m s ↔ ∃ c : SumCode A, c.eval = s) ∧
      OpenAndAddClosed m ∧ ∀ n : MeasurableSpace A, OpenAndAddClosed n → m ≤ n := by
  sorry

end OMA.S_mo_408912
