import Mathlib

/-!
# Counterpart of dominating sets in graphs

Source: https://mathoverflow.net/questions/338340
Credit: @romechenko

A set with at most t neighbors in it at every outside vertex is closed for
the (t+1)-neighbor bootstrap process. In a regular graph, the complement
then induces a graph with a corresponding minimum-degree bound.
-/

namespace OMA.S_mo_338340

/-- Vertices with at least t+1 neighbors already in A are added to A. -/
def bootstrapStep {V : Type*} (G : SimpleGraph V) (t : ℕ) (A : Set V) : Set V :=
  A ∪ {v | (t + 1 : ℕ) ≤ (G.neighborSet v ∩ A).encard}

def bootstrapClosure {V : Type*} (G : SimpleGraph V) (t : ℕ) (A : Set V) : Set V :=
  ⋃ n : ℕ, ((bootstrapStep G t)^[n]) A

def BoundsOutside {V : Type*} (G : SimpleGraph V) (t : ℕ) (A : Set V) : Prop :=
  ∀ v ∉ A, (G.neighborSet v ∩ A).encard ≤ (t : ℕ)

/-- The sets in the question are precisely the closed sets of this process.
The closure is the least such extension. For a d-regular graph the condition
is equivalent to minimum degree at least d−t in the induced complement. -/
theorem main :
    ∀ {V : Type*} (G : SimpleGraph V) (t : ℕ) (A : Set V),
      (BoundsOutside G t A ↔ bootstrapClosure G t A = A) ∧
      A ⊆ bootstrapClosure G t A ∧
      BoundsOutside G t (bootstrapClosure G t A) ∧
      (∀ B : Set V, A ⊆ B → BoundsOutside G t B → bootstrapClosure G t A ⊆ B) ∧
      (∀ d : ℕ, (∀ v : V, (G.neighborSet v).encard = (d : ℕ)) →
        (BoundsOutside G t A ↔
          ∀ v ∉ A, (d - t : ℕ) ≤ (G.neighborSet v ∩ Aᶜ).encard)) := by
  sorry

end OMA.S_mo_338340
