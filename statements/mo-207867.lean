import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Shortest routes subject to vertex-group visits

Source: https://mathoverflow.net/questions/207867/polynomial-time-algorithm-solving-approximately-a-generalization-of-the-travelli

Even open walks on a unit star contain set cover. Add one leaf for each
set, one group for each element, and two additional singleton groups.
An arbitrary walk covering all groups yields a set cover. A set cover of
size k yields an open walk of length 2k+2. It starts and ends at the two
mandatory leaves. Approximation transfers with a factor-two change in the
accuracy parameter. The standard Set Cover hardness theorem consequently
rules out a PTAS unless P = NP.
-/

namespace GroupRoute

open Finset

abbrev Leaf (A : Type*) := Bool ⊕ A

/-- Vertices alternate between the hub and leaves of the unit star. -/
def StarWalk {A : Type*} : List (Option (Leaf A)) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => (a.isSome ≠ b.isSome) ∧ StarWalk (b :: rest)

def Covers {A G : Type*} (groups : G → Finset A) (chosen : Finset A) : Prop :=
  ∀ g, ∃ a ∈ chosen, a ∈ groups g

def Visits {A G : Type*} (groups : G → Finset A) (walk : List (Option (Leaf A))) : Prop :=
  some (.inl false) ∈ walk ∧ some (.inl true) ∈ walk ∧
    ∀ g, ∃ a, some (.inr a) ∈ walk ∧ a ∈ groups g

end GroupRoute

namespace OMA.S_mo_207867

open GroupRoute

theorem main : ∀ (A G : Type*) [Fintype A] [DecidableEq A] (groups : G → Finset A),
    (∀ k : ℕ, (∃ w : List (Option (Leaf A)), StarWalk w ∧ Visits groups w ∧ w.length-1 ≤ 2*k+2) ↔
      ∃ chosen : Finset A, Covers groups chosen ∧ chosen.card ≤ k) ∧
    (∀ w : List (Option (Leaf A)), StarWalk w → Visits groups w →
      ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 ≤ ε →
      ((w.length-1 : ℕ) : ℝ) ≤ (1+ε/2) * (2*(k:ℝ)+2) →
      ∃ chosen : Finset A, Covers groups chosen ∧ (chosen.card:ℝ) ≤ (1+ε)*(k:ℝ)) := by
  sorry

end OMA.S_mo_207867
