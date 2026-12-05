import Mathlib

namespace OMA.S_arxiv_2503_17571

/-- Two marked hooks, indexed by the odd row lengths 2i+1 and 2j+1. -/
inductive HookPair where
  | horizontal (i j : ℕ)
  | vertical (i j : ℕ)
  | mixed (i j : ℕ)
  deriving DecidableEq

def HookPair.allowed (L : ℕ) : HookPair → Prop
  | .horizontal i j => 0 < i ∧ i < j ∧ j < L
  | .vertical i j => i < j ∧ j < L
  | .mixed i j => 0 < i ∧ i < L ∧ j < L

/-- Weight of the minimum rows needed for the two indicated hooks. -/
def HookPair.required : HookPair → ℕ
  | .horizontal i j => (2*i+1) + (2*j+1)
  | .vertical i j => 2*(2*i+1) + 2*(2*j+1)
  | .mixed i j => (if i = j then 0 else 2*i+1) + 2*(2*j+1)

def weight (s : Finset ℕ) : ℕ := ∑ x ∈ s, x

/-- The remaining odd parts are represented by the binary digits of each multiplicity. -/
def oddPairs (L n : ℕ) : Set (Finset ℕ × HookPair) :=
  {x | x.2.allowed L ∧ weight x.1 + x.2.required = n ∧
    ∀ z ∈ x.1, ∃ k i : ℕ, i < L ∧ z = 2^k * (2*i+1)}

/-- Coefficient of q^n in the marked distinct-part generating function of Theorem 2.5. -/
def distinctPairs (L n : ℕ) : Set (Finset ℕ × ℕ × ℕ) :=
  {x | x.2.1 ≤ x.2.2 ∧ x.2.2 + 4 ≤ L ∧
    (∀ z ∈ x.1, 3 ≤ z ∧ z + 2 ≤ L) ∧
    weight x.1 + 6 + x.2.1 + x.2.2 = n}

theorem main : ∀ L n : ℕ, 0 < L →
    (distinctPairs L n).encard ≤ (oddPairs L n).encard := by sorry

end OMA.S_arxiv_2503_17571
