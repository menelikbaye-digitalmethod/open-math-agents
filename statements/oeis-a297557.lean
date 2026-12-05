import Mathlib

/-!
# OEIS A297557: maximum independent vertex sets in the n-triangular grid graph

Source: https://oeis.org/A297557
Credit: @max-otc

Claim: a(n) = a(n-3) for all n >= 12, where a(n) is the number of maximum independent vertex sets in the n-triangular grid graph.
Conventions: offset 0. The n-triangular grid graph has vertices (i,j) with i,j >= 0 and i+j <= n (n+1 vertices per side), so a(0)=1 (one vertex) and a(1)=3 (a triangle). Edges join (i,j) to (i+1,j), (i,j+1) and (i+1,j-1).
Not stated here: the other formula a(3k) = 1 for k != 2 (a separate comment by John Machacek).
-/

namespace OMA.S_oeis_a297557

/-- Vertices of the n-triangular grid graph. -/
def V (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n)

/-- Adjacency in the triangular grid. -/
def Adj (p q : ℕ × ℕ) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
  (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1)) ∨
  (p.1 + 1 = q.1 ∧ q.2 + 1 = p.2) ∨
  (q.1 + 1 = p.1 ∧ p.2 + 1 = q.2)

instance : DecidableRel Adj := fun p q => by unfold Adj; infer_instance

/-- The independent subsets of the n-triangular grid graph. -/
def indepSets (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (V n).powerset.filter (fun S => ∀ p ∈ S, ∀ q ∈ S, ¬ Adj p q)

/-- Number of maximum independent vertex sets in the n-triangular grid graph. -/
def a (n : ℕ) : ℕ :=
  ((indepSets n).filter (fun S => S.card = (indepSets n).sup Finset.card)).card

theorem main : ∀ n : ℕ, 12 ≤ n → a n = a (n - 3) := by
  sorry

end OMA.S_oeis_a297557
