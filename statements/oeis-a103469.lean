import Mathlib

/-!
# A103469: Number of polyominoes consisting of 3 regular unit n-gons.

Source: https://oeis.org/A103469
Credit: @jsnider3

Conjecture: if n > 3, then a(n + 3) is the number of connected components of the subgraph that is vertex-induced on Collatz's graph by the vertex subset {1, ..., n} (see Problem 3.11 of my article, available from the links). - Lorenzo Sauras Altuzarra, Apr 07 2020 [Corrected by Pontus von Brömssen, Jan 22 2021]

Conventions:
* A103469 starts at 3. The two floor divisions in the OEIS formula use natural numbers on this range.
* Vertex i of Fin n represents i+1. Edges are undirected, using the ordinary steps m/2 and 3m+1 from the cited Theorem 3.10.
-/

namespace OMA.S_oeis_a103469

def a (m : ℕ) : ℕ := (m - 2) / 2 + 1 - (m - 1) / 6

def step (m : ℕ) : ℕ := if Even m then m / 2 else 3 * m + 1

def graph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (step (i.val + 1) = j.val + 1 ∨ step (j.val + 1) = i.val + 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem main : ∀ n : ℕ, 3 < n → a (n + 3) = Nat.card (graph n).ConnectedComponent := by
  sorry

end OMA.S_oeis_a103469
