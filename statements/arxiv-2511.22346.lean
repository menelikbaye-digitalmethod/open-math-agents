import Mathlib

/-!
# Switching classes on rectangular rook boards

Francesco Navarra, Ayesha Asloob Qureshi, and Giancarlo Rinaldo,
*Switching rook polynomial of collections of cells*, Proposition 2.2.
https://arxiv.org/abs/2511.22346

A placement is specified by its occupied rows and columns and the bijection
matching them, encoded as a permutation using their increasing orders.
A switch exchanges the columns of two distinct rooks. The ordinary rook
number is the switching rook number multiplied by the factorial of the
number of rooks.
-/

namespace OMA.S_arxiv_2511_22346

abbrev Footprint (m n k : ℕ) :=
  {rows : Finset (Fin m) // rows.card = k} × {cols : Finset (Fin n) // cols.card = k}

abbrev Placement (m n k : ℕ) := Footprint m n k × Equiv.Perm (Fin k)

def Switch (m n k : ℕ) (p q : Placement m n k) : Prop :=
  p.1 = q.1 ∧ ∃ i j : Fin k, i ≠ j ∧ q.2 = Equiv.swap i j * p.2

theorem main : ∀ (m n k : ℕ), k ≤ m → k ≤ n →
    Nat.card (Placement m n k) = k.factorial * Nat.card (Quot (Switch m n k)) := by
  sorry

end OMA.S_arxiv_2511_22346
