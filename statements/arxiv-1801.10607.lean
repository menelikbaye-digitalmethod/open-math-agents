import Mathlib

namespace OMA.S_arxiv_1801_10607

/-- A covering places at most one rook per point. Each rook covers its own point
and the points reached by changing one of its designated coordinates. -/
def Covers {n k : ℕ} (l : ℕ) (S : Finset (Fin k → Fin n))
    (directions : (Fin k → Fin n) → Finset (Fin k)) : Prop :=
  (∀ x ∈ S, (directions x).card = l) ∧
    ∀ y, ∃ x ∈ S, y = x ∨ ∃ i ∈ directions x, ∃ a, y = Function.update x i a

/-- Theorem 2 of Mehtaab Sawhney and David Stoner,
*Hypercube Packings and Coverings with Higher Dimensional Rooks*
(https://arxiv.org/abs/1801.10607). For a cube of side length (n) in
dimension (k+1), the minimum covering size is at most (n^k) and at least
(n^{k+1}/(l(n-1)+1)), with the lower bound written by cross multiplication. -/
theorem main :
    ∀ n k l : ℕ, 0 < n → 0 < l → l ≤ k + 1 →
      ∃ m : ℕ, IsLeast {m | ∃ S directions, Covers (n := n) (k := k + 1) l S directions ∧
        S.card = m} m ∧
        n ^ (k + 1) ≤ m * (l * (n - 1) + 1) ∧ m ≤ n ^ k := by
  sorry

end OMA.S_arxiv_1801_10607
