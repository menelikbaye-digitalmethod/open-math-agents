import Mathlib

/-!
MathOverflow 288605. Rank, maximum subdeterminant and maximum subpermanent.
https://mathoverflow.net/questions/288605
Credit: @marcusbuffett

For every realizable rank and maximum absolute subdeterminant, the
maximum subpermanent is unbounded. Replication preserves every signed
minor value up to the addition of zero. Thus it also preserves the
maximum volume of a coordinate projection of a row parallelotope, the
geometric interpretation of the largest absolute minor. The permanent
counts positive perfect matchings minus negative ones.
-/
namespace OMA.S_mo_288605
open Matrix

def minors {I J : Type} (A : Matrix I J ℝ) : Set ℝ :=
  insert 0 {t | ∃ (s : ℕ) (r : Fin s ↪ I) (c : Fin s ↪ J), (A.submatrix r c).det = t}

theorem main : (∀ (m n : ℕ) (A : Matrix (Fin (m+1)) (Fin (n+1)) ℝ),
    (∀ i j, A i j = 1 ∨ A i j = -1) → ∀ k : ℕ,
    ∃ B : Matrix (Fin (m+1) × Fin (2*k+1)) (Fin (n+1) × Fin (2*k+1)) ℝ,
      (∀ i j, B i j = 1 ∨ B i j = -1) ∧ B.rank = A.rank ∧ minors B = minors A ∧
      ∃ (r : Fin (2*k) ↪ _) (c : Fin (2*k) ↪ _),
        (B.submatrix r c).permanent = ((2*k).factorial : ℝ)) ∧
    ∀ s : ℕ, ∀ A : Matrix (Fin s) (Fin s) ℝ, (∀ i j, A i j = 1 ∨ A i j = -1) →
      A.permanent = 2 * ((Finset.univ.filter fun σ : Equiv.Perm (Fin s) ↦
        (∏ i, A (σ i) i) = 1).card : ℝ) - s.factorial := by sorry
end OMA.S_mo_288605
