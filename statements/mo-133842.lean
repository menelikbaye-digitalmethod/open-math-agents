import Mathlib
/-! # Second eigenvalue of a weighted tree
Source: https://mathoverflow.net/questions/133842

Use heap indexing, with root 0 and parent of j>0 equal to (j-1)/2.
For eigenvectors orthogonal to the positive Perron vector (in particular a
second eigenvector), bound the eigenvalue by the largest weighted row sum
after deleting the root.
-/
namespace OMA.S_mo_133842
abbrev V (h : ℕ) := Fin (2^(h+1)-1)
theorem main : ∀ (h : ℕ), 0 < h → ∀ (A : Matrix (V h) (V h) ℝ),
    A.IsSymm → (∀ i j, 0 ≤ A i j) →
    (∀ i j, 0 < A i j ↔ i = j ∨ (i.val < j.val ∧ i.val = (j.val-1)/2) ∨ (j.val < i.val ∧ j.val = (i.val-1)/2)) →
    ∀ (p x : V h → ℝ) (ρ t B : ℝ), (∀ i, 0 < p i) →
    A.mulVec p = ρ • p → A.mulVec x = t • x → x ≠ 0 →
    (∑ i, p i * x i = 0) →
    (∀ i : V h, i.val ≠ 0 → ∑ j : V h, (if j.val = 0 then 0 else A i j) ≤ B) → t ≤ B := by sorry
end OMA.S_mo_133842
