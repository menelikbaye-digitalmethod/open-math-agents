import Mathlib
/-! # The n-th reproducing kernel of orthogonal polynomial
https://mathoverflow.net/questions/458529 -/
namespace OMA.S_mo_458529
open Polynomial
noncomputable def ip (N : ℕ) (w : ℕ → ℝ) (p q : Polynomial ℝ) : ℝ := ∑ i ∈ Finset.range (N+1), p.eval (i:ℝ) * q.eval (i:ℝ) * w i
noncomputable def K (N : ℕ) (w : ℕ → ℝ) (P : ℕ → Polynomial ℝ) (m : ℕ) (x y : ℝ) := ∑ k ∈ Finset.range (m+1), (P k).eval x * (P k).eval y / ip N w (P k) (P k)
noncomputable def D : ℕ → (ℝ → ℝ) → ℝ → ℝ
| 0, f => f
| j+1, f => fun y => D j f (y+1) - D j f y

theorem main : ∀ (N : ℕ) (w : ℕ → ℝ) (P : ℕ → Polynomial ℝ), (∀ i ≤ N, 0 < w i) → (∀ i ≤ N, (P i).Monic ∧ (P i).natDegree = i ∧ 0 < ip N w (P i) (P i)) → (∀ i j, i < j → j ≤ N → ip N w (P i) (P j) = 0) → (∀ m < N, ∀ x y : ℝ, x ≠ y → K N w P m x y = ((P (m+1)).eval x * (P m).eval y - (P (m+1)).eval y * (P m).eval x) / ((x-y)*ip N w (P m) (P m))) → ∀ m < N, ∀ j : ℕ, ∃ A B : ℝ → ℝ → ℝ, ∀ x y, D j (K N w P m x) y = A x y * (P (m+1)).eval x + B x y * (P m).eval x := by sorry
end OMA.S_mo_458529
