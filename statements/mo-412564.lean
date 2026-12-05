import Mathlib
/-! # Minimizing quadratic objective under orthogonality constraints
https://mathoverflow.net/questions/412564

Deterministic sign balancing gives an additive approximation, with error at most the squared Frobenius norm of the input (independent of the number of blocks for normalized input).
-/
namespace OMA.S_mo_412564
abbrev Block (d m : ℕ) := Matrix (Fin d) (Fin m) ℝ
noncomputable def energy {d m} (A : Block d m) := ∑ i, ∑ j, A i j ^ 2
noncomputable def sgn {d m} (A B : Block d m) : ℝ := if energy (A+B) ≤ energy (A-B) then 1 else -1
noncomputable def acc {d m} (A : ℕ → Block d m) : ℕ → Block d m
| 0 => 0
| k+1 => acc A k + sgn (acc A k) (A k) • A k
noncomputable def rot {d m} (A : ℕ → Block d m) (k : ℕ) : Block d d := sgn (acc A k) (A k) • (1 : Block d d)
theorem main : ∀ (n d m : ℕ), 0 < n → 0 < d → 0 < m → ∀ A : ℕ → Block d m,
  (∀ k < n, (rot A k).transpose * rot A k = 1) ∧
  energy (∑ k ∈ Finset.range n, rot A k * A k) ≤ ∑ k ∈ Finset.range n, energy (A k) ∧
  ∀ R : ℕ → Block d d, (∀ k < n, (R k).transpose * R k = 1) →
    energy (∑ k ∈ Finset.range n, rot A k * A k) ≤ energy (∑ k ∈ Finset.range n, R k * A k) + ∑ k ∈ Finset.range n, energy (A k) := by sorry
end OMA.S_mo_412564
