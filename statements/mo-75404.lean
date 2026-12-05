import Mathlib

/-!
# Counting permutation matrices supported on a regular 0,1,2 matrix

Source: https://mathoverflow.net/questions/75404 (Zur Luria).
The question asks for an improvement of the bound obtained by dividing the
permanent by two to the power n, using entry counts. We give an explicit
additive improvement. If there are s ones and t twos, then s = n*c - 2*t.
The correction is strictly positive for n positive and s positive. When
s = 0 the original bound is already exact. The double Latin square problem
in the source motivates the question about matrices.
-/

namespace OMA.S_mo_75404

def supported {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => ∀ i, 0 < M i (σ i)

def ones {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  ∑ i, ∑ j, if M i j = 1 then 1 else 0

theorem main : ∀ (n c : ℕ) (M : Matrix (Fin n) (Fin n) ℕ),
    (∀ i j, M i j ≤ 2) → (∀ i, ∑ j, M i j = c) → (∀ j, ∑ i, M i j = c) →
    n * M.permanent + (2 ^ n - 1) * ones M ≤ n * 2 ^ n * (supported M).card := by
  sorry

end OMA.S_mo_75404
