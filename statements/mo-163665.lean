import Mathlib

namespace OMA.S_mo_163665

def height (A : Finset ℕ) : ℕ → ℤ
  | 0 => 0
  | t + 1 => height A t + (if t + 1 ∈ A then -1 else 1)

def firstMinimum (A : Finset ℕ) (n t : ℕ) : Prop :=
  t ≤ n ∧ (∀ u < t, height A t < height A u) ∧
    ∀ u ≤ n, height A t ≤ height A u

def lastMinimum (A : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    if height A (t + 1) ≤ height A (lastMinimum A t) then t + 1
    else lastMinimum A t

def inRestrictedImage (n : ℕ) (M A : Finset ℕ) : Prop :=
  ∃ p : ℕ, p + 1 ∈ M ∧ p + 1 ∉ A ∧
    firstMinimum (insert (p + 1) A) n (p + 1)

theorem main : ∀ (k i : ℕ) (M : Finset ℕ), M ⊆ Finset.Icc 1 (2*k+1) →
    M.card = k + 2*i → ∀ (j : ℕ) (A : Finset ℕ), A ⊂ M →
    A.card = k + 2*j →
    (¬ inRestrictedImage (2*k+1) M A ↔ lastMinimum A (2*k+1) + 1 ∉ M) := by
  sorry

end OMA.S_mo_163665
