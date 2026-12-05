import Mathlib

/-! # Lower bound for k-fold Sidon Sets
https://mathoverflow.net/questions/313798
-/
namespace OMA.S_mo_313798

/-- Every solution of a bounded invariant four-term equation is trivial:
within each class of equal entries, the coefficients sum to zero. -/
def KFoldSidon (k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (x : Fin 4 → ℕ), (∀ i, |c i| ≤ (k : ℤ)) →
    (∑ i, c i) = 0 → (∀ i, x i ∈ A) → (∑ i, c i * (x i : ℤ)) = 0 →
    ∀ t : ℕ, (∑ i, if x i = t then c i else 0) = 0

theorem main : ∀ k N : ℕ, 0 < k → 0 < N → ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ Nat.log (2*k+1) N + 1 ≤ A.card ∧ KFoldSidon k A := by sorry
end OMA.S_mo_313798
