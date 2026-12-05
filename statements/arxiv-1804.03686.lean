import Mathlib

open scoped ENNReal

namespace OMA.S_arxiv_1804_03686

/-- The half-turn rotation of a permutation diagram. -/
def reverseComplement {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm.permCongr σ

/-- The smaller values on the left and the larger values on the right. -/
def directSum {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr σ τ)

/-- Theorem 1.3 of Justin M. Troyka, *On the centrosymmetric permutations in a class*
(https://arxiv.org/abs/1804.03686). The lower centrosymmetric growth rate of a
sum-closed, reverse-complement-invariant permutation class is at least its ordinary
growth rate. The ordinary rate is written as a liminf, which agrees with the proper
growth rate for sum-closed classes. Using extended nonnegative reals allows infinite
growth. Pattern closure is unnecessary for the injection in this theorem. -/
theorem main :
    ∀ C : (n : ℕ) → Set (Equiv.Perm (Fin n)),
      (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), σ ∈ C n → reverseComplement σ ∈ C n) →
      (∀ (m n : ℕ) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
        σ ∈ C m → τ ∈ C n → directSum σ τ ∈ C (m + n)) →
      Filter.liminf (fun n : ℕ => (Nat.card (C n) : ℝ≥0∞) ^ ((n : ℝ)⁻¹)) Filter.atTop ≤
        Filter.liminf (fun n : ℕ =>
          (Nat.card {σ : Equiv.Perm (Fin (n + n)) |
            σ ∈ C (n + n) ∧ reverseComplement σ = σ} : ℝ≥0∞) ^ ((n : ℝ)⁻¹))
          Filter.atTop := by
  sorry

end OMA.S_arxiv_1804_03686
