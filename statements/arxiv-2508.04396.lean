import Mathlib

namespace OMA.S_arxiv_2508_04396

/-- Definition 18, with the last index of the sequence denoted by (n). -/
def AlmostInterlacing (n : ℕ) (r : ℕ → ℕ) : Prop :=
  (∃ m ≤ n,
    (∀ i j, i ≤ j → j ≤ m → r i ≤ r j) ∧
    (∀ i j, m ≤ i → i ≤ j → j ≤ n → r j ≤ r i)) ∧
  (∀ i, 2 * i + 2 ≤ n →
    r i ≤ r (n - 1 - i) ∧ r (n - i) ≤ r (i + 1))

/-- Proposition 3 of Wonwoo Kang, Kyeongjun Lee, and Eunsung Lim,
*Unimodality and Cluster Algebras from Surfaces* (https://arxiv.org/abs/2508.04396).
An almost interlacing sequence satisfies two coefficient inequalities
according as the sum of the two indices lies below or above the center. -/
theorem main :
    ∀ n (r : ℕ → ℕ), AlmostInterlacing n r →
      ∀ i j, i ≤ j → j ≤ n →
        (i + j + 2 ≤ n → r i ≤ r j) ∧ (n + 2 ≤ i + j → r j ≤ r i) := by
  sorry

end OMA.S_arxiv_2508_04396
