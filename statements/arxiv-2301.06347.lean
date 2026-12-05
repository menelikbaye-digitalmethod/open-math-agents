import Mathlib

namespace OMA.S_arxiv_2301_06347

/-- A partition in which each positive part occurs at most (m-1) times. -/
def BoundedPartition (m : ℕ) (p : Multiset ℕ) : Prop :=
  0 ∉ p ∧ ∀ j, p.count j ≤ m - 1

def Split (m : ℕ) (p q : Multiset ℕ) : Prop :=
  ∃ (a b : ℕ) (base : Multiset ℕ), 0 < a ∧ 0 < b ∧
    p = (a + b) ::ₘ base ∧ q = a ::ₘ b ::ₘ base ∧
    BoundedPartition m p ∧ BoundedPartition m q

inductive Splits (m : ℕ) : ℕ → Multiset ℕ → Multiset ℕ → Prop
  | refl (p) : Splits m 0 p p
  | step {k p q r} : Split m p q → Splits m k q r → Splits m (k + 1) p r

/-- Proposition 4.2 of Riccardo Aragona, Roberto Civino, and Norberto Gavioli,
*A modular idealizer chain and unrefinability of partitions with repeated
parts* (https://arxiv.org/abs/2301.06347). When replacing a part by (a)
positive parts preserves the multiplicity bound, the replacement can be
made by exactly (a-1) successive binary refinements. -/
theorem main :
    ∀ (m j : ℕ) (base parts : Multiset ℕ), 2 ≤ parts.card → parts.sum = j →
      BoundedPartition m (j ::ₘ base) → BoundedPartition m (parts + base) →
      Splits m (parts.card - 1) (j ::ₘ base) (parts + base) := by
  sorry

end OMA.S_arxiv_2301_06347
