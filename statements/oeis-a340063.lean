import Mathlib

namespace OMA.S_oeis_a340063

/-- The decimal digit sum used between consecutive prime terms. -/
def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

def Valid (a : ℕ → ℕ) : Prop :=
  (∀ n, 0 < a n) ∧ Function.Injective a ∧
  (∀ p : ℕ, p.Prime → ∃ n, a n = p) ∧
  (∀ i j, i < j → (a i).Prime → (a j).Prime → a i < a j) ∧
  ∀ i j, i < j → (a i).Prime → (a j).Prime →
    (∀ k, i < k → k < j → ¬ (a k).Prime) →
      ∑ k ∈ Finset.Ioo i j, digitSum (a k) = a j - a i

/-- Zero-based form of the sequence, which has offset 1 and begins 2, 1, 3. -/
def IsA340063 (a : ℕ → ℕ) : Prop :=
  Valid a ∧ a 0 = 2 ∧ a 1 = 1 ∧ a 2 = 3 ∧
  ∀ b, Valid b → ∀ i, (∀ j < i, a j = b j) → a i ≤ b i

/-- The conjecture as written in the entry, with value set strictly above 1. -/
theorem main :
    ∃ a : ℕ → ℕ, IsA340063 a ∧ Function.Injective a ∧ Set.range a = Set.Ioi 1 := by
  sorry

end OMA.S_oeis_a340063
