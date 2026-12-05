import Mathlib

namespace OMA.S_oeis_a353717

/-- The least unused nonnegative value with no bit in common with
either of the preceding two values. -/
def IsA353709 (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧ ∀ n,
    IsLeast
      {m | (∀ i < n + 2, a i ≠ m) ∧
        m &&& a n = 0 ∧ m &&& a (n + 1) = 0} (a (n + 2))

/-- The zero-based first occurrence index, with -1 for a missing value. -/
noncomputable def index (a : ℕ → ℕ) (m : ℕ) : ℤ := by
  classical
  exact if h : ∃ n, a n = m then (Nat.find h : ℤ) else -1

/-- If A353709 is a permutation, A353717 is its inverse. -/
theorem main :
    ∀ a : ℕ → ℕ, IsA353709 a → Function.Bijective a →
      (∀ n, index a (a n) = (n : ℤ)) ∧ (∀ n, a (index a n).toNat = n) := by
  sorry

end OMA.S_oeis_a353717
