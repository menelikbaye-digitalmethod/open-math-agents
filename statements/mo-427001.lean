import Mathlib

/-! MathOverflow 427001, Ivan Meir. The interval of consecutive integers
starting at zero gives a sharp lower bound. As usual the prime-factor
condition on differences concerns differences of distinct elements. -/
namespace OMA.S_mo_427001

def Smooth (r : ℕ) (S : Set ℤ) : Prop :=
  ∃ P : Finset ℕ, P.card = r ∧ (∀ p ∈ P, Nat.Prime p) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ b - a → p ∈ P

theorem main : ∀ r : ℕ,
    IsGreatest {k : ENat | ∃ S : Set ℤ, Smooth r S ∧ S.encard = k}
      (Nat.nth Nat.Prime r : ENat) := by sorry

end OMA.S_mo_427001
