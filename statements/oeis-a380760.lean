import Mathlib

/-!
# Integers with two factorizations matching sums of powers

Sources: https://oeis.org/A380760 and https://oeis.org/A381538.
A multiset of factors retains multiplicity and ignores order.
The power may differ between the two factorizations.
-/

namespace OMA.S_oeis_a380760

def Matching (x : ℕ) (factors : Multiset ℕ) : Prop :=
  2 ≤ factors.card ∧ (∀ f ∈ factors, 2 ≤ f) ∧ factors.prod = x ∧
    ∃ e : ℕ, 2 ≤ e ∧ (factors.map (fun f => f ^ e)).sum = x

theorem main :
    ∀ x : ℕ,
      (∃ f g : Multiset ℕ, f ≠ g ∧ Matching x f ∧ Matching x g) ↔
        ∃ b c e f : ℕ, 2 ≤ b ∧ 2 ≤ c ∧ b ≠ c ∧ 1 ≤ e ∧ 1 ≤ f ∧
          x = b ^ (b ^ e) ∧ x = c ^ (c ^ f) := by
  sorry

end OMA.S_oeis_a380760
