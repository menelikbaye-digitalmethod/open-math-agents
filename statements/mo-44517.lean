import Mathlib

/-!
# Can a binary operation realize the binomial expansion?

The recurrence determines each row from earlier rows. The proposed identity already fails when the inner summation index is restricted to k < x.

Source: https://mathoverflow.net/questions/44517
Credit: @marcusbuffett
-/

namespace OMA.S_mo_44517

def recurrence (a : ℕ → ℕ → ℕ) : Prop :=
  (∀ x, a 0 x = 1) ∧ ∀ n x, a (n+1) x =
    ∑ j ∈ Finset.range (n+1), n.choose j * a (n-j) x * ∑ k ∈ Finset.range x, a j k

theorem main : ∀ a : ℕ → ℕ → ℕ, recurrence a →
    ¬ ∃ op : ℕ → ℕ → ℕ, ∀ n x k : ℕ, k < x →
      a n (op x k) = ∑ j ∈ Finset.range (n+1), n.choose j * a (n-j) x * a j k := by sorry

end OMA.S_mo_44517
