import Mathlib

/-!
# The factorial beanstalk at the height of a factorial

Source: https://oeis.org/A219665
Credit: @harryxo

The entry asks whether, for any n > 2, A219666(A219665(n)) equals n factorial
instead of n factorial plus one. The asserted answer is that the value is
n factorial plus one for every n > 2.

Formalization notes:
* The digit at factorial weight i factorial is the quotient by i factorial
  reduced modulo i + 1. The parent map subtracts the sum of these digits,
  equivalently summing the digits with every weight reduced by one.
* A219665(n) is the number of parent steps from n factorial to zero, by
  the formula A219665(n) = A219652(n factorial).
* A vertex is on the infinite trunk if it is reached from arbitrarily
  large starting values. Its index in A219666 is its distance from zero.
  The least vertex with that index and property expresses this unique vertex.
-/

namespace OMA.S_oeis_a219665

open scoped BigOperators

/-- The digit at factorial weight i factorial. -/
def digit (x i : ℕ) : ℕ := (x / i.factorial) % (i + 1)

/-- One step towards zero in the factorial beanstalk. -/
def parent (x : ℕ) : ℕ := ∑ i ∈ Finset.range (x + 1), digit x i * (i.factorial - 1)

/-- The number of parent steps required to reach zero. -/
noncomputable def depth (x : ℕ) : ℕ := sInf {k : ℕ | (parent^[k]) x = 0}

/-- Membership in the infinite trunk, expressed by unbounded descendants. -/
def OnTrunk (x : ℕ) : Prop := ∀ M : ℕ, ∃ y ≥ M, ∃ k : ℕ, (parent^[k]) y = x

/-- The vertex on the infinite trunk at the specified index. -/
noncomputable def trunk (k : ℕ) : ℕ := sInf {x : ℕ | OnTrunk x ∧ depth x = k}

theorem main : ∀ n : ℕ, 2 < n → trunk (depth n.factorial) = n.factorial + 1 := by
  sorry

end OMA.S_oeis_a219665
