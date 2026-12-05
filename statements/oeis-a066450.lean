import Mathlib

namespace OMA.S_oeis_a066450

open Filter Function Topology

def reverseAdd (b m : ℕ) : ℕ :=
  m + Nat.ofDigits b (Nat.digits b m).reverse

def neverPalindromic (b m : ℕ) : Prop :=
  ∀ k : ℕ, let digits := Nat.digits b ((reverseAdd b)^[k] m)
    digits ≠ digits.reverse

/-- The least starting value, with the source's value of minus one
when every starting value reaches a palindrome. -/
noncomputable def leastStart (b : ℕ) : ℤ := by
  classical
  let bad := {m : ℕ | neverPalindromic b m}
  exact if bad.Nonempty then (sInf bad : ℕ) else -1

/-- The asymptotic, equality-infinitely-often, and positivity questions
in A066450.
Sources: https://oeis.org/A066450 and https://oeis.org/A060382 -/
theorem main :
    Tendsto (fun b : ℕ => (leastStart b : ℝ) / (b : ℝ)^2) atTop (𝓝 1) ∧
    Set.Infinite {b : ℕ | 2 ≤ b ∧ leastStart b = (b : ℤ)^2 - (b : ℤ) - 1} ∧
    ∀ b : ℕ, 2 ≤ b → 0 < leastStart b := by
  sorry

end OMA.S_oeis_a066450
