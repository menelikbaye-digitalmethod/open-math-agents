import Mathlib

/-!
# Given $N$, find the largest $U=ab=cd$ with $a,b,c,d\leq N$

Source: https://mathoverflow.net/questions/283066
Credit: @amp2600

The question asks for the greatest product of two positive integers at most
`n` with two distinct unordered factor pairs. We use zero if there is no
such positive product.
-/

namespace OMA.S_mo_283066

def HasTwoFactorPairs (n u : ℕ) : Prop :=
  ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n ∧
    a * b = u ∧ c * d = u ∧ (a, b) ≠ (c, d) ∧ (a, b) ≠ (d, c)

def score (p q : ℕ) : ℕ :=
  (p * (p - 1)) * (q * (q - 1))

def largest (n : ℕ) : ℕ :=
  (Finset.Icc 2 n.sqrt).sup fun p => score p (n / p)

theorem main : ∀ n : ℕ, IsGreatest (insert 0 {u | HasTwoFactorPairs n u}) (largest n) := by
  sorry

end OMA.S_mo_283066
