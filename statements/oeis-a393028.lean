import Mathlib

/-!
# OEIS A393028: numbers with two representations as sums of powers with decreasing exponents

Source: https://oeis.org/A393028
Credit: Sudharsan Rajendiran

A393028 lists the numbers that can be written in more than one way as
`s_1^x_1 + ... + s_t^x_t` with `0 < s_1 < ... < s_t` and `x_1 > ... > x_t > 1` for some
`t > 0`, with the restriction that if `s_1 = 1` then `x_1` is the least possible. The entry
conjectures that every integer greater than 1543 appears in the sequence. We state this.

Conventions: a representation is a nonempty list of pairs `(s_i, x_i)` in order
`i = 1, ..., t`; the pairwise condition on the list gives `s_i < s_j` and `x_i > x_j` for
`i < j`. If `s_1 = 1`, the least possible exponent is `x_1 = x_2 + 1` when `t ≥ 2` and
`x_1 = 2` when `t = 1` (as in the entry's examples `9 = 1^4 + 2^3` and
`17 = 1^3 + 4^2`). More than one way means two distinct representations.
-/

namespace OMA.S_oeis_a393028

/-- `l` is an admissible representation of `n`. -/
def IsRep (n : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  l ≠ [] ∧ (∀ p ∈ l, 1 ≤ p.1 ∧ 2 ≤ p.2) ∧
    l.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
    (l.map fun p => p.1 ^ p.2).sum = n ∧
    (l.head?.map Prod.fst = some 1 →
      l.head?.map Prod.snd = some ((l.tail.head?.map Prod.snd).getD 1 + 1))

/-- Membership in A393028: at least two distinct admissible representations. -/
def InSeq (n : ℕ) : Prop := ∃ l₁ l₂ : List (ℕ × ℕ), l₁ ≠ l₂ ∧ IsRep n l₁ ∧ IsRep n l₂

theorem main : ∀ n : ℕ, 1543 < n → InSeq n := by
  sorry

end OMA.S_oeis_a393028
