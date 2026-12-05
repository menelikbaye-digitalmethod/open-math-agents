import Mathlib

/-!
# Smallest perfect powers that concatenate a permutation of 1..n (OEIS A353025)

Source: https://mathoverflow.net/questions/435190
-- Credit: @max-otc

Marco Ripà's answer describes OEIS A353025: the smallest perfect power written in base 10 as the
concatenation of some permutation of the integers `1, ..., n`. He conjectures (arXiv preprint
"On some open problems concerning perfect powers") that all `A353025(n)` with `n > 1` are perfect
squares only, i.e. never a perfect cube, fourth power, or any higher power (only
`A353025(1) = 1^3` is a cube). The answer argues this is almost certainly false.

Conventions: a perfect power is `b ^ j` with `j ≥ 2`. `concatNum l` is the base-10 number whose
digits are those of the entries of `l` written one after another, in order. For each `n ≥ 2`, if
`m` is the least perfect power that is `concatNum l` for some permutation `l` of `1, ..., n`,
then `m` is a perfect square and is not a `j`-th power for any `j ≥ 3`.
-/

namespace OMA.S_mo_435190

/-- Concatenation, in base 10, of the decimal representations of the entries of a list. -/
def concatNum (l : List ℕ) : ℕ :=
  l.foldl (fun acc k => acc * 10 ^ (Nat.digits 10 k).length + k) 0

/-- `m` is a perfect power: `m = b ^ j` with `j ≥ 2`. -/
def IsPerfectPower (m : ℕ) : Prop := ∃ b j : ℕ, 2 ≤ j ∧ m = b ^ j

/-- The set of perfect powers that are the concatenation of a permutation of `1, ..., n`. -/
def S (n : ℕ) : Set ℕ :=
  {m | IsPerfectPower m ∧ ∃ l : List ℕ, l.Perm (List.range' 1 n) ∧ concatNum l = m}

theorem main : ∀ n m : ℕ, 2 ≤ n → IsLeast (S n) m →
    (∃ b : ℕ, m = b ^ 2) ∧ ¬ ∃ b j : ℕ, 3 ≤ j ∧ m = b ^ j := by
  sorry

end OMA.S_mo_435190
