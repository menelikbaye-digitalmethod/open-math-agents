import Mathlib

/-!
# OEIS A375824: triangular numbers whose sum of digits is 9

Source: https://oeis.org/A375824
Credit: Sudharsan Rajendiran

A375824 lists the triangular numbers whose (base-10) sum of digits is 9. The entry notes the
infinite subsequences `2·10^(2k) + 13·10^k + 21`, `2·10^(2k) + 31·10^k + 120`,
`32·10^(2k) + 4·10^k` and `32·10^(2k) + 12·10^k + 1`, and conjectures that the last term not of one
of those subsequences is `a(53) = 210010000005`. We state this as: `210010000005` is a term that is
not of any of the four forms, and every term greater than `210010000005` is of one of the four forms
for some `k`. (That `210010000005` is the 53rd term is a finite check, not included.)

Conventions: `m` is triangular iff `m = j(j+1)/2` for some natural `j`; the sum of digits is
`(Nat.digits 10 m).sum`; `k` ranges over the natural numbers.
-/

namespace OMA.S_oeis_a375824

/-- `m` is a term of A375824: a triangular number with digit sum `9`. -/
def IsTerm (m : ℕ) : Prop := (∃ j : ℕ, m = j * (j + 1) / 2) ∧ (Nat.digits 10 m).sum = 9

/-- `m` belongs to one of the four infinite subsequences listed in the entry. -/
def InFamilies (m : ℕ) : Prop :=
  ∃ k : ℕ, m = 2 * 10 ^ (2 * k) + 13 * 10 ^ k + 21 ∨ m = 2 * 10 ^ (2 * k) + 31 * 10 ^ k + 120 ∨
    m = 32 * 10 ^ (2 * k) + 4 * 10 ^ k ∨ m = 32 * 10 ^ (2 * k) + 12 * 10 ^ k + 1

theorem main :
    (IsTerm 210010000005 ∧ ¬ InFamilies 210010000005) ∧
      ∀ m : ℕ, IsTerm m → 210010000005 < m → InFamilies m := by
  sorry

end OMA.S_oeis_a375824
