import Mathlib

/-!
# A077712: smallest squarefree number > a(n-1) containing all the digits of a(n-1)

Source: https://oeis.org/A077712
Credit: @jarrettbranch

A077712 is `a(1) = 1`, and `a(n)` = the smallest squarefree number `> a(n-1)` which contains all
the digits of `a(n-1)`: `1, 10, 101, 110, 1001, 1010, 10001, ...`. The entry records:
*Conjecture: Terms contain only two types of digits, i.e., 0 and 1.*

Conventions:
* "Contains all the digits of `x`" counts multiplicity: the multiset of decimal digits of `x` is
  contained in that of `m`. This is the reading the data require. Under plain set containment,
  `102 = 2 * 3 * 17` (squarefree, digits `{0, 1, 2} ⊇ {0, 1}`) would follow `101` instead of
  `110`.
* Such an `m` always exists (e.g. append suitable digits), so `sInf` is the actual minimum.
  `term n` is `a(n+1)`.
* "Only the digits 0 and 1" means every decimal digit of every term is at most `1`.
-/

namespace OMA.S_oeis_a077712

/-- The decimal digits of `m` contain those of `x`, with multiplicity. -/
def ContainsDigits (x m : ℕ) : Prop :=
  (Nat.digits 10 x : Multiset ℕ) ≤ (Nat.digits 10 m : Multiset ℕ)

/-- `term n = a(n+1)`: `a(1) = 1`, then the smallest squarefree number above the previous term
that contains all its digits. -/
noncomputable def term : ℕ → ℕ
  | 0 => 1
  | n + 1 => sInf {m | term n < m ∧ Squarefree m ∧ ContainsDigits (term n) m}

/-- OEIS A077712 conjecture: every term has only the digits 0 and 1. -/
theorem main : ∀ n : ℕ, ∀ d ∈ Nat.digits 10 (term n), d ≤ 1 := by
  sorry

end OMA.S_oeis_a077712
