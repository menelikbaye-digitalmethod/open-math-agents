import Mathlib

/-!
# OEIS A365625: digit-sharing / digit-avoiding sequence is finite

Source: https://oeis.org/A365625
Credit: Sudharsan Rajendiran

A365625 (offset 0): `a(0) = 0`, `a(1) = 1`. Let `i = a(n-2)` and `j = a(n-1)`; if `i, j` have a
digit in common, `a(n)` is the least novel number having no digit in common with either `i` or
`j`; if `i, j` have no common digit, `a(n)` is the least novel number having a digit in common with
at least one of `i` or `j` (decimal digits). The entry states that the sequence is conjectured to
be finite (its example reports that it ends after `a(24041) = 18592`). We state finiteness: at
some stage there is no admissible next term.

Conventions: `dig x` is the set of decimal digits of `x`, with `dig 0 = {0}` (Mathlib's
`Nat.digits 10 0` is empty). `terms k` lists the first `k + 2` terms, newest first; `Adm l k` says
that `k` is an admissible next term after the terms `l`, and the next term is the `sInf` of the
admissible numbers (only used while that set is nonempty). The sequence is finite if and only if
for some `n` no number is admissible after `terms n`.
-/

namespace OMA.S_oeis_a365625

/-- The set of decimal digits of `x` (with `dig 0 = {0}`). -/
def dig (x : ℕ) : Finset ℕ := if x = 0 then {0} else (Nat.digits 10 x).toFinset

/-- `k` is an admissible next term after the terms `l` (newest first): `k` is novel and, with
`j` the last and `i` the second-to-last term, `k` avoids all digits of `i, j` if `i, j` share a
digit, and otherwise shares a digit with `i` or `j`. -/
def Adm (l : List ℕ) (k : ℕ) : Prop :=
  k ∉ l ∧
    if (dig (l.tail.headD 0) ∩ dig (l.headD 0)).Nonempty then
      Disjoint (dig k) (dig (l.tail.headD 0) ∪ dig (l.headD 0))
    else ¬ Disjoint (dig k) (dig (l.tail.headD 0) ∪ dig (l.headD 0))

/-- The least admissible next term. -/
noncomputable def next (l : List ℕ) : ℕ := sInf {k : ℕ | Adm l k}

/-- The first `k + 2` terms of A365625, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 0]
  | k + 1 => next (terms k) :: terms k

theorem main : ∃ n : ℕ, {k : ℕ | Adm (terms n) k} = ∅ := by
  sorry

end OMA.S_oeis_a365625
