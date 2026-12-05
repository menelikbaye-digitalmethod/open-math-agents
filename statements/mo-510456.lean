import Mathlib

/-!
# MathOverflow 510456: the worked example a_{10,2} = 45

Source: https://mathoverflow.net/questions/510456
Formalization: AI-generated with Claude Code (model claude-fable-5-2), submitted by @hungryfish123.

In base n, for a positive integer m and a digit d, the question lets s_d be the smallest positive
integer such that d appears in the base-n expansion of s_d * m, and sets a_{n,m} to the maximum of
the s_d over all digits d. It illustrates this with n = 10 and m = 2: the digit 0 first appears at
k = 5, the digit 3 at k = 15, 4 at k = 2, 5 at k = 25, 6 at k = 3, 7 at k = 35, 8 at k = 4 and
9 at k = 45, so that a_{10,2} = 45.

Formalization notes:
* This formalizes only that worked example: the eight first appearances the question lists, and
  a_{10,2} = 45, stated as: every digit has first appeared by k = 45, and the digit 9 first
  appears exactly at k = 45.
* Not formalized: the subject of the question itself, a closed form for a_{n,m} when m > n, and
  the formula it quotes for n > m.
-/

namespace OMA.S_mo_510456

/-- `FirstAt n m d k`: `k` is the smallest positive integer such that the digit `d` appears in
the base-`n` expansion of `k * m`. This is `s_d = k` in the question. -/
abbrev FirstAt (n m d k : ℕ) : Prop :=
  0 < k ∧ d ∈ Nat.digits n (k * m) ∧ ∀ j ∈ Finset.Ico 1 k, d ∉ Nat.digits n (j * m)

theorem main :
    FirstAt 10 2 0 5 ∧ FirstAt 10 2 3 15 ∧ FirstAt 10 2 4 2 ∧ FirstAt 10 2 5 25 ∧
    FirstAt 10 2 6 3 ∧ FirstAt 10 2 7 35 ∧ FirstAt 10 2 8 4 ∧ FirstAt 10 2 9 45 ∧
    (∀ d ∈ Finset.range 10, ∃ k ∈ Finset.Icc 1 45, FirstAt 10 2 d k) := by
  sorry

end OMA.S_mo_510456
