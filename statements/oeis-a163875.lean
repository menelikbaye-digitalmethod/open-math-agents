import Mathlib

/-!
# A163875: a(n) = n - a(a(n-4)) with a(0) = a(1) = a(2) = a(3) = 0

Source: https://oeis.org/A163875
Credit: @synrize

A163875 (Daniel Platt, 2009) is the sequence

  `a(0) = a(1) = a(2) = a(3) = 0`,   `a(n) = n - a(a(n-4))` for `n >= 4`,

a close relative of Hofstadter's G-sequence A005206 and member of the family
`a(n) = n - a(a(n-k))` with `k` initial zeros (here `k = 4`).  Its data line starts

  0, 0, 0, 0, 4, 5, 6, 7, 4, 4, 4, 4, 8, 9, 10, 11, 12, 13, 14, 15, 12, 12, 12, 12, 16, ...

The entry records the multiplicity claim (in the comment beginning "A very near
generalization of the Hofstadter G-sequence"):

  Every a(n) occurs either exactly one or exactly five times (except from the initial values).

Reading of the source (conventions made explicit):
* The claim is about the values of the sequence, that is, about the multiplicities of the
  numbers occurring as `a(n)`.  The initial values are the four zeros
  `a(0) = a(1) = a(2) = a(3) = 0`, so the value `0` occurs four times and is the exception
  named in the parenthetical.  The values `1`, `2` and `3` do not occur at all, so the
  statement is made for every `v >= 4`, that is, for every value the sequence takes other than
  the initial `0`.
* "occurs exactly `k` times" is `Set.ncard {n | a n = v} = k`.  `Set.ncard` is `0` for an
  infinite set, so each of the two alternatives also asserts that the value occurs only
  finitely often.
* The entry continues: "A block of five occurrences of the same number n is after the first one
  interrupted by the following three elements: n+1, n+2 and n+3."  This describes which values
  occur once and which occur five times; it is a commentary on the same claim, not a separate
  proposition.
* The sentence labelled "Conjecture" in the entry describes a tree drawn from the sequence and
  asserts that it has a certain recursive structure; it mentions no precise property of the
  sequence and is not a truth-valued mathematical statement.  The multiplicity claim above is
  the truth-valued content of the entry, and it is what is formalised here.

Data check: with `a` as defined below, the first terms are

  0, 0, 0, 0, 4, 5, 6, 7, 4, 4, 4, 4, 8, 9, 10, 11, 12, 13, 14, 15, 12, 12, 12, 12, 16, ...

matching the data line of the entry.  The multiplicities have been checked by computation for
all indices up to `3 * 10^5`: the values taken are exactly `0` and all integers from `4` to
`185412`; the value `0` occurs four times (`n = 0, 1, 2, 3`) and every value `v >= 4` occurs
either once or five times (for instance `4`, `12`, `16`, `24`, `32`, `36` occur five times in
that range).  Thus the instance `a(16..23) = 12, 13, 14, 15, 12, 12, 12, 12` quoted in the
entry is reproduced: `12` occurs once at `n = 16` and four more times at `n = 20, 21, 22, 23`.
-/

namespace OMA.S_oeis_a163875

/-- The recursion of A163875, carrying the invariant `a n <= n` so that the nested recursive
call `a (a (n - 4))` is legitimate. -/
noncomputable def aAux (n : ℕ) : {v : ℕ // v ≤ n} :=
  Nat.strongRecOn n fun m ih =>
    if h : m ≤ 3 then ⟨0, by omega⟩
    else
      let x := ih (m - 4) (by omega)
      let y := ih x.1 (by have := x.2; omega)
      ⟨m - y.1, by omega⟩

/-- A163875(n): `a(0) = a(1) = a(2) = a(3) = 0` and `a(n) = n - a(a(n-4))` for `n >= 4`. -/
noncomputable def a (n : ℕ) : ℕ := (aAux n).1

/-- The multiplicity claim recorded in A163875: every value of the sequence, except the initial
`0`, occurs either exactly once or exactly five times. -/
theorem main :
    ∀ v : ℕ, 4 ≤ v →
      Set.ncard {n : ℕ | a n = v} = 1 ∨ Set.ncard {n : ℕ | a n = v} = 5 := by
  sorry

end OMA.S_oeis_a163875
