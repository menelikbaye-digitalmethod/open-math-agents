import Mathlib

/-!
# A135414: a closed form for the recursion `a(n) = n - a(a(n-2))`

Source: https://oeis.org/A135414
Credit: @synrize

A135414 (Daniel Platt, 2008) is defined by

  a(1) = a(2) = 1 and, for n >= 3, a(n) = n - a(a(n-2)).

It is a generalization of Hofstadter's G-sequence.  Its data line starts

  1, 1, 2, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 9, 10, 11, 12, 12, 12, 13, 14, 14, 15, 16, ...

The entry records the closed form (Michael Somos, 2011)

  a(n) = 2 + floor(n*phi) + floor((n+1)*phi) - floor((n+3)*phi),  where phi = (sqrt(5) - 1)/2.

This is the claim formalised here, for every `n >= 1`.

Reading of the source (conventions made explicit):
* The offset of the entry is 1, and the recursion determines the sequence uniquely: for `n >= 3`
  the value `a(n)` depends on `a(n-2)` and on `a` at that value, which is smaller than `n`.  The
  definition below computes it by strong recursion on `n`, carrying the invariant `a(n) <= n` so
  that the recursive calls are well founded.
* `floor` is the integer floor of a real number, and `phi = (sqrt(5) - 1)/2`.
* The closed form is stated as an identity in the integers, both sides cast to `ℤ`.

Data check: the recursion below gives
`1, 1, 2, 3, 4, 4, 4, 5, 6, 6, 7, 8, 9, 9, 9, 10, 11, 12, 12, 12, 13, 14, 14, 15, 16, 17, 17, 17,
18, 19, ...` for `n = 1, ..., 30`, matching the data line of the entry.  The right-hand side was
checked against the recursion for all `n <= 200000` and agreed at every index.
-/

namespace OMA.S_oeis_a135414

/-- `(sqrt(5) - 1)/2`, the golden ratio conjugate. -/
noncomputable def phi : ℝ :=
  (Real.sqrt 5 - 1) / 2

/-- The value `a(n)` of A135414 together with the invariant `a(n) <= n`, computed by strong
recursion: `a(1) = a(2) = 1` and `a(n) = n - a(a(n-2))` for `n >= 3`.  The value at `n = 0` is set
to `0`, which is never used by the recursion for `n >= 3` and only keeps the invariant true
everywhere. -/
noncomputable def aAux (n : ℕ) : {v : ℕ // v ≤ n} :=
  Nat.strongRec (motive := fun n => {v : ℕ // v ≤ n}) (fun n ih =>
    if hn0 : n = 0 then ⟨0, by omega⟩
    else if hn : n ≤ 2 then ⟨1, by omega⟩
    else
      let x := ih (n - 2) (by omega)
      let y := ih x.val (by have := x.property; omega)
      ⟨n - y.val, by have := y.property; omega⟩) n

/-- A135414: `a(1) = a(2) = 1` and `a(n) = n - a(a(n-2))` for `n >= 3`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (aAux n).val

/-- The closed form recorded in A135414:
`a(n) = 2 + floor(n*phi) + floor((n+1)*phi) - floor((n+3)*phi)` for every `n >= 1`, with
`phi = (sqrt(5) - 1)/2`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (a n : ℤ) =
        2 + ⌊(n : ℝ) * phi⌋ + ⌊((n : ℝ) + 1) * phi⌋ - ⌊((n : ℝ) + 3) * phi⌋ := by
  sorry

end OMA.S_oeis_a135414
