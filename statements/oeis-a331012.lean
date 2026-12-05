import Mathlib

/-!
# OEIS A331012: record numbers of integer triangles with the same area

Source: https://oeis.org/A331012
Credit: Sudharsan Rajendiran

A331012 (offset 1) lists the values `16 * area^2` of triangles with integer sides `i ≤ j ≤ k` such
that more triples of sides produce this area than produce any smaller area. The entry
(Hugo Pfoertner, Jan 2020) lists 19 terms and records the conjectured further terms
`226195200` (42 representations), `230630400` (52 representations) and `372556800`
(55 representations). We state that these are `a(20)`, `a(21)`, `a(22)`, with those counts.

Conventions: by Heron's formula, `16 * area^2 = (i+j+k)(-i+j+k)(i-j+k)(i+j-k)`. `f A` counts the
triples of positive integers `i ≤ j ≤ k` with `k < i + j` (non-degenerate triangles) for which this
product equals `A`; every side is at most the perimeter, which is at most `A`, so the search box
`[1, A]^3` is complete. `A` is a record when `0 < A` and `f B < f A` for every `B < A`;
`a n` is the `n`-th record (`Nat.nth` counts from `0`).
-/

namespace OMA.S_oeis_a331012

/-- The number of integer triangles `i ≤ j ≤ k` with `16 * area^2 = A`. -/
def f (A : ℕ) : ℕ :=
  ((Finset.Icc 1 A ×ˢ Finset.Icc 1 A ×ˢ Finset.Icc 1 A).filter fun t =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.2.2 < t.1 + t.2.1 ∧
      ((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) * (-(t.1 : ℤ) + t.2.1 + t.2.2) *
        ((t.1 : ℤ) - t.2.1 + t.2.2) * ((t.1 : ℤ) + t.2.1 - t.2.2) = A).card

/-- `A` sets a new record for the number of triangles. -/
def IsRecord (A : ℕ) : Prop := 0 < A ∧ ∀ B < A, f B < f A

/-- A331012(n): the `n`-th record value of `16 * area^2`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsRecord (n - 1)

theorem main :
    (a 20 = 226195200 ∧ f 226195200 = 42) ∧ (a 21 = 230630400 ∧ f 230630400 = 52) ∧
      (a 22 = 372556800 ∧ f 372556800 = 55) := by
  sorry

end OMA.S_oeis_a331012
