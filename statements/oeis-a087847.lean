import Mathlib

/-!
# OEIS A087847: where it first differs from A002024(n-3)

Source: https://oeis.org/A087847

A087847 (Roger L. Bagula, Oct 07 2003), offset 1:

  a(n) = a(|n - a(n-1)|) + a(a(a(|n - a(n-4)|))),

with a(1) = a(2) = a(3) = a(4) = 1. The PARI program in the entry (Charles R Greathouse IV,
Jan 20 2016) is

  a(n) = if(n<5, return(1)); a(abs(n - a(n-1))) + a(a(a(abs(n - a(n-4)))))

Comment in the entry (M. F. Hasler, Apr 19 2014):

  From which numbers n>3 on is this sequence different from A002024(n-3), if ever?

A002024 is the sequence in which k appears k times (offset 1): 1, 2, 2, 3, 3, 3, 4, ...
Its entry gives a(n) = floor(sqrt(2n) + 1/2) and a(n) = floor((A000196(8*n)+1)/2), where A000196
is the integer square root.

The entry has one more comment (Bagula): that even higher order recursions of this kind for the
original and skip-term versions of the Hofstadter Q-sequence A005185 will exist as well. It names a
family of recursions and has no precise mathematical content, so it is not formalized. Hasler's
question is the one precise open question in the entry, and it is the one stated here.

Reading of the question: the sequence agrees with A002024(n-3) on all listed terms (n = 4, ..., 86).
The question asks for the index n > 3 from which the two sequences differ, that is the least
n > 3 with a(n) different from A002024(n-3), and allows that there is none (if ever). `main` states
the answer: such an n exists, and the least one is 109. If the sequences never differed, or first
differed at another index, `main` would be false.

Conventions.
* `a n` is defined by well-founded recursion: `a n = 1` for `n < 5` (this also gives `a 0 = 1`,
  as in the PARI and Mathematica programs of the entry), and for `n >= 5` the recursion above, with
  `|n - m|` written `Int.natAbs ((n : ℤ) - (m : ℤ))`.
* Lean needs every recursive call to be at a smaller index. So each of the four nested calls is
  guarded: `if index < n then a index else 0`. The value 0 is a junk value. For the actual
  sequence every index used at step n lies between 1 and n - 1, so the junk branch is never
  taken there, and `a n` is A087847(n).
* `A002024 m = (Nat.sqrt (8 * m) + 1) / 2`, the formula floor((A000196(8m)+1)/2) of A002024, with
  natural-number division rounding down. It is only used at `m = n - 3 >= 1`.
-/

namespace OMA.S_oeis_a087847

/-- A087847: `a n = 1` for `n < 5`, and for `n >= 5`
`a n = a |n - a (n-1)| + a (a (a |n - a (n-4)|))`; each recursive call is guarded by
`index < n` (junk value 0 otherwise, never used by the actual sequence). -/
def a (n : ℕ) : ℕ :=
  if _h : n < 5 then 1 else
    (if _hx : Int.natAbs ((n : ℤ) - (a (n - 1) : ℤ)) < n then
        a (Int.natAbs ((n : ℤ) - (a (n - 1) : ℤ))) else 0) +
    (if _hy : Int.natAbs ((n : ℤ) - (a (n - 4) : ℤ)) < n then
      (if _hy2 : a (Int.natAbs ((n : ℤ) - (a (n - 4) : ℤ))) < n then
        (if _hy3 : a (a (Int.natAbs ((n : ℤ) - (a (n - 4) : ℤ)))) < n then
          a (a (a (Int.natAbs ((n : ℤ) - (a (n - 4) : ℤ))))) else 0)
       else 0)
     else 0)
termination_by n
decreasing_by all_goals omega

/-- A002024 (offset 1): `k` appears `k` times; `A002024 m = floor((isqrt(8 m) + 1) / 2)`. -/
def A002024 (m : ℕ) : ℕ := (Nat.sqrt (8 * m) + 1) / 2

/-- The least `n > 3` at which A087847(n) differs from A002024(n - 3) exists and is 109. -/
theorem main : IsLeast {n : ℕ | 3 < n ∧ a n ≠ A002024 (n - 3)} 109 := by
  sorry

end OMA.S_oeis_a087847
