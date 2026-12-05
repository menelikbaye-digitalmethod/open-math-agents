import Mathlib

/-!
# OEIS A130651: Kotesovec's conjectured closed form and Barker's empirical g.f. for 1/16 of the number of permutations of 0..n with exactly 3 maxima

Source: https://oeis.org/A130651 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A130651: 1/16 the number of permutations of 0..n having exactly 3 maxima. Offset 0; data
0, 0, 0, 0, 1, 17, 180, 1536, 11616, 81552, 545536, 3532544, ...

The conjectures, as the entry gives them:
  Conjecture: a(n) = 2^(n-8)*(3^(n+1) - 2^(n+2)*n + 2*n^2 - 3). - Vaclav Kotesovec, Nov 29 2012
  Empirical g.f.: -x^4*(3*x-1) / ((2*x-1)^3*(4*x-1)^2*(6*x-1)). - Colin Barker, Dec 06 2014
The entry also carries the remark "Empirical: a(n) = A000487(n+1)/16" (R. J. Mathar); it
compares with another entry (permutations with exactly two valleys) and is not stated here.

Formalization notes:
* A permutation of 0..n is a word: a list in which each of the numbers 0, ..., n occurs exactly
  once. The permutations of 0..n are the members of `(List.range (n + 1)).permutations`, each
  listed once.
* Maxima. The letter at position `i` of a word `w` (positions counted from 0) is a maximum when
  it is larger than the letter before it, if there is one, and larger than the letter after it,
  if there is one (`IsMax`; `w.getD k 0` is the letter at position `k`). So the first and the
  last letter count as maxima when they are larger than their only neighbour, and the single
  letter of a word of length 1 is a maximum. This convention is the one of the family of the
  entry: its cross-reference A100575 ("Half the number of permutations of 0..n with exactly two
  maxima") explains "a(2)=1 because there are two maxima in 2,0,1 and 1,0,2", where the maxima
  are the two end letters; and with maxima only at inner positions a word of five letters has
  at most two maxima, while the entry has a(4) = 1. `numMax w` is the number of positions of
  `w` that hold a maximum.
* `cnt n` is the number of permutations of 0..n with exactly 3 maxima, and `a n = cnt n / 16` is
  taken in `ℚ`, so that "1/16 the number" is not rounded.
* Check of these definitions against the entry: computed literally over all permutations of
  0..n, `cnt n / 16` is 0, 0, 0, 0, 1, 17, 180, 1536, 11616, 81552 for n = 0, ..., 9, the first
  ten terms of the entry.
* Offset 0, as in the entry. Kotesovec's formula is stated for every n ≥ 0 (the entry gives it no
  range); for n < 8 the power `2^(n-8)` has a negative exponent, so the formula is stated in
  `ℚ` with an integer exponent.
* The g.f. is the ordinary generating function Sum_{n>=0} a(n)*x^n. It is stated as an identity
  of formal power series over `ℚ` after multiplying both sides by the entry's denominator
  `(2*x-1)^3*(4*x-1)^2*(6*x-1)`, written as in the entry; its constant coefficient is 1, so it
  is invertible as a power series and nothing is lost.
-/

namespace OMA.S_oeis_a130651

/-- The letter at position `i` of the word `w` is a maximum: it is larger than the letter before
it (if `i` is not the first position) and larger than the letter after it (if `i` is not the last
position). -/
def IsMax (w : List ℕ) (i : ℕ) : Prop :=
  (0 < i → w.getD (i - 1) 0 < w.getD i 0) ∧ (i + 1 < w.length → w.getD (i + 1) 0 < w.getD i 0)

instance (w : List ℕ) (i : ℕ) : Decidable (IsMax w i) := by
  unfold IsMax
  infer_instance

/-- The number of maxima of the word `w`. -/
def numMax (w : List ℕ) : ℕ :=
  ((List.range w.length).filter (fun i => decide (IsMax w i))).length

/-- The number of permutations of 0..n with exactly 3 maxima. -/
def cnt (n : ℕ) : ℕ :=
  ((List.range (n + 1)).permutations.filter (fun w => decide (numMax w = 3))).length

/-- A130651(n): 1/16 of the number of permutations of 0..n with exactly 3 maxima. -/
def a (n : ℕ) : ℚ := (cnt n : ℚ) / 16

open PowerSeries in
/-- Kotesovec's closed form (every n ≥ 0) and Barker's g.f. -/
theorem main :
    (∀ n : ℕ, a n = (2 : ℚ) ^ ((n : ℤ) - 8) *
      ((3 : ℚ) ^ (n + 1) - (2 : ℚ) ^ (n + 2) * (n : ℚ) + 2 * (n : ℚ) ^ 2 - 3)) ∧
    PowerSeries.mk a * ((2 * X - 1) ^ 3 * (4 * X - 1) ^ 2 * (6 * X - 1)) =
      -X ^ 4 * (3 * X - 1) := by
  sorry

end OMA.S_oeis_a130651
