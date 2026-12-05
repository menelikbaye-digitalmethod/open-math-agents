import Mathlib

/-!
# Sierpiński's conjecture: 5/n as a sum of three unit fractions

Source: https://oeis.org/A281532 (OEIS A281532 comment; the conjecture is due to Wacław Sierpiński)
Credit: @coolab342

The conjecture, verbatim from the source: Sierpiński conjectured that for any integer n > 3
there exist positive integers a, b, c so that 5/n = 1/a + 1/b + 1/c.

Modelling choices:
* The source writes n > 3 for an integer n, so n ranges over the natural numbers with 3 < n.
* Positive integers a, b, c are represented as natural numbers together with 0 < a, 0 < b and
  0 < c, so that the unit fractions 1/a, 1/b, 1/c are defined and nonvanishing.
* The identity 5/n = 1/a + 1/b + 1/c is stated in ℚ, i.e. as an exact identity of rationals.
  There is no truncation and no rounding: 5/n is the rational number 5 divided by n, and the
  three summands are the rational unit fractions.
* The OEIS comment has a second sentence: if the conjecture is true, then 5 appears only once in
  the sequence. That sentence is a remark about the sequence A281532 itself (whose definition
  involves the least numerator of a proper fraction needing n or more terms as a signed sum of
  distinct unit fractions), not part of Sierpiński's conjecture, so it is not formalised here.

Status note for the reviewer: the conjecture is open. It has been verified computationally for all
n up to very large bounds; no proof or refutation is claimed. The body of main is sorry on
purpose, since this file only states the problem.
-/

namespace OMA.S_oeis_a281532

/-- Sierpiński's conjecture: for every integer n > 3 there are positive integers a, b, c with
5/n = 1/a + 1/b + 1/c. -/
theorem main : ∀ n : ℕ, 3 < n →
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      (5 : ℚ) / (n : ℚ) = (1 : ℚ) / (a : ℚ) + (1 : ℚ) / (b : ℚ) + (1 : ℚ) / (c : ℚ) := by
  sorry

end OMA.S_oeis_a281532
