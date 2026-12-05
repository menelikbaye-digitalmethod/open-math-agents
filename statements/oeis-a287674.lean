import Mathlib

/-!
# A287674: Mathar's conjecture that A287674 is A286749 shifted by one index

Source: https://oeis.org/A287674
Credit: @kristianstoyl

A287674 (Clark Kimberling, Jun 02 2017), offset 1: "{0->1, 1->001}-transform of the infinite Fibonacci word
A003849."

Conjecture (comment by R. J. Mathar, Jun 14 2017): "Appears to be the same as A286749 shifted by one
place/index." Michel Dekking's comment of Sep 05 2020 in the same entry calls this "the remarkable conjecture
above by R. J. Mathar" and makes the shift precise: "How does one prove that A286749(n+1) = a(n), for n > 0?".
The statement below is exactly this: `A286749 (n + 1) = A287674 n` for every `n ≥ 1`.

A286749 (https://oeis.org/A286749, Clark Kimberling, May 14 2017), offset 1: "{0100->null}-transform of the
infinite Fibonacci word A003849", i.e. the word obtained from the Fibonacci word by deleting each occurrence of
0100 (the entry: "A003849 = 01001010010010100101001001010010..., and deleting each occurrence of 0100 gives
11001110011001110011010...").

Conventions:
- Words are lists of the digits 0 and 1. `fibSigma` is the Fibonacci morphism 0 -> 01, 1 -> 0 and `fib k` is
  its k-th iterate applied to the word 0. Each iterate is an initial segment of the next one, and their limit is
  the infinite Fibonacci word A003849 = 0, 1, 0, 0, 1, 0, 1, 0, ... (`fib k` has Fibonacci(k+2) letters).
- `phi` is the transform 0 -> 1, 1 -> 001, and `A287674 i` (for `i ≥ 1`, offset 1 as in the entry) is the
  `i`-th letter of the transformed word, read off the image of `fib i`, which has more than `i` letters; any
  later iterate gives the same letter. These four definitions are the ones of the merged statements
  `oeis-a287675` and `oeis-a287676`.
- `del` deletes the occurrences of 0100 scanning from left to right: if the word starts with 0100 these four
  letters are dropped and the scan goes on after them, otherwise the first letter is kept and the scan moves
  one letter on. This is the reading of the entry's Mathematica program (`StringReplace[w, {"0100" -> ""}]`,
  which replaces non-overlapping matches from left to right); it matters because occurrences of 0100 in the
  Fibonacci word can overlap in one letter (as in 0100100).
- `A286749 n` (for `n ≥ 1`, offset 1 as in the entry) is the `n`-th letter of `del (fib (n + 5))`. The word
  `fib (n + 5)` is long enough for this letter not to depend on the truncation: cutting the infinite word can
  only affect an occurrence of 0100 that overlaps the end of the truncated word, hence only the last three
  letters of the output, while `del (fib (n + 5))` has many more than `n + 3` letters.
- The values `A286749 0` and `A287674 0` are not used.

Data check: with the literal definitions, `A287674 1..18` and `A286749 1..15` agree with the DATA sections of
the two entries. With the fixed truncation `fib 14` (987 letters) in place of `fib i` and `fib (n + 5)`, all 86
DATA terms of A287674 and all 86 DATA terms of A286749 are reproduced.
-/

namespace OMA.S_oeis_a287674

/-- The Fibonacci morphism 0 -> 01, 1 -> 0 (only the letters 0 and 1 occur). -/
def fibSigma : ℕ → List ℕ
  | 0 => [0, 1]
  | _ => [0]

/-- The k-th iterate of the Fibonacci morphism applied to the word 0. -/
def fib (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap fibSigma)^[k] [0]

/-- The transform 0 -> 1, 1 -> 001. -/
def phi : ℕ → List ℕ
  | 0 => [1]
  | _ => [0, 0, 1]

/-- A287674(i) for i >= 1: the i-th letter of the {0->1, 1->001}-transform of the Fibonacci word. -/
def A287674 (i : ℕ) : ℕ := ((fib i).flatMap phi).getD (i - 1) 0

/-- Delete the occurrences of 0100, scanning from left to right. -/
def del : List ℕ → List ℕ
  | 0 :: 1 :: 0 :: 0 :: r => del r
  | x :: r => x :: del r
  | [] => []

/-- A286749(n) for n >= 1: the n-th letter of the {0100->null}-transform of the Fibonacci word. -/
def A286749 (n : ℕ) : ℕ := (del (fib (n + 5))).getD (n - 1) 0

/-- Mathar's conjecture, in the form given by Dekking: A286749(n+1) = A287674(n) for n > 0. -/
theorem main : ∀ n : ℕ, 1 ≤ n → A286749 (n + 1) = A287674 n := by
  sorry

end OMA.S_oeis_a287674
