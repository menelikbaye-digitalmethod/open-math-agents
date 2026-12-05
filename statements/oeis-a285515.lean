import Mathlib

/-!
# OEIS A285515: the {00 -> 0, 11 -> 1}-transform of A285501 is the 0-limiting word of 0 -> 11, 1 -> 0101

Source: https://oeis.org/A285515 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @SulkBash.

Entry (Clark Kimberling, Apr 2017), offset 1: {00->0, 11->1}-transform of A285501.
Comment: As a word, A285501 = 0011001100110011111100110011111100110011..., so that the transform of
A285501 that results from the substitutions 00->0 and 11->1 is 0101010111010111010101010101110101110....
The sequence is also the 0-limiting word of the morphism 0->11, 1->0101.
A285501 (offset 1): 0-limiting word of the morphism 0->11, 1->0011; its comment: if the number of
iterations is even, the 0-word evolves from 0 -> 11 -> 00110011 -> 111100110011111100110011 -> ...
(the entry's program iterates the morphism on the word 0 an even number of times).

Formalization notes:
* `phi` and `psi` are the morphisms 0 -> 11, 1 -> 0011 and 0 -> 11, 1 -> 0101 on finite words (only the
  letters 0 and 1 occur; any letter other than 0 is sent as 1 is). `phiIter k` and `psiIter k` are their
  k-th iterates applied to the word 0. The iterates of even order start with 0 and each extends the one
  before; their limits are the 0-limiting words (A285501 for `phi`).
* `tr` is the entry's program `StringReplace[w, {"00" -> "0", "11" -> "1"}]`: the word is scanned from the
  left; at each position the factor 0,0 is replaced by 0 or the factor 1,1 by 1 (the scan then goes on after
  that factor), and a letter that starts neither factor is copied.
* `A285515 i` (i >= 1) is the i-th letter of the transform of A285501, read off the transform of the even
  iterate `phiIter (2 * i + 2)`, which has more than 2 i letters; the first terms are
  0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, ..., the entry's data.
* `limPsi i` (i >= 1) is the i-th letter of the 0-limiting word of `psi`, read off the even iterate
  `psiIter (2 * i + 2)`, which has more than i letters.
* `main` states the comment's claim: the two sequences agree at every i >= 1.
-/

namespace OMA.S_oeis_a285515

/-- The morphism 0 -> 11, 1 -> 0011 (A285501). -/
def phi : List ℕ → List ℕ
  | [] => []
  | 0 :: t => 1 :: 1 :: phi t
  | _ :: t => 0 :: 0 :: 1 :: 1 :: phi t

/-- The morphism 0 -> 11, 1 -> 0101. -/
def psi : List ℕ → List ℕ
  | [] => []
  | 0 :: t => 1 :: 1 :: psi t
  | _ :: t => 0 :: 1 :: 0 :: 1 :: psi t

/-- The k-th iterate of `phi` applied to the word 0. -/
def phiIter (k : ℕ) : List ℕ := phi^[k] [0]

/-- The k-th iterate of `psi` applied to the word 0. -/
def psiIter (k : ℕ) : List ℕ := psi^[k] [0]

/-- `StringReplace` with the rules 00 -> 0 and 11 -> 1, scanning from the left. -/
def tr : List ℕ → List ℕ
  | 0 :: 0 :: t => 0 :: tr t
  | 1 :: 1 :: t => 1 :: tr t
  | x :: t => x :: tr t
  | [] => []

/-- A285515(i) for i >= 1: the i-th letter of the {00 -> 0, 11 -> 1}-transform of A285501. -/
def A285515 (i : ℕ) : ℕ := (tr (phiIter (2 * i + 2))).getD (i - 1) 0

/-- The i-th letter (i >= 1) of the 0-limiting word of the morphism 0 -> 11, 1 -> 0101. -/
def limPsi (i : ℕ) : ℕ := (psiIter (2 * i + 2)).getD (i - 1) 0

/-- Kimberling's claim: the transform is the 0-limiting word of 0 -> 11, 1 -> 0101. -/
theorem main : ∀ i : ℕ, 1 ≤ i → A285515 i = limPsi i := by
  sorry

end OMA.S_oeis_a285515
