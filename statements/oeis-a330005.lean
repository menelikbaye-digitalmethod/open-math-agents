import Mathlib

/-!
# A330005: a(n) counts the square-words immediately before a(n), with a(1) = 0.

Source: https://oeis.org/A330005
Credit: @K0-3A

The entry (by Eric Angelini and Jean-Marc Falcoz, Nov 26 2019) defines a self-describing
sequence (offset 1)
`0, 0, 1, 0, 0, 1, 1, 2, 0, 0, 1, 0, 0, 1, 1, 2, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, ...`
and records the conjecture (COMMENTS):

  Conjecture: Every integer will appear in the sequence. (Although very slowly: after 10000
  terms, the biggest term is 5.)

The terms are nonnegative (keyword `nonn`), so "every integer" means every `m : ℕ`: we state
that for every `m` there is an `n ≥ 1` with `a n = m`.

The definition. A square is a word `X ++ X` with `X` nonempty. `a(1) = 0`, and for `n ≥ 2`,
`a(n)` is computed from the word `w = [a(1), …, a(n-1)]` of the earlier terms, following the
entry's comments and example:
* "Only the square-words are counted, not the cubes or the higher powers. The segment 1,1,1 will
  thus be followed by 0, and the same 0 will follow the segment 0,1,0,1,0,1,0,1 (because the
  pattern 0,1 is present four times instead of the required two, and because we don't accept
  splitting 0,1,0,1,0,1,0,1 in order to form two 0,1,0,1 substrings)." So a square `X ++ X`
  at the end of a word `P ++ X ++ X` is counted only if `P` does not end with `X` (it is not the
  end of a cube `X ++ X ++ X`) and `X` is not a proper power `Y ^ j`, `j ≥ 2` (then `X ++ X`
  would be a 4th, 6th, … power): `EndsWithSquare`.
* "Overlaps are admitted": counted squares of different lengths ending at the same place are all
  counted (with `a(1) = 1` instead, `1, 0, 0, 1, 0, 0` is followed by `2`, for `{0,0}` and
  `{100,100}`).
* "Immediately before": in the example, `a(8) = 2` because `0, 0, 1, 0, 0, 1, 1` ends with the
  squares `{11}` and `{00}` (positions 4-5, immediately to the left of `{11}`), "the remote
  square `{00}` that opens S is not 'immediately' to the left". So a counted square also counts
  when it sits immediately to the left of another one of the same length that counts, and so
  on: `a(n)` is the number of pairs `(L, k)` with `L, k ≥ 1` such that
  `w = P ++ (X₁ ++ X₁) ++ (X₂ ++ X₂) ++ ⋯ ++ (Xₖ ++ Xₖ)` with every `Xᵢ` of length `L` and each
  `Xᵢ ++ Xᵢ` counted at its own place (`EndsWithChain`, `next`). Equivalently, for each `L`, the
  number of squares in the longest such chain of half-length `L` ending `w`, summed over `L`.

Conventions, and why. The entry gives no formula; the chain rule "of the same length" is
reconstructed from the data. It reproduces the b-file (Jean-Marc Falcoz, `n = 1..10001`) at
every position checked: `n = 1..300` (first `4` at `n = 261`), `1240..1260` (`a(1249) = 4`
needs a chain of two squares of half-length `23`), `1760..1790` (first `5` at `n = 1771`),
`5000..5020` and `9970..10001`; and its largest value over the first `10001` terms is `5`, as
the comment says. Letting chains mix squares of different lengths gives `a(23) = 3` instead of
`2`. M. F. Hasler's PARI program (summing `1 + a(n - 2L + 1)` over the counted squares of
half-length `L` ending at `n - 1`) agrees with the data for `n ≤ 103` but gives `a(104) = 2`
instead of `1`, and a term `6` before `n = 10001`; we follow the data and the comments rather than
that program. The condition that `X` is not a proper power changes none of the first `10001`
terms; it implements the comment's `0,1,0,1,0,1,0,1` example (the split into two copies of
`0,1,0,1` is refused).
-/

namespace OMA.S_oeis_a330005

/-- `X` is a proper power: `X = Y ++ Y ++ ⋯ ++ Y` (`j` copies of a word `Y`) for some `j ≥ 2`.
Then necessarily `Y = X.take (X.length / j)`, and `j ≤ X.length` when `X ≠ []`. -/
def IsProperPower (X : List ℕ) : Prop :=
  ∃ j ∈ Finset.Icc 2 X.length, (List.replicate j (X.take (X.length / j))).flatten = X

instance (X : List ℕ) : Decidable (IsProperPower X) := by
  unfold IsProperPower; infer_instance

/-- The word `w` ends with a counted square of half-length `L`: `w = P ++ X ++ X` with
`X.length = L ≥ 1`, where `X` is not a proper power and `P` does not end with `X`.
Here `X = w.rtake L` (the last `L` letters of `w`), `P ++ X = w.rdrop L` (all but the last `L`
letters) and `P = w.rdrop (2 * L)`; `<:+` is "is a suffix of". -/
def EndsWithSquare (w : List ℕ) (L : ℕ) : Prop :=
  1 ≤ L ∧ 2 * L ≤ w.length ∧ w.rtake L <:+ w.rdrop L ∧ ¬ IsProperPower (w.rtake L) ∧
    ¬ w.rtake L <:+ w.rdrop (2 * L)

instance (w : List ℕ) (L : ℕ) : Decidable (EndsWithSquare w L) := by
  unfold EndsWithSquare; infer_instance

/-- The word `w` ends with a chain of `k` adjacent counted squares of the same half-length `L`:
`w = P ++ (X₁ ++ X₁) ++ ⋯ ++ (Xₖ ++ Xₖ)` with every `Xᵢ` of length `L`, each `Xᵢ ++ Xᵢ` counted at
its own place: for every `i < k`, `w` without its last `2 * L * i` letters ends with a counted
square of half-length `L`. -/
def EndsWithChain (w : List ℕ) (L k : ℕ) : Prop :=
  ∀ i < k, EndsWithSquare (w.rdrop (2 * L * i)) L

instance (w : List ℕ) (L k : ℕ) : Decidable (EndsWithChain w L k) := by
  unfold EndsWithChain; infer_instance

/-- The term that follows the word `w = [a(1), …, a(n-1)]`: the number of pairs `(L, k)` with
`L, k ≥ 1` such that `w` ends with a chain of `k` counted squares of half-length `L`.
Both `L` and `k` are at most `w.length` (a chain has length `2 * L * k ≤ w.length`), so the
pairs are searched in `[1, w.length] × [1, w.length]`. -/
def next (w : List ℕ) : ℕ :=
  ((Finset.Icc 1 w.length ×ˢ Finset.Icc 1 w.length).filter
    fun p : ℕ × ℕ => EndsWithChain w p.1 p.2).card

/-- `terms n = [a(1), a(2), …, a(n)]`, with `a(1) = 0`. -/
def terms : ℕ → List ℕ
  | 0 => []
  | 1 => [0]
  | n + 2 => terms (n + 1) ++ [next (terms (n + 1))]

/-- `a n` is the `n`-th term of A330005 (offset 1; `a 0 = 0` is a junk value). -/
def a (n : ℕ) : ℕ := (terms n).getLast?.getD 0

/-- Conjecture of Eric Angelini and Jean-Marc Falcoz in OEIS A330005: every nonnegative integer
appears in the sequence. -/
theorem main : ∀ m : ℕ, ∃ n, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a330005
