import Mathlib

/-!
# A026270: Strings with unit steps from 0 to 1.

Source: https://oeis.org/A026270
Name: Number of `(s(0), ..., s(n))` such that every `s(i)` is a nonnegative
integer, `s(0) = 0`, `s(1) = 1 = s(n)`, `|s(i) - s(i-1)| <= 1` for `i >= 2`,
and `|s(3) - s(2)| = 1` if `s(2) = 1`.  Also `T(n, n-1)` where `T` is the array
of A026268.

Conjecture (R. J. Mathar, Jun 23 2013):
`(n+3)*a(n) + 3*(-n-1)*a(n-1) + (-n-1)*a(n-2) + 3*(n-5)*a(n-3) = 0`
for `n >= 5`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The OEIS name also prints the clause `|s(2) - s(1)| = 1`; read literally it
contradicts the listed terms (it would force `a(2) = 0`), so it is omitted
here.  With the reading above the definition reproduces the listed terms
`1, 2, 6, 15, 39, 102, 270, 721, 1941` for `2 <= n <= 10`, and the recurrence
was checked for `5 <= n <= 21`.  The body stays `sorry`; a person reviews the
translation before merging.
-/

noncomputable section

open scoped Classical

namespace OMA.S_oeis_a026270

/-- Consecutive entries of a valid string differ by at most `1`. -/
def stepsOk (l : List ℕ) : Prop :=
  match l with
  | a :: b :: rest => Nat.dist a b ≤ 1 ∧ stepsOk (b :: rest)
  | _ => True

/-- The `i`-th entry of `l`, or `0` when `l` has fewer than `i + 1` entries. -/
def nth (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

/-- A list `l` encodes a valid string `s(0), ..., s(N)`. -/
def validString (N : ℕ) (l : List ℕ) : Prop :=
  l.length = N + 1 ∧
  nth l 0 = 0 ∧ nth l 1 = 1 ∧ nth l N = 1 ∧
  stepsOk l ∧
  (nth l 2 = 1 → Nat.dist (nth l 2) (nth l 3) = 1)

/-- `a026270 n` counts the valid strings `s(0), ..., s(n)`; see the docstring.
Every entry of a valid string is at most `n`, so enumerating
`Fin (n+1) → Fin (n+1)` suffices. -/
def a026270 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
      let len := n + 3
      ((Finset.univ : Finset (Fin len → Fin len)).filter
        fun s => validString (n + 2) ((List.finRange len).map (fun i => (s i).val))).card

theorem main :
    ∀ n : ℕ, 5 ≤ n →
      ((n + 3 : ℕ) : ℤ) * (a026270 n : ℤ)
        + 3 * (-(n + 1) : ℤ) * (a026270 (n - 1) : ℤ)
        + (-(n + 1) : ℤ) * (a026270 (n - 2) : ℤ)
        + 3 * ((n - 5 : ℕ) : ℤ) * (a026270 (n - 3) : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a026270
