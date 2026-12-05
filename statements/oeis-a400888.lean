import Mathlib

/-!
# OEIS A400888: the quarter-turn corrected Stern contents take every positive value

Source: https://oeis.org/A400888
`V(n)` (offset 0) is the filled-empty word of column `n` of the Gosper-Lafitte triangle
(A000360), read from the narrow top downward, filled = 1 and empty = 0; it is A000361's `W(n)`
reversed. Starting from `(p, q) = (1, 1)`, read `V(n)` and replace `(p, q)` by `(p + q, q)`
after a 1 and by `(p, p + q)` after a 0; call the result `(p_n, q_n)`. With `f_n` and `e_n` the
numbers of 1s and 0s of `V(n)` (A000360(n) and A284556(n+1)), `a(n) = gcd(p_n - e_n, q_n + f_n)`,
the content of `(p_n, q_n) + J (f_n, e_n)` for `J` the quarter turn. Terms 2, 2, 1, 2, 2, 1, 1,
2, 1, 2, 6, 1, ...
Conjecture (M. Jeremie Lafitte (Levitas), Oct 08 2026, in the entry): the sequence is surjective
onto the positive integers.

Conventions. The column words are built by the lifting recursion of the entry's PARI program
(the same recursion as A000361's Mathematica and PARI programs). A cell is encoded as
`2 * row + type`, row 0 at the base, type 1 = filled. `cells 0 = [1]`. For `n = 2m + 1`, each cell
of column `m` in row `d` goes to row `2d + 1`, and its type is kept iff `m ≡ 2 (mod 3)`. For
`n = 2m` with `m ≥ 1`, the cells of column `m` go to rows `2d`, keeping their type iff
`m ≡ 0 (mod 3)`. The cells of column `m - 1` also go to rows `2d`, keeping their type iff
`m ≡ 2 (mod 3)`. `V(n)` lists the types of `cells n` in decreasing order of the code, i.e. from
the top row down (the rows in a column are distinct). This reproduces the 96 listed terms,
including `V(22) = 0000111`, `(p_22, q_22) = (16, 5)` and `a(22) = 4`. For every `n < 5000` it
also agrees with A000361's modular formula `v_j = (((j p - 1) mod q) + 1 - p) mod 2`, where
`p = A002487(n)` and `q = A002487(n+1)`. The gcd is `Int.gcd` of the two integer coordinates.
Since `q_n + f_n ≥ 1` it equals the entry's `max {m ≥ 1 : u_n ≡ 0 (mod m)}`, and every term is
positive. The entry also states, as results rather than conjectures, that every positive integer
divides some term and that every positive even integer occurs infinitely often; those are left
out. Only odd values remain open (the values 51, 55, 57 do not occur for `n < 20000`).

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a400888

/-- Lift a column: a cell `2 * d + t` goes to row `2 * d + h`, with its type `t` exchanged
(`0 ↔ 1`) when `exch` is true and kept otherwise. -/
def lift (exch : Bool) (h : ℕ) (v : List ℕ) : List ℕ :=
  v.map fun x => 2 * (2 * (x / 2) + h) + (if exch then 1 - x % 2 else x % 2)

/-- The cells of column `n` of the Gosper-Lafitte triangle, each encoded as `2 * row + type`. -/
def cells (n : ℕ) : List ℕ :=
  if n = 0 then [1]
  else if n % 2 = 1 then lift (decide (n / 2 % 3 ≠ 2)) 1 (cells (n / 2))
  else lift (decide (n / 2 % 3 ≠ 0)) 0 (cells (n / 2)) ++
    lift (decide (n / 2 % 3 ≠ 2)) 0 (cells (n / 2 - 1))
termination_by n
decreasing_by all_goals omega

/-- `V(n)`: the column word read from the top downward, filled = 1, empty = 0. -/
def V (n : ℕ) : List ℕ :=
  ((cells n).mergeSort (fun x y => decide (y ≤ x))).map (· % 2)

/-- The Stern vector of a word: from `(1, 1)`, `(p, q) ↦ (p + q, q)` after a 1 and
`(p, q) ↦ (p, p + q)` after a 0. -/
def sternVector (w : List ℕ) : ℕ × ℕ :=
  w.foldl (fun pq b => if b = 1 then (pq.1 + pq.2, pq.2) else (pq.1, pq.1 + pq.2)) (1, 1)

/-- A400888: `a(n) = gcd(p_n - e_n, q_n + f_n)`. -/
def a (n : ℕ) : ℕ :=
  Int.gcd (((sternVector (V n)).1 : ℤ) - ((V n).count 0 : ℤ))
    (((sternVector (V n)).2 : ℤ) + ((V n).count 1 : ℤ))

theorem main : ∀ m : ℕ, 0 < m → ∃ n : ℕ, a n = m := by
  sorry

end OMA.S_oeis_a400888
