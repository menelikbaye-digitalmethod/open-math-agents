import Mathlib

/-!
# A285516: Positions of 0 in A285515

Source: https://oeis.org/A285516
Offset: 1,2

A285515 (https://oeis.org/A285515) is the 0-limiting word of the morphism `0 -> 11, 1 -> 0101`
(obtained as the limit of the nested even iterates `mu^(2k)(0)`, starting `0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, ...`,
equivalently the `{00 -> 0, 11 -> 1}`-transform of A285501).

A285516 lists the 1-based positions of `0` in A285515: `1, 3, 5, 7, 11, 13, 17, 19, 21, 23, ...`.

Conjecture from A285516 (Clark Kimberling):
*Conjecture: a(n)/n -> (3 + sqrt(5))/2.*
-/

namespace OMA.S_oeis_a285516

/-- One step of the morphism `0 -> 11`, `1 -> 0101` on binary words (`false = 0`, `true = 1`). -/
def morphStep : Bool → List Bool
  | false => [true, true]
  | true => [false, true, false, true]

/-- Application of the morphism `0 -> 11`, `1 -> 0101` to a word. -/
def morph (w : List Bool) : List Bool :=
  w.flatMap morphStep

/-- The `(2 * k)`-th iterate of `morph` starting from `[false]` (`0`).
Since `morph^[2] [false] = [false, true, false, true, false, true, false, true]` begins with
`false`, these even iterates form a nested chain of prefixes whose limit is OEIS A285515. -/
def evenWord (k : ℕ) : List Bool :=
  morph^[2 * k] [false]

/-- The `i`-th entry (0-based) of OEIS A285515 (`false = 0`, `true = 1`), extracted from
`evenWord (i + 1)` which always has length strictly greater than `i`. -/
def a285515 (i : ℕ) : Bool :=
  (evenWord (i + 1)).getD i false

/-- `a285516 n` (OEIS A285516, offset 1): the 1-based position of the `n`-th `0` (`false`)
in A285515, i.e. the unique `m >= 1` such that `a285515 (m - 1) = false` and there are
exactly `n` zeros among the first `m` entries of A285515 (with `a285516 0 = 0`). -/
noncomputable def a285516 (n : ℕ) : ℕ :=
  if n = 0 then 0
  else sInf {m : ℕ | 1 ≤ m ∧ ((List.range m).countP (fun i => !a285515 i)) = n}

theorem main :
    Filter.Tendsto (fun n : ℕ => (a285516 n : ℝ) / (n : ℝ))
      Filter.atTop (nhds ((3 + Real.sqrt 5) / 2)) := by
  sorry

end OMA.S_oeis_a285516
