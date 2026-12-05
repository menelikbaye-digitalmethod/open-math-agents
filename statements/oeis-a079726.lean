import Mathlib

/-!
# A079726: integers filtered by the parity of the Kolakoski sequence.

Source: https://oeis.org/A079726
Credit: @prbuckley

The sequence is defined by a(1) = 1 and, for n > 1, a(n) equal to the smallest
integer greater than a(n-1) whose parity is that required by the n-th term k(n)
of the Kolakoski sequence (A000002). The OEIS name says "even if k(n) = 1 and
odd if k(n) = 2", but that is inconsistent with the worked example and the data:
Kolakoski begins 1, 2, 2, 1, 1, … and the example produces 1, 2, 4, 5, 7, …, so
a(n) is odd when k(n) = 1 and even when k(n) = 2, i.e. a(n) has the same parity
as k(n). We follow the example and the data.

A formula comment of Benoit Cloitre (the author of the entry) conjectures that
a(n) is asymptotic to (4/3) * n.

The Kolakoski sequence is the self-describing sequence of 1s and 2s whose run
lengths are the sequence itself, starting 1, 2, 2, 1, 1, 2, …. The generation
below is the standard one used in the Formal Conjectures formalization of
A000002: seed `[1, 2, 2]`, and at stage n append a run of 1s or 2s (alternating,
starting with 1) whose length is the already-written term at index n+2.
-/

namespace OMA.S_oeis_a079726

open Filter

/-- Finite Kolakoski prefixes: after `n` further runs beyond the seed `[1, 2, 2]`. -/
def kolakoskiPrefix : ℕ → List ℕ
  | 0 => [1, 2, 2]
  | n + 1 =>
      let xs := kolakoskiPrefix n
      let runLength := if xs.getD (n + 2) 1 = 2 then 2 else 1
      let nextSymbol := if n % 2 = 0 then 1 else 2
      xs ++ List.replicate runLength nextSymbol

/-- The Kolakoski sequence (A000002), one-based; `kolakoski 0` is unused. -/
def kolakoski : ℕ → ℕ
  | 0 => 0
  | n + 1 => (kolakoskiPrefix n).getD n 0

/-- The least integer strictly greater than `prev` with the same parity as `k`. -/
def nextWithParity (prev k : ℕ) : ℕ :=
  let cand := prev + 1
  if cand % 2 = k % 2 then cand else prev + 2

/-- The sequence A079726, one-based; `a 0` is unused. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => nextWithParity (a (n + 1)) (kolakoski (n + 2))

/-- `a(n)` is asymptotic to `(4/3) * n`. -/
theorem main :
    Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (n + 1 : ℝ)) atTop (nhds (4 / 3)) := by
  sorry

end OMA.S_oeis_a079726
