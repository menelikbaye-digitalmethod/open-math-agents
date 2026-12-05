import Mathlib

/-!
# A080783: a(1)=1, a(n)=a(n-1)-1 if n is already in the sequence, a(n)=a(n-1)+5 otherwise.

Source: https://oeis.org/A080783
Credit: Rick Varner II (@ComblocMarket)

Formula line of A080783 (Benoit Cloitre, Mar 07 2003): Conjectured to be asymptotic to 3n as
n -> infinity. In the definition, n is already in the sequence when it is one of a(1), ..., a(n-1).
`history n` is [a(n), a(n-1), ..., a(1)] (newest first); values are taken in ℤ so that a step of
-1 is never truncated.
-/

namespace OMA.S_oeis_a080783

open Filter Topology

/-- `history n = [a(n), ..., a(1)]`, newest first; `history 0 = []`. -/
def history : ℕ → List ℤ
  | 0 => []
  | n + 1 =>
      match history n with
      | [] => [1]
      | last :: earlier =>
          (if ((n + 1 : ℕ) : ℤ) ∈ last :: earlier then last - 1 else last + 5) :: last :: earlier

/-- A080783(n) for n ≥ 1 (a 0 = 0 is a junk value). -/
def a (n : ℕ) : ℤ := (history n).headD 0

example : (List.range 56).map (fun i => a (i + 1)) =
    [1, 6, 11, 16, 21, 20, 25, 30, 35, 40, 39, 44, 49, 54, 59, 58, 63, 68, 73, 72, 71, 76, 81,
     86, 85, 90, 95, 100, 105, 104, 109, 114, 119, 124, 123, 128, 133, 138, 137, 136, 141, 146,
     151, 150, 155, 160, 165, 170, 169, 174, 179, 184, 189, 188, 193, 198] := by decide

/-- The conjecture: a(n) ~ 3n. -/
theorem main :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => 3 * (n : ℝ)) := by
  sorry

end OMA.S_oeis_a080783
