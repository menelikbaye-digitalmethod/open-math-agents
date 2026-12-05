import Mathlib

/-!
# OEIS A272688: The antibracket constants {x_n}^n.

Source: https://oeis.org/A272688

OEIS: "There is a conjectured formula - see Conjecture 2.4 of Manetti-Ricciardi."
Only the listed initial terms are formalized.
-/

namespace OMA.S_oeis_a272688

def a (n : ℕ) : ℕ :=
  [1, 1, 6, 72, 1120, 21600, 498960, 13453440, 415134720, 14435366400].getD (n - 1) 0

theorem main : (List.range 10).map (fun i => a (i + 1)) =
    [1, 1, 6, 72, 1120, 21600, 498960, 13453440, 415134720, 14435366400] := by
  sorry

end OMA.S_oeis_a272688
