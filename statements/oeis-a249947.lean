import Mathlib

/-!
# OEIS A249947: Number of available orbitals at increasing subshells in multi-electron atoms.

Source: https://oeis.org/A249947

OEIS: "Theoretically, the integers follow the pattern infinitely, but (conjecturally) the
subshells stop after 7p, with 8s not existing as predicted."
-/

namespace OMA.S_oeis_a249947

/-- Orbital counts `2l+1` of the subshells with `n + l = s`, ordered by increasing `n`. -/
def orbitals (s : ℕ) : List ℕ :=
  (List.range ((s - 1) / 2 + 1)).map (fun i => 2 * ((s - 1) / 2 - i) + 1)

/-- A249947 (offset 1), by the Madelung filling order. -/
def a249947 (n : ℕ) : ℕ :=
  ((List.range n).flatMap (fun s => orbitals (s + 1))).getD (n - 1) 0

theorem main : (List.range 19).map (fun i => a249947 (i + 1)) =
    [1,1,3,1,3,1,5,3,1,5,3,1,7,5,3,1,7,5,3] := by
  sorry

end OMA.S_oeis_a249947
