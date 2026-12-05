import Mathlib

/-!
# Prime Nim: the winning positions have density zero

Source: https://mathoverflow.net/questions/222250
Credit: @MBMMurad

Single-pile Nim where a move removes a prime number of stones, under normal play. The winning
positions (for the player who just moved; P-positions) are a₀ = 0 and the numbers not of the form
p + aₖ with p prime (OEIS A025043: 0, 1, 9, 10, 25, 34, 35, 49, 55, 85, ...). The asker asks for the
asymptotic density of this set, "and if that is zero, bounds on a counting function", and sketches a
heuristic integral equation; a comment conjectures that the density near n behaves like C/√(ln n).
We state that the asymptotic density is zero.

Conventions: `isP n` holds iff no prime p ≤ n leads to a position n - p with `isP (n - p)` (so 0 and
1 are P-positions). The density is the limit of |{n ≤ N : isP n}| / (N + 1).
-/

namespace OMA.S_mo_222250

open Filter

/-- `n` is a P-position of Prime Nim: no prime move leads to a P-position. -/
def isP (n : ℕ) : Bool :=
  (List.range (n + 1)).attach.all fun p =>
    if _h : Nat.Prime p.1 then !(isP (n - p.1)) else true
termination_by n
decreasing_by
  have h2 := _h.two_le
  have hp := List.mem_range.mp p.2
  omega

/-- The winning positions of Prime Nim have asymptotic density 0. -/
theorem main : Tendsto (fun N : ℕ =>
    (((Finset.range (N + 1)).filter fun n => isP n = true).card : ℝ) / (N + 1)) atTop (nhds 0) := by
  sorry

end OMA.S_mo_222250
