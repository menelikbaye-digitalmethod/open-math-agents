import Mathlib

/-!
# A finite group with nontrivial `H²` but vanishing `H⁴`, `H⁵`, `H⁶` (mod `2`)

Source: https://mathoverflow.net/questions/403116
Credit: @petepp2

Is there a finite group `G` such that `H²(G; ℤ/2)` is nontrivial but `H⁴(G; ℤ/2)`, `H⁵(G; ℤ/2)`
and `H⁶(G; ℤ/2)` all vanish? (Degrees `1` and `3` are not constrained.)

We state the positive answer, with group cohomology of `G` with coefficients in the trivial
`G`-module `ℤ/2`.
-/

namespace OMA.S_mo_403116

/-- MathOverflow 403116: some finite group has `H²(G; ℤ/2) ≠ 0` and
`H⁴(G; ℤ/2) = H⁵(G; ℤ/2) = H⁶(G; ℤ/2) = 0`. -/
theorem main : ∃ (G : Type) (_ : Group G) (_ : Finite G),
    Nontrivial (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) 2) ∧
    Subsingleton (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) 4) ∧
    Subsingleton (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) 5) ∧
    Subsingleton (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) 6) := by
  sorry

end OMA.S_mo_403116
