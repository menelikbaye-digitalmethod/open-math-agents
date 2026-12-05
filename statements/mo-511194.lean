import Mathlib

/-!
# Is the order 38 automorphism case excluded for a Moore graph with parameters (3250,57,0,1)?

Source: https://mathoverflow.net/questions/511194

A hypothetical Moore graph of degree 57 and diameter 2 is the same thing as a strongly
regular graph with parameters `(v, k, λ, μ) = (3250, 57, 0, 1)`. The question asks whether
such a graph can admit an automorphism subgroup of order 38 (either `C₃₈` or the dihedral
group `D₁₉`). This statement records the claim that it cannot: no strongly regular graph
with these parameters has a subgroup of order 38 in its automorphism group.
-/

namespace OMA.S_mo_511194

theorem main : ∀ (G : SimpleGraph (Fin 3250)) [DecidableRel G.Adj],
    G.IsSRGWith 3250 57 0 1 → ∀ H : Subgroup (G ≃g G), Nat.card H ≠ 38 := by
  sorry

end OMA.S_mo_511194
