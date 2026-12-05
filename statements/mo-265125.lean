import Mathlib

/-! Source: https://mathoverflow.net/questions/265125 -/

namespace OMA.S_mo_265125

/-- Counts labeled regular simple graphs on n+1 vertices. -/
def RegularGraphs (n r : ℕ) :=
  {G : SimpleGraph (ZMod (n + 1)) // ∀ v, (G.neighborSet v).ncard = r}

/-- On n+1 vertices, choose r/2 pairs of opposite jumps. For odd r, include
the antipodal jump, which requires an even number of vertices. -/
theorem main : ∀ n r : ℕ,
    (if r % 2 = 1 ∧ n % 2 = 0 then 0 else (n / 2).choose (r / 2)) ≤
      Nat.card (RegularGraphs n r) := by sorry

end OMA.S_mo_265125
