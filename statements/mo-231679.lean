import Mathlib

/-!
# An infinite finitely generated group with Frattini factor the Klein four-group

Source: https://mathoverflow.net/questions/231679
Credit: @petepp2

Is there an infinite finitely generated group whose Frattini factor `G/Φ(G)` is isomorphic to the
Klein four-group?

We state the positive answer, with `Φ(G)` Mathlib's `frattini G` (the intersection of the maximal
subgroups) and the Klein four-group written as `ℤ/2 × ℤ/2`.
-/

namespace OMA.S_mo_231679

/-- MathOverflow 231679: some infinite finitely generated group has Frattini factor `ℤ/2 × ℤ/2`. -/
theorem main : ∃ (G : Type) (_ : Group G), Group.FG G ∧ Infinite G ∧
    Nonempty (G ⧸ frattini G ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  sorry

end OMA.S_mo_231679
