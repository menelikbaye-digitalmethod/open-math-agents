import Mathlib

/-!
# A finitely presented group in which every element is conjugate to a power of one element

Source: https://mathoverflow.net/questions/348652
Credit: @petepp2

Does there exist a non-abelian finitely presented infinite group `G` with a non-trivial element `y`
such that every non-trivial `x ∈ G` is conjugate to `yⁿ` for some non-zero integer `n`?

We state the positive answer.
-/

namespace OMA.S_mo_348652

/-- MathOverflow 348652: some infinite non-abelian finitely presented group has an element `y`
such that every non-trivial element is conjugate to a non-zero power of `y`. -/
theorem main : ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ Infinite G ∧
    (∃ a b : G, a * b ≠ b * a) ∧ ∃ y : G, y ≠ 1 ∧
      ∀ x : G, x ≠ 1 → ∃ (z : G) (n : ℤ), n ≠ 0 ∧ z * x * z⁻¹ = y ^ n := by
  sorry

end OMA.S_mo_348652
