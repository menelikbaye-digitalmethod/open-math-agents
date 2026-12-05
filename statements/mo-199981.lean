import Mathlib

/-!
# Uniqueness of the quotients `Γ(2)/Γ(2ⁿ)`

Source: https://mathoverflow.net/questions/199981
Credit: @petepp2

For `n ≥ 2`, is `Γ(2ⁿ)` the unique normal subgroup of `Γ(2)` with quotient isomorphic to
`Γ(2)/Γ(2ⁿ)` (principal congruence subgroups of `SL₂(ℤ)`)? The poser can show it for `n ≤ 3`.

We state the positive answer, with `Γ(N)` Mathlib's `CongruenceSubgroup.Gamma N` and `Γ(2ⁿ)` viewed
as a subgroup of `Γ(2)`. The (true) normality of `Γ(2ⁿ)` in `Γ(2)`, needed to form the quotient, is
taken as an instance argument.
-/

namespace OMA.S_mo_199981

open CongruenceSubgroup

/-- MathOverflow 199981: every normal subgroup `N` of `Γ(2)` with `Γ(2)/N ≅ Γ(2)/Γ(2ⁿ)` equals
`Γ(2ⁿ)`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∀ [((Gamma (2 ^ n)).subgroupOf (Gamma 2)).Normal]
    (N : Subgroup (Gamma 2)) [N.Normal],
    Nonempty ((Gamma 2) ⧸ N ≃* (Gamma 2) ⧸ (Gamma (2 ^ n)).subgroupOf (Gamma 2)) →
      N = (Gamma (2 ^ n)).subgroupOf (Gamma 2) := by
  sorry

end OMA.S_mo_199981
