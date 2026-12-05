import Mathlib

/-!
# Does a corank-one subgroup of a free group contain a primitive element?

Source: https://mathoverflow.net/questions/207384
Credit: @petepp2

Let `F` be the free group on `{x_i}_{i ≥ 1}`, and let `H ≤ F` be a subgroup with
`⟨H ∪ {x₁}⟩ = F`. Must there be a free basis `B` of `F` with `B ∩ H ≠ ∅`?

We index the generators by `ℕ` (so `x₁` is `FreeGroup.of 0`) and state the positive answer.
-/

namespace OMA.S_mo_207384

/-- MathOverflow 207384: a subgroup that generates `F` together with one basis element contains an
element of some free basis. -/
theorem main : ∀ H : Subgroup (FreeGroup ℕ),
    Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {FreeGroup.of 0}) = ⊤ →
    ∃ (ι : Type) (b : FreeGroupBasis ι (FreeGroup ℕ)) (i : ι), b i ∈ H := by
  sorry

end OMA.S_mo_207384
