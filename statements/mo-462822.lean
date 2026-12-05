import Mathlib

/-!
# MathOverflow 462822: Automorphisms of (nilpotent) groups : torsion cokernel on the abelianisation implies torsion cokernel on the center?

Source: https://mathoverflow.net/questions/462822
Credit: @YevhenDiachenko0

For a group `L` with centre `Z(L)` and abelianisation `L₁ = L/L'`, an automorphism `A` induces
`A₁` on `L₁` and `A_Z` on `Z(L)`. The title question: if `L₁ / im(A₁ - Id)` is torsion, is
`Z(L) / im(A_Z - Id)` torsion (for nilpotent `L`)? `main` states this implication for every
nilpotent group and every automorphism.

Conventions (groups are written multiplicatively): `im(A₁ - Id)` is the set of classes of
`A y * y⁻¹`, so the hypothesis says that every `x : L` has a power `x ^ n`, `n > 0`, whose class in
the abelianisation equals the class of some `A y * y⁻¹`; `im(A_Z - Id)` is the set of `A w * w⁻¹`
with `w` central, so the conclusion says that every central `z` has a power `z ^ n`, `n > 0`, of
this form. The hypothesis that `L` is nilpotent (in parentheses in the title) is included.
-/

namespace OMA.S_mo_462822

theorem main :
    ∀ (L : Type) [Group L], Group.IsNilpotent L → ∀ A : L ≃* L,
      (∀ x : L, ∃ n : ℕ, 0 < n ∧ ∃ y : L,
        Abelianization.of (x ^ n) = Abelianization.of (A y * y⁻¹)) →
      (∀ z ∈ Subgroup.center L, ∃ n : ℕ, 0 < n ∧ ∃ w ∈ Subgroup.center L, z ^ n = A w * w⁻¹) := by
  sorry

end OMA.S_mo_462822
