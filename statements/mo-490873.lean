import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Fintype.Defs

/-!
# Rings coming from partitions of finite groups

Source: https://mathoverflow.net/questions/490873
Credit: @yhay81

For a finite group `G` and a partition `𝒫` of `G`, the question calls `𝒫` algebraic if the
`ℤ`-span of the block sums `∑_{x ∈ B} x` is a subring of `ℤG`. It lists two examples of
algebraic partitions: the orbits of any set `A ⊆ Aut(G)` (so in particular the conjugacy
classes), and the orbits of `H × H` acting by `g ↦ h₁⁻¹ g h₂` for a subgroup `H`, that is,
the double cosets `HgH`.

Stated here: these two examples. An element `f` of `ℤG = MonoidAlgebra ℤ G` lies in the
`ℤ`-span of the block sums exactly when its coefficient function `x ↦ f.coeff x` is constant
on every block. This span is always an additive subgroup, so the partition is algebraic
exactly when these elements are closed under multiplication. For the orbits of `A`, constant
on the blocks means `f.coeff (a x) = f.coeff x` for all `a ∈ A` and `x`; for the double
cosets it means `f.coeff (h₁ * x * h₂) = f.coeff x` for all `h₁, h₂ ∈ H` and `x`. The theorem
says both sets are closed under multiplication.

Not stated here: the question's general criterion for actions `(xy)^a = x^{a₁} y^{a₂}`,
and the request for further examples.
-/

namespace OMA.S_mo_490873

/-- Both example partitions of the question are algebraic. -/
theorem main :
    ∀ (G : Type) [Group G] [Fintype G],
      (∀ (A : Set (MulAut G)) (f g : MonoidAlgebra ℤ G),
        (∀ a ∈ A, ∀ x, f.coeff (a x) = f.coeff x) →
        (∀ a ∈ A, ∀ x, g.coeff (a x) = g.coeff x) →
        ∀ a ∈ A, ∀ x, (f * g).coeff (a x) = (f * g).coeff x) ∧
      (∀ (H : Subgroup G) (f g : MonoidAlgebra ℤ G),
        (∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ x, f.coeff (h₁ * x * h₂) = f.coeff x) →
        (∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ x, g.coeff (h₁ * x * h₂) = g.coeff x) →
        ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ x, (f * g).coeff (h₁ * x * h₂) = (f * g).coeff x) := by
  sorry

end OMA.S_mo_490873
