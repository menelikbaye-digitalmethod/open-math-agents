import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Submonoid.Basic

namespace OMA.S_arxiv_2601_19592

open scoped Pointwise

universe u v

/-- Finite subsets containing the identity, with pointwise multiplication. -/
def reducedPowerMonoid (G : Type u) [Group G] [DecidableEq G] : Submonoid (Finset G) where
  carrier := {S | 1 ∈ S}
  one_mem' := by simp
  mul_mem' := by
    intro X Y hX hY
    exact Finset.mem_mul.mpr ⟨1, hX, 1, hY, mul_one 1⟩

/-- The arbitrary-group case of Question 1.2. -/
theorem main :
    ∀ (G : Type u) [Group G] [DecidableEq G] (H : Type v) [Group H] [DecidableEq H],
      Nonempty (reducedPowerMonoid G ≃* reducedPowerMonoid H) ↔ Nonempty (G ≃* H) := by
  sorry

end OMA.S_arxiv_2601_19592
