import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Sylow

/-!
# Self-normalizing intersections in maximal factorizations

Source: https://mathoverflow.net/questions/336592

Geoff Robinson's answer proves a structural restriction for the factorizations
in the question. If G = AB and the only proper subgroups strictly above A ∩ B
are the two maximal factors, their intersection is self-normalizing.
Consequently, if the intersection is a p-group, it is a Sylow p-subgroup.
-/

namespace OMA.S_mo_336592

open Subgroup

theorem main : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (A B : Subgroup G), IsCoatom A → IsCoatom B →
    (∀ g : G, ∃ a ∈ A, ∃ b ∈ B, a * b = g) →
    (∀ H : Subgroup G, A ⊓ B < H → H < ⊤ → H = A ∨ H = B) →
    normalizer (A ⊓ B : Subgroup G) = A ⊓ B ∧
      (∀ p : ℕ, p.Prime → IsPGroup p (↥(A ⊓ B)) →
        ∃ P : Sylow p G, (P : Subgroup G) = A ⊓ B) := by
  sorry

end OMA.S_mo_336592
