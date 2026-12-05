import Mathlib

/-! # Geometric Theories have models in any Grothendieck Topos?
https://mathoverflow.net/questions/269512

Classifying-topos formulation: take `B` to be the classifying topos.
A Set-model (which exists by first-order completeness for a consistent
coherent theory) is a point, described by its left exact inverse image.
Present the arbitrary target Grothendieck topos by a small site `(C,J)`.
-/
namespace OMA.S_mo_269512
open CategoryTheory CategoryTheory.Limits
universe u v w

theorem main : ∀ (B : Type v) [Category.{w} B],
    (∃ F : B ⥤ Type u, PreservesFiniteLimits F ∧ F.IsLeftAdjoint) →
    ∀ (C : Type u) [SmallCategory C] (J : GrothendieckTopology C),
    ∃ N : B ⥤ Sheaf J (Type u), PreservesFiniteLimits N ∧ N.IsLeftAdjoint := by sorry
end OMA.S_mo_269512
