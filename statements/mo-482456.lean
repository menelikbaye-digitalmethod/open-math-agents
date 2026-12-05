import Mathlib

namespace OMA.S_mo_482456

open CategoryTheory CategoryTheory.Limits

universe u

/-- Commutative unital Banach algebras with a non-Archimedean norm. -/
structure BanachAlg (K : Type u) [NormedField K] where
  carrier : Type u
  [ringInst : NormedCommRing carrier]
  [algInst : NormedAlgebra K carrier]
  [ultraInst : IsUltrametricDist carrier]
  [completeInst : CompleteSpace carrier]

instance {K} [NormedField K] (A : BanachAlg K) : NormedCommRing A.carrier := A.ringInst
instance {K} [NormedField K] (A : BanachAlg K) : NormedAlgebra K A.carrier := A.algInst
instance {K} [NormedField K] (A : BanachAlg K) : IsUltrametricDist A.carrier := A.ultraInst
instance {K} [NormedField K] (A : BanachAlg K) : CompleteSpace A.carrier := A.completeInst

namespace BanachAlg

variable {K : Type u} [NormedField K]

/-- A morphism has its own finite bound, with no common bound imposed on a family. -/
def Hom (A B : BanachAlg K) :=
  { f : A.carrier →ₐ[K] B.carrier // ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * ‖x‖ }

instance : Category (BanachAlg K) where
  Hom := Hom
  id A := ⟨AlgHom.id K A.carrier, 1, zero_le_one, fun x => by simp⟩
  comp f g := ⟨g.val.comp f.val, by
    obtain ⟨C, hC, hf⟩ := f.property
    obtain ⟨D, hD, hg⟩ := g.property
    exact ⟨D * C, mul_nonneg hD hC, fun x =>
      (hg (f.val x)).trans ((mul_le_mul_of_nonneg_left (hf x) hD).trans_eq (mul_assoc ..).symm)⟩⟩
  id_comp _ := Subtype.ext rfl
  comp_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

end BanachAlg

/-- Over every complete non-Archimedean normed field the category of commutative unital
Banach algebras and bounded algebra homomorphisms fails to have all small colimits. -/
theorem main : ∀ (K : Type u) [NormedField K] [CompleteSpace K] [IsUltrametricDist K],
    ¬ HasColimitsOfSize.{0, 0} (BanachAlg K) := by sorry

end OMA.S_mo_482456
