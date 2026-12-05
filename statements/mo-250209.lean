import Mathlib

/-! Source: https://mathoverflow.net/questions/250209 -/

namespace OMA.S_mo_250209

open scoped TensorProduct

/-- For a finite flat algebra, on every local base change the evaluated characteristic polynomial is a unit precisely where the element obtained by subtracting the given algebra element from the scalar is a unit. Over a field, its roots detect failure of invertibility. -/
theorem main : ∀ (R B S : Type*) [CommRing R] [CommRing B] [CommRing S]
    [Algebra R B] [Algebra R S] [Module.Finite R B] [Module.Flat R B] [IsLocalRing S]
    (b : B) (t : S),
  letI : Module.Free S (S ⊗[R] B) := Module.free_of_flat_of_isLocalRing
  let bS : S ⊗[R] B := 1 ⊗ₜ[R] b
  IsUnit ((Algebra.lmul S (S ⊗[R] B) bS).charpoly.eval t) ↔
    IsUnit (algebraMap S (S ⊗[R] B) t - bS) := by sorry

end OMA.S_mo_250209
