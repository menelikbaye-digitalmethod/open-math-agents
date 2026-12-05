import Mathlib
/-! # A rather strange algebra
https://mathoverflow.net/questions/470427

The Noetherianity question, using the ordered tensor normal form and the vector-field cross relation to specify the smash product.
-/
namespace OMA.S_mo_470427
open scoped TensorProduct
abbrev Env (k A : Type*) [Field k] [CommRing A] [Algebra k A] := UniversalEnvelopingAlgebra k (Derivation k A A)
theorem main : ∀ (k A S : Type*) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.Smooth k A] [Algebra.FiniteType k A] [Ring S] [Algebra k S]
  (i : A →ₐ[k] S) (j : Env k A →ₐ[k] S) (e : A ⊗[k] Env k A ≃ₗ[k] S),
  (∀ a u, e (a ⊗ₜ[k] u) = i a * j u) →
  (∀ (v : Derivation k A A) a, j (UniversalEnvelopingAlgebra.ι k v) * i a = i a * j (UniversalEnvelopingAlgebra.ι k v) + i (v a)) →
  ¬ IsNoetherianRing (Env k A) → ¬ IsNoetherianRing S := by sorry
end OMA.S_mo_470427
