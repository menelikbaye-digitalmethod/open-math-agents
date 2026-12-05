import Mathlib

namespace OMA.S_mo_45637

open Filter Set

/-- The Cauchy filters of a Cauchy space, in Mathlib's filter order. -/
structure CauchyStructure (X : Type) where
  IsCauchy : Filter X → Prop
  proper : ∀ F, IsCauchy F → F.NeBot
  pure_cauchy : ∀ x, IsCauchy (pure x)
  finer : ∀ F G, IsCauchy F → G.NeBot → G ≤ F → IsCauchy G
  common : ∀ F G, IsCauchy F → IsCauchy G → (F ⊓ G).NeBot → IsCauchy (F ⊔ G)

/-- The topology induced by the convergence of the Cauchy space. -/
def Induces {X : Type} [TopologicalSpace X] (C : CauchyStructure X) : Prop :=
  ∀ U : Set X, IsOpen U ↔ ∀ x ∈ U, ∀ F : Filter X,
    C.IsCauchy (F ⊔ pure x) → U ∈ F

/--
MathOverflow asks whether a Cauchy space whose induced topology is second
countable, Hausdorff and locally Euclidean is Cauchy-isomorphic to a
subspace of a finite-dimensional Euclidean space.
https://mathoverflow.net/questions/45637
Formalized by @s66lem.

An injective map into the ambient space preserves and reflects Cauchy
filters exactly when its restriction to its image and the inverse there
are Cauchy-continuous. In finite dimensions the product uniformity agrees
with the Euclidean uniformity.
-/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [SecondCountableTopology X] [T2Space X]
      (m : ℕ) (C : CauchyStructure X), Induces C →
      (∀ x : X, ∃ (U : Set X) (V : Set (Fin m → ℝ)),
        IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V)) →
      ∃ (n : ℕ) (f : X → Fin n → ℝ), Function.Injective f ∧
        ∀ F : Filter X, C.IsCauchy F ↔ Cauchy (map f F) := by sorry

end OMA.S_mo_45637
