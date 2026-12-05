import Mathlib

/-!
# Homogeneity of an associated projective bundle

https://mathoverflow.net/questions/322350

Question 1 asks whether the projectivization of the bundle on G/K associated
to a complex representation of K is G-homogeneous exactly when K acts
transitively on the representation space. The predicate below writes
transitivity on the associated bundle using representatives. Two pairs
with projective coordinates are identified by the same K-action as
in the associated vector bundle.
-/

namespace OMA.S_mo_322350

def projectiveBundleTransitive {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (K : Subgroup G) (φ : K →* (V ≃ₗ[ℂ] V)) : Prop :=
  ∀ (a b : G) (L M : Projectivization ℂ V), ∃ (g : G) (k : K),
    (g * a) * (k : G) = b ∧ M.map (φ k).toLinearMap (φ k).injective = L

theorem main : ∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (K : Subgroup G) (φ : K →* (V ≃ₗ[ℂ] V)),
    projectiveBundleTransitive K φ ↔ ∀ v w : V, ∃ k : K, φ k v = w := by
  sorry

end OMA.S_mo_322350
